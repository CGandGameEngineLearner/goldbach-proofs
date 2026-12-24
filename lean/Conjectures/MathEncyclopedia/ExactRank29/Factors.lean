import Mathlib
import Conjectures.MathEncyclopedia.ExactRank29.Defs
import Conjectures.MathEncyclopedia.ExactRank29.FieldDisc
import Conjectures.MathEncyclopedia.ExactRank28.Ideals

section
open UniqueFactorizationMonoid
open scoped nonZeroDivisors Pointwise

namespace Conjectures.MathEncyclopedia.ExactRank29

section IdealClass

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

lemma mem_nonZeroDivisors_of_ne_bot {I : Ideal R} (h : I ≠ ⊥) : I ∈ (Ideal R)⁰ :=
  mem_nonZeroDivisors_of_ne_zero h

open Classical in
noncomputable def idealClass (I : Ideal R) : ClassGroup R :=
  if h : I = ⊥ then 1 else ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_bot h⟩

theorem idealClass_of_ne_bot {I : Ideal R} (h : I ≠ ⊥) :
    idealClass I = ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_bot h⟩ := by
  simp [idealClass, h]

theorem idealClass_bot : idealClass (⊥ : Ideal R) = 1 := by simp [idealClass]

theorem idealClass_mk0 (I : (Ideal R)⁰) : idealClass (I : Ideal R) = ClassGroup.mk0 I :=
  idealClass_of_ne_bot (nonZeroDivisors.coe_ne_zero I)

theorem idealClass_span_singleton (x : R) : idealClass (Ideal.span {x}) = 1 := by
  by_cases h : Ideal.span {x} = (⊥ : Ideal R)
  · rw [h, idealClass_bot]
  · rw [idealClass_of_ne_bot h, ClassGroup.mk0_eq_one_iff]; exact ⟨⟨x, rfl⟩⟩

theorem idealClass_top : idealClass (⊤ : Ideal R) = 1 := by
  rw [← Ideal.span_singleton_one]; exact idealClass_span_singleton 1

theorem idealClass_mul {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    idealClass (I * J) = idealClass I * idealClass J := by
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  have e : (⟨I * J, mem_nonZeroDivisors_of_ne_bot hIJ⟩ : (Ideal R)⁰) =
      ⟨I, mem_nonZeroDivisors_of_ne_bot hI⟩ * ⟨J, mem_nonZeroDivisors_of_ne_bot hJ⟩ :=
    Subtype.ext rfl
  rw [idealClass_of_ne_bot hI, idealClass_of_ne_bot hJ, idealClass_of_ne_bot hIJ, e, map_mul]

theorem idealClass_pow {I : Ideal R} (hI : I ≠ ⊥) (n : ℕ) :
    idealClass (I ^ n) = idealClass I ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, idealClass_top]
  | succ n ih => rw [pow_succ, pow_succ, idealClass_mul (pow_ne_zero n hI) hI, ih]

theorem idealClass_multiset_prod (s : Multiset (Ideal R)) (hs : ∀ I ∈ s, I ≠ ⊥) :
    idealClass s.prod = (s.map idealClass).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [Ideal.one_eq_top, idealClass_top]
  | cons a s ih =>
    have ha : a ≠ ⊥ := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ I ∈ s, I ≠ ⊥ := fun I hI => hs I (Multiset.mem_cons_of_mem hI)
    have hprod : s.prod ≠ ⊥ := Multiset.prod_ne_zero (fun h => hs' _ h rfl)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, idealClass_mul ha hprod, ih hs']

theorem prod_idealClass_normalizedFactors {I : Ideal R} (hI : I ≠ ⊥) :
    ((normalizedFactors I).map idealClass).prod = idealClass I := by
  rw [← idealClass_multiset_prod _ (fun P hP => (prime_of_normalized_factor P hP).ne_zero),
    Ideal.prod_normalizedFactors_eq_self hI]

lemma pow_mod_two_of_sq_eq_one {V : Type*} [Monoid V] {x : V} (hx : x ^ 2 = 1) (n : ℕ) :
    x ^ (n % 2) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hx, one_pow, one_mul]

end IdealClass

section TwoTorsion

theorem quotient_sq_eq_one {G : Type*} [CommGroup G] (H : Subgroup G) (hH : ∀ c : G, c ^ 2 ∈ H)
    (x : G ⧸ H) : x * x = 1 := by
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_mul, ← pow_two, QuotientGroup.eq_one_iff]
  exact hH c

theorem card_closure_le_two_pow {Q : Type*} [CommGroup Q] (hQ : ∀ x : Q, x ^ 2 = 1)
    (T : Finset Q) : Nat.card (Subgroup.closure (T : Set Q)) ≤ 2 ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T ht ih =>
    have h1 : Nat.card (Subgroup.zpowers t) ≤ 2 := by
      rw [Nat.card_zpowers]; exact orderOf_le_of_pow_eq_one two_pos (hQ t)
    have h2 : Nat.card ((Subgroup.zpowers t : Set Q) * (Subgroup.closure (T : Set Q) : Set Q))
        ≤ 2 * 2 ^ T.card := Set.natCard_mul_le.trans (Nat.mul_le_mul h1 ih)
    have h3 : Subgroup.closure ((insert t T : Finset Q) : Set Q) =
        Subgroup.zpowers t ⊔ Subgroup.closure (T : Set Q) := by
      rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, Subgroup.zpowers_eq_closure]
    rw [Finset.card_insert_of_notMem ht, pow_succ, mul_comm, h3]
    rw [← Subgroup.normal_mul] at h2
    exact h2

theorem card_two_torsion_le {G : Type*} [CommGroup G] [Finite G] (S : Set G)
    (hS : Subgroup.closure S = ⊤) (T : Finset G)
    (hST : S ⊆ Subgroup.closure ({c : G | ∃ x, c = x ^ 2} ∪ (T : Set G))) :
    Nat.card {c : G // c ^ 2 = 1} ≤ 2 ^ T.card := by
  classical
  have hker : Nat.card {c : G // c ^ 2 = 1} = Nat.card (powMonoidHom 2 : G →* G).ker :=
    Nat.card_congr (Equiv.subtypeEquivRight fun c => by rw [MonoidHom.mem_ker, powMonoidHom_apply])
  have h1 : Nat.card (powMonoidHom 2 : G →* G).ker * Nat.card (powMonoidHom 2 : G →* G).range
      = Nat.card G := by rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have h2 : Nat.card (powMonoidHom 2 : G →* G).range * (powMonoidHom 2 : G →* G).range.index
      = Nat.card G := Subgroup.card_mul_index _
  have h3 : Nat.card (powMonoidHom 2 : G →* G).ker = (powMonoidHom 2 : G →* G).range.index :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos (by rw [h1, mul_comm, h2])
  have hQ : ∀ x : G ⧸ (powMonoidHom 2 : G →* G).range, x ^ 2 = 1 := by
    intro x; obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨c, rfl⟩
  have htop : Subgroup.closure ({c : G | ∃ x, c = x ^ 2} ∪ (T : Set G)) = ⊤ := by
    rw [eq_top_iff, ← hS]; exact (Subgroup.closure_le _).mpr hST
  have hgen : Subgroup.closure ((T.image (QuotientGroup.mk' (powMonoidHom 2 : G →* G).range) :
      Finset (G ⧸ (powMonoidHom 2 : G →* G).range)) :
        Set (G ⧸ (powMonoidHom 2 : G →* G).range)) = ⊤ := by
    rw [eq_top_iff]; intro x _; obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    have hc := Subgroup.mem_map_of_mem (QuotientGroup.mk' (powMonoidHom 2 : G →* G).range)
      (htop ▸ Subgroup.mem_top c)
    rw [MonoidHom.map_closure] at hc
    refine (Subgroup.closure_le _).mpr ?_ hc
    rintro _ ⟨y, ⟨x, rfl⟩ | hy, rfl⟩
    · have hx1 : (QuotientGroup.mk' (powMonoidHom 2 : G →* G).range) (x ^ 2) = 1 := by
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact ⟨x, rfl⟩
      rw [hx1]; exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
  calc Nat.card {c : G // c ^ 2 = 1} = (powMonoidHom 2 : G →* G).range.index := hker.trans h3
    _ = Nat.card (G ⧸ (powMonoidHom 2 : G →* G).range) := Subgroup.index_eq_card _
    _ = Nat.card (⊤ : Subgroup (G ⧸ (powMonoidHom 2 : G →* G).range)) := Subgroup.card_top.symm
    _ = Nat.card (Subgroup.closure ((T.image (QuotientGroup.mk' (powMonoidHom 2 : G →* G).range) :
          Finset (G ⧸ (powMonoidHom 2 : G →* G).range)) :
            Set (G ⧸ (powMonoidHom 2 : G →* G).range))) := by rw [hgen]
    _ ≤ 2 ^ (T.image (QuotientGroup.mk' (powMonoidHom 2 : G →* G).range)).card :=
        card_closure_le_two_pow hQ _
    _ ≤ 2 ^ T.card := Nat.pow_le_pow_right two_pos Finset.card_image_le

end TwoTorsion

end Conjectures.MathEncyclopedia.ExactRank29
end

section
open UniqueFactorizationMonoid
open scoped NumberField Polynomial nonZeroDivisors

namespace Conjectures.MathEncyclopedia.ExactRank29

theorem prod_filter_map_prod_eq {β ι M : Type*} [CommMonoid M] [DecidableEq ι] (s : Finset ι)
    (R : ι → β → Prop) [∀ i, DecidablePred (R i)] (f : β → M) (T : Multiset β)
    (h : ∀ a ∈ T, ∃ i ∈ s, R i a ∧ ∀ j ∈ s, R j a → j = i) :
    ∏ i ∈ s, ((T.filter (R i)).map f).prod = (T.map f).prod := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    obtain ⟨i0, hi0, hRi0, huniq⟩ := h a (Multiset.mem_cons_self a T)
    have ih' := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have hstep : ∀ i ∈ s, (((a ::ₘ T).filter (R i)).map f).prod =
        (if i = i0 then f a else 1) * ((T.filter (R i)).map f).prod := by
      intro i hi
      by_cases hR : R i a
      · rw [Multiset.filter_cons_of_pos T hR, Multiset.map_cons, Multiset.prod_cons,
          ite_eq_left_iff.mpr (fun h => absurd (huniq i hi hR) h)]
      · have hne : i ≠ i0 := fun e => hR (e ▸ hRi0)
        rw [Multiset.filter_cons_of_neg T hR, ite_eq_right_iff.mpr (fun h => absurd h hne), one_mul]
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, ih', Finset.prod_ite_eq' s i0,
      ite_eq_left_iff.mpr (fun h => absurd hi0 h), Multiset.map_cons, Multiset.prod_cons]

section Generic

variable {F : Type*} [Field F] [NumberField F]

theorem intCast_mem_iff_of_natCast_mem {R : Type*} [CommRing R] {p : ℕ} [hpp : Fact p.Prime]
    {P : Ideal R} (hP : P ≠ ⊤) (hpP : (p : R) ∈ P) (m : ℤ) : (m : R) ∈ P ↔ (p : ℤ) ∣ m := by
  constructor
  · intro hm
    by_contra h
    obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hpp.out).coprime_iff_not_dvd.mpr h
    apply hP; rw [Ideal.eq_top_iff_one]
    have h1 : ((a * (p : ℤ) + b * m : ℤ) : R) ∈ P := by
      push_cast; exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hm)
    rw [hab] at h1; simpa using h1
  · rintro ⟨k, rfl⟩; push_cast; exact P.mul_mem_right _ hpP

theorem ne_bot_of_natCast_mem {p : ℕ} (hp0 : p ≠ 0) {P : Ideal (𝓞 F)} (hP : (p : 𝓞 F) ∈ P) :
    P ≠ ⊥ := by
  rintro rfl; exact hp0 (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp hP))

omit [NumberField F] in
theorem liesOver_of_natCast_mem {p : ℕ} [hpp : Fact p.Prime] (P : Ideal (𝓞 F)) [hPprime : P.IsPrime]
    (hP : (p : 𝓞 F) ∈ P) : P.LiesOver (Ideal.span {(p : ℤ)}) := by
  constructor
  refine (Int.ideal_span_isMaximal_of_prime p).eq_of_le (inferInstance : (Ideal.under ℤ P).IsPrime).ne_top ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  simpa using hP

omit [NumberField F] in
theorem natCast_mem_of_under_eq {p : ℕ} {Q : Ideal (𝓞 F)}
    (h : Ideal.under ℤ Q = Ideal.span {(p : ℤ)}) : (p : 𝓞 F) ∈ Q := by
  have h1 : algebraMap ℤ (𝓞 F) (p : ℤ) ∈ Q := by rw [← Ideal.mem_comap]; show (p : ℤ) ∈ Ideal.under ℤ Q; rw [h]; exact Ideal.mem_span_singleton_self _
  simpa using h1

theorem exists_prime_natCast_mem (P : Ideal (𝓞 F)) [P.IsPrime] (hP : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ P ∧ p ∣ Ideal.absNorm P := by
  have : NeZero P := ⟨hP⟩
  exact ⟨_, Nat.absNorm_under_prime P, Int.absNorm_under_mem P, Int.absNorm_under_dvd_absNorm P⟩

theorem absNorm_span_natCast_of_finrank {n : ℕ} (hn : Module.finrank ℚ F = n) (m : ℕ) :
    Ideal.absNorm (Ideal.span {(m : 𝓞 F)}) = m ^ n := by
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hn]

def primeAbove (α : 𝓞 F) (p : ℕ) (r : ℤ) : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F), α - (r : 𝓞 F)}

omit [NumberField F] in
theorem natCast_mem_primeAbove (α : 𝓞 F) (p : ℕ) (r : ℤ) : (p : 𝓞 F) ∈ primeAbove α p r :=
  Ideal.subset_span (Set.mem_insert _ _)

omit [NumberField F] in
theorem sub_mem_primeAbove (α : 𝓞 F) (p : ℕ) (r : ℤ) : α - (r : 𝓞 F) ∈ primeAbove α p r :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

theorem primeAbove_ne_bot (α : 𝓞 F) {p : ℕ} (hp0 : p ≠ 0) (r : ℤ) : primeAbove α p r ≠ ⊥ :=
  ne_bot_of_natCast_mem hp0 (natCast_mem_primeAbove α p r)

variable {α : 𝓞 F} {p : ℕ} [hpp : Fact p.Prime]

private lemma map_X_sub_C_intCast (p : ℕ) (r : ℤ) :
    (Polynomial.X - Polynomial.C r : ℤ[X]).map (Int.castRingHom (ZMod p)) =
      Polynomial.X - Polynomial.C (r : ZMod p) := by
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eq_intCast]

private lemma map_X_sub_C_dvd_map_iff (p : ℕ) (g : ℤ[X]) (r : ℤ) :
    (Polynomial.X - Polynomial.C r : ℤ[X]).map (Int.castRingHom (ZMod p)) ∣
      g.map (Int.castRingHom (ZMod p)) ↔ (p : ℤ) ∣ g.eval r := by
  rw [map_X_sub_C_intCast, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
    Polynomial.eval_intCast_map, eq_intCast, Int.cast_id, ZMod.intCast_zmod_eq_zero_iff_dvd]

omit [NumberField F] in
private lemma map_X_sub_C_mem_monicFactorsMod {r : ℤ} (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) :
    (Polynomial.X - Polynomial.C r : ℤ[X]).map (Int.castRingHom (ZMod p)) ∈
      NumberField.RingOfIntegers.monicFactorsMod α p := by
  rw [NumberField.RingOfIntegers.mem_monicFactorsMod_iff]
  refine ⟨?_, ?_, (map_X_sub_C_dvd_map_iff p _ r).mpr hr⟩
  · rw [map_X_sub_C_intCast]; exact Polynomial.irreducible_X_sub_C _
  · rw [map_X_sub_C_intCast]; exact Polynomial.monic_X_sub_C _

private lemma primeAbove_eq_symm_apply (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) :
    primeAbove α p r = ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
      ⟨_, map_X_sub_C_mem_monicFactorsMod hr⟩ : Ideal (𝓞 F)) := by
  rw [NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hp
    (map_X_sub_C_mem_monicFactorsMod hr)]
  simp [primeAbove]

theorem primeAbove_isPrime (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) : (primeAbove α p r).IsPrime := by
  rw [primeAbove_eq_symm_apply hp hr]
  exact ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
    ⟨_, map_X_sub_C_mem_monicFactorsMod hr⟩).2.1

theorem primeAbove_isMaximal (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) : (primeAbove α p r).IsMaximal :=
  (primeAbove_isPrime hp hr).isMaximal (primeAbove_ne_bot α hpp.out.ne_zero r)

theorem absNorm_primeAbove (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) : Ideal.absNorm (primeAbove α p r) = p := by
  have := primeAbove_isPrime hp hr
  have : (primeAbove α p r).LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [primeAbove_eq_symm_apply hp hr]
    exact ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
      ⟨_, map_X_sub_C_mem_monicFactorsMod hr⟩).2.2
  have h3 : p ^ (primeAbove α p r).inertiaDeg ℤ = Ideal.absNorm (primeAbove α p r) :=
    Ideal.pow_inertiaDeg p _
  have h4 : (primeAbove α p r).inertiaDeg ℤ = 1 := by
    rw [primeAbove_eq_symm_apply hp hr,
      NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply hp
        (map_X_sub_C_mem_monicFactorsMod hr),
      map_X_sub_C_intCast, Polynomial.natDegree_X_sub_C]
  rw [← h3, h4, pow_one]

theorem primeAbove_inj (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {r r' : ℤ}
    (hr : (p : ℤ) ∣ (minpoly ℤ α).eval r) (h : primeAbove α p r = primeAbove α p r') :
    (p : ℤ) ∣ r - r' := by
  refine (intCast_mem_iff_of_natCast_mem (primeAbove_isPrime hp hr).ne_top
    (natCast_mem_primeAbove α p r) _).mp ?_
  have h1 : α - (r' : 𝓞 F) ∈ primeAbove α p r := by rw [h]; exact sub_mem_primeAbove α p r'
  have e : ((r - r' : ℤ) : 𝓞 F) = (α - (r' : 𝓞 F)) - (α - (r : 𝓞 F)) := by push_cast; ring
  rw [e]
  exact (primeAbove α p r).sub_mem h1 (sub_mem_primeAbove α p r)

theorem eq_primeAbove_or_sq_dvd_absNorm (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α)
    (P : Ideal (𝓞 F)) [hPprime : P.IsPrime] (hP : (p : 𝓞 F) ∈ P) :
    (∃ r : ℤ, 0 ≤ r ∧ r < p ∧ (p : ℤ) ∣ (minpoly ℤ α).eval r ∧ P = primeAbove α p r) ∨
      p ^ 2 ∣ Ideal.absNorm P := by
  have hlies := liesOver_of_natCast_mem P hP
  obtain ⟨P', hP'⟩ : ∃ P' : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F), (P' : Ideal (𝓞 F)) = P :=
    ⟨⟨P, hPprime, hlies⟩, rfl⟩
  obtain ⟨Q, hQe⟩ : ∃ Q, Q = NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp P' := ⟨_, rfl⟩
  have hdeg : (P' : Ideal (𝓞 F)).inertiaDeg ℤ = (Q : (ZMod p)[X]).natDegree := by
    rw [hQe]; exact NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hp P'
  have hnorm : p ^ (Q : (ZMod p)[X]).natDegree = Ideal.absNorm P := by
    rw [← hdeg, ← hP']; exact Ideal.pow_inertiaDeg p (P' : Ideal (𝓞 F))
  have hirr := NumberField.RingOfIntegers.irreducible_monicFactorsMod Q
  have hmonic := NumberField.RingOfIntegers.monic_monicFactorsMod Q
  have hdvd := NumberField.RingOfIntegers.monicFactorsMod_dvd_map_minpoly Q
  by_cases h1 : (Q : (ZMod p)[X]).natDegree = 1
  · obtain ⟨a, ha⟩ : ∃ a : ZMod p, (Q : (ZMod p)[X]) = Polynomial.X - Polynomial.C a :=
      ⟨-(Q : (ZMod p)[X]).coeff 0, by rw [Polynomial.C_neg, sub_neg_eq_add]; exact hmonic.eq_X_add_C h1⟩
    have hQ' : (Q : (ZMod p)[X]) =
        (Polynomial.X - Polynomial.C ((a.val : ℕ) : ℤ) : ℤ[X]).map (Int.castRingHom (ZMod p)) := by
      rw [map_X_sub_C_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]; exact ha
    have hroot : (p : ℤ) ∣ (minpoly ℤ α).eval ((a.val : ℕ) : ℤ) :=
      (map_X_sub_C_dvd_map_iff p _ _).mp (by rw [← hQ']; exact hdvd)
    refine Or.inl ⟨((a.val : ℕ) : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt a, hroot, ?_⟩
    have key : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
        ⟨_, map_X_sub_C_mem_monicFactorsMod hroot⟩ = P' := by
      rw [Equiv.symm_apply_eq]; exact Subtype.ext (hQ'.symm.trans (congrArg Subtype.val hQe))
    rw [primeAbove_eq_symm_apply hp hroot, key, hP']
  · right
    have hpos : 0 < (Q : (ZMod p)[X]).natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hirr)
    rw [← hnorm]; exact pow_dvd_pow p (by omega)

theorem prime_over_classification (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α)
    (h3 : Module.finrank ℚ F = 3) (P : Ideal (𝓞 F)) [P.IsPrime] (hP : (p : 𝓞 F) ∈ P) :
    (∃ r : ℤ, 0 ≤ r ∧ r < p ∧ (p : ℤ) ∣ (minpoly ℤ α).eval r ∧ P = primeAbove α p r) ∨
    (Ideal.absNorm P = p ^ 2 ∧ ∃ r : ℤ, 0 ≤ r ∧ r < p ∧ (p : ℤ) ∣ (minpoly ℤ α).eval r ∧
      P * primeAbove α p r = Ideal.span {(p : 𝓞 F)}) ∨
    (Ideal.absNorm P = p ^ 3 ∧ P = Ideal.span {(p : 𝓞 F)}) := by
  rcases eq_primeAbove_or_sq_dvd_absNorm hp P hP with h | h2
  · exact Or.inl h
  right
  have hpp' := hpp.out
  have hNp : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ 3 := absNorm_span_natCast_of_finrank h3 p
  have hle : Ideal.span {(p : 𝓞 F)} ≤ P := (Ideal.span_singleton_le_iff_mem (I := P)).mpr hP
  obtain ⟨k, hk3, hk⟩ := (Nat.dvd_prime_pow hpp').mp (hNp ▸ Ideal.absNorm_dvd_absNorm_of_le hle)
  have hk2 : 2 ≤ k := (Nat.pow_dvd_pow_iff_le_right hpp'.one_lt).mp (hk ▸ h2)
  obtain ⟨J, hJ⟩ : P ∣ Ideal.span {(p : 𝓞 F)} := Ideal.dvd_iff_le.mpr hle
  have hmul : Ideal.absNorm P * Ideal.absNorm J = p ^ 3 := by
    have := congrArg Ideal.absNorm hJ; rw [hNp, map_mul] at this; exact this.symm
  rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
  · left; refine ⟨hk, ?_⟩
    have hJn : Ideal.absNorm J = p :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hpp'.pos 2) (by rw [hk] at hmul; rw [hmul]; ring)
    have : J.IsPrime :=
      Ideal.isPrime_of_irreducible_absNorm (by rw [hJn]; exact (Nat.prime_iff.mp hpp').irreducible)
    have hpJ : (p : 𝓞 F) ∈ J :=
      (Ideal.span_singleton_le_iff_mem (I := J)).mp
        (Ideal.dvd_iff_le.mp ⟨P, hJ.trans (mul_comm _ _)⟩)
    rcases eq_primeAbove_or_sq_dvd_absNorm hp J hpJ with ⟨r, hr0, hrp, hroot, hJr⟩ | hJ2
    · exact ⟨r, hr0, hrp, hroot, by rw [← hJr, ← hJ]⟩
    · rw [hJn] at hJ2
      have h6 := (Nat.pow_dvd_pow_iff_le_right hpp'.one_lt).mp (show p ^ 2 ∣ p ^ 1 by rwa [pow_one])
      omega
  · right; refine ⟨hk, ?_⟩
    have hJn : Ideal.absNorm J = 1 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hpp'.pos 3) (by rw [hk] at hmul; rw [hmul, mul_one])
    rw [Ideal.absNorm_eq_one_iff] at hJn; rw [hJ, hJn, Ideal.mul_top]

theorem idealClass_mem_of_forall_primeAbove_mem (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α)
    (h3 : Module.finrank ℚ F = 3) (H : Subgroup (ClassGroup (𝓞 F)))
    (hH : ∀ r : ℤ, 0 ≤ r → r < p → (p : ℤ) ∣ (minpoly ℤ α).eval r →
      idealClass (primeAbove α p r) ∈ H)
    (P : Ideal (𝓞 F)) [P.IsPrime] (hP : (p : 𝓞 F) ∈ P) : idealClass P ∈ H := by
  have hp0 : p ≠ 0 := hpp.out.ne_zero
  have hPbot : P ≠ ⊥ := ne_bot_of_natCast_mem hp0 hP
  rcases prime_over_classification hp h3 P hP with
    ⟨r, hr0, hrp, hroot, hPr⟩ | ⟨-, r, hr0, hrp, hroot, hmul⟩ | ⟨-, hPp⟩
  · rw [hPr]; exact hH r hr0 hrp hroot
  · have h1 : idealClass P * idealClass (primeAbove α p r) = 1 := by
      rw [← idealClass_mul hPbot (primeAbove_ne_bot α hp0 r), hmul, idealClass_span_singleton]
    rw [eq_inv_of_mul_eq_one_left h1]; exact H.inv_mem (hH r hr0 hrp hroot)
  · rw [hPp, idealClass_span_singleton]; exact H.one_mem

theorem eq_primeAbove_of_mem (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {A B r : ℤ}
    (hB : ¬ (p : ℤ) ∣ B) (hr : (p : ℤ) ∣ A + B * r) (P : Ideal (𝓞 F)) [hPprime : P.IsPrime]
    (hpP : (p : 𝓞 F) ∈ P) (hβ : (A : 𝓞 F) + B * α ∈ P) :
    P = primeAbove α p r ∧ (p : ℤ) ∣ (minpoly ℤ α).eval r := by
  have hne : P ≠ ⊤ := hPprime.ne_top
  have h1 : (B : 𝓞 F) * (α - (r : 𝓞 F)) ∈ P := by
    have h2 : ((A + B * r : ℤ) : 𝓞 F) ∈ P := (intCast_mem_iff_of_natCast_mem hne hpP _).mpr hr
    have e : (B : 𝓞 F) * (α - (r : 𝓞 F)) = ((A : 𝓞 F) + B * α) - ((A + B * r : ℤ) : 𝓞 F) := by
      push_cast; ring
    rw [e]; exact P.sub_mem hβ h2
  have h3 : α - (r : 𝓞 F) ∈ P :=
    (hPprime.mem_or_mem h1).resolve_left (fun h => hB ((intCast_mem_iff_of_natCast_mem hne hpP B).mp h))
  have hroot : (p : ℤ) ∣ (minpoly ℤ α).eval r := by
    refine (intCast_mem_iff_of_natCast_mem hne hpP _).mp ?_
    have hd : α - (r : 𝓞 F) ∣ ((minpoly ℤ α).map (algebraMap ℤ (𝓞 F))).eval α -
        ((minpoly ℤ α).map (algebraMap ℤ (𝓞 F))).eval (r : 𝓞 F) :=
      Polynomial.sub_dvd_eval_sub _ _ _
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval, zero_sub,
      Polynomial.eval_intCast_map, eq_intCast, Int.cast_id, dvd_neg] at hd
    obtain ⟨c, hc⟩ := hd; rw [hc]; exact P.mul_mem_right _ h3
  refine ⟨((primeAbove_isMaximal hp hroot).eq_of_le hne ?_).symm, hroot⟩
  rw [primeAbove, Ideal.span_le]
  rintro x (rfl | hx)
  · exact hpP
  · rw [Set.mem_singleton_iff.mp hx]; exact h3

theorem count_eq_multiplicity_absNorm_of_unique [DecidableEq (Ideal (𝓞 F))] {I 𝔭 : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) (h𝔭 : Ideal.absNorm 𝔭 = p)
    (huniq : ∀ P : Ideal (𝓞 F), P.IsPrime → (p : 𝓞 F) ∈ P → I ≤ P → P = 𝔭) :
    (normalizedFactors I).count 𝔭 = multiplicity p (Ideal.absNorm I) := by
  have hpp' := hpp.out
  have h𝔭bot : 𝔭 ≠ ⊥ := by rintro rfl; rw [Ideal.absNorm_bot] at h𝔭; exact hpp'.ne_zero h𝔭.symm
  have h𝔭top : 𝔭 ≠ ⊤ := by rintro rfl; rw [Ideal.absNorm_top] at h𝔭; exact hpp'.one_lt.ne h𝔭
  have hprod : 𝔭 ^ (normalizedFactors I).count 𝔭 *
      ((normalizedFactors I).filter (fun P => ¬ P = 𝔭)).prod = I := by
    rw [← Multiset.prod_replicate, ← Multiset.filter_eq', ← Multiset.prod_add,
      Multiset.filter_add_not (p := fun P => P = 𝔭), Ideal.prod_normalizedFactors_eq_self hI]
  have hJ : ¬ p ∣ Ideal.absNorm ((normalizedFactors I).filter (fun P => ¬ P = 𝔭)).prod := by
    intro hdvd
    obtain ⟨Q, hQmax, hQunder, hQdvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hpp' _ hdvd
    have hQprime : Q.IsPrime := hQmax.isPrime
    have hQ𝔭 : Q = 𝔭 := huniq Q hQprime (natCast_mem_of_under_eq hQunder)
      (Ideal.le_of_dvd (hQdvd.trans (Dvd.intro_left _ hprod)))
    rw [hQ𝔭] at hQdvd hQprime
    obtain ⟨P', hP'mem, hP'dvd⟩ :=
      (Ideal.prime_of_isPrime h𝔭bot hQprime).exists_mem_multiset_dvd hQdvd
    obtain ⟨hP'nf, hP'ne⟩ := Multiset.mem_filter.mp hP'mem
    have hP'prime := prime_of_normalized_factor P' hP'nf
    exact hP'ne (((Ideal.isPrime_of_prime hP'prime).isMaximal hP'prime.ne_zero).eq_of_le h𝔭top
      (Ideal.le_of_dvd hP'dvd))
  have hnorm := congrArg Ideal.absNorm hprod
  rw [map_mul, map_pow, h𝔭] at hnorm
  have hJ0 : Ideal.absNorm ((normalizedFactors I).filter (fun P => ¬ P = 𝔭)).prod ≠ 0 :=
    fun h0 => hJ (by rw [h0]; exact dvd_zero p)
  rw [← hnorm, Nat.multiplicity_mul (pow_ne_zero _ hpp'.ne_zero) hJ0, Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd hJ, add_zero]

theorem count_primeAbove_span_linear [DecidableEq (Ideal (𝓞 F))]
    (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {A B r : ℤ} (hB : ¬ (p : ℤ) ∣ B)
    (hr : (p : ℤ) ∣ A + B * r) (hβ : (A : 𝓞 F) + B * α ≠ 0) :
    (normalizedFactors (Ideal.span {(A : 𝓞 F) + B * α})).count (primeAbove α p r) =
      padicValInt p (Algebra.norm ℤ ((A : 𝓞 F) + B * α)) := by
  have hI : Ideal.span {(A : 𝓞 F) + B * α} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hβ
  have hval : padicValInt p (Algebra.norm ℤ ((A : 𝓞 F) + B * α)) =
      multiplicity p (Ideal.absNorm (Ideal.span {(A : 𝓞 F) + B * α})) := by
    rw [Ideal.absNorm_span_singleton]; rfl
  rw [hval]
  by_cases hroot : (p : ℤ) ∣ (minpoly ℤ α).eval r
  · refine count_eq_multiplicity_absNorm_of_unique hI (absNorm_primeAbove hp hroot) ?_
    intro P hP hpP hle
    exact (eq_primeAbove_of_mem hp hB hr P hpP ((Ideal.span_singleton_le_iff_mem (I := P)).mp hle)).1
  · have h0 : ¬ p ∣ Ideal.absNorm (Ideal.span {(A : 𝓞 F) + B * α}) := by
      intro hdvd
      obtain ⟨Q, hQmax, hQunder, hQdvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hpp.out _ hdvd
      have := hQmax.isPrime
      exact hroot (eq_primeAbove_of_mem hp hB hr Q (natCast_mem_of_under_eq hQunder)
        ((Ideal.span_singleton_le_iff_mem (I := Q)).mp (Ideal.le_of_dvd hQdvd))).2
    rw [multiplicity_eq_zero_of_not_dvd h0, Multiset.count_eq_zero]
    intro hmem
    have := Ideal.isPrime_of_prime (prime_of_normalized_factor _ hmem)
    exact hroot (eq_primeAbove_of_mem hp hB hr _ (natCast_mem_primeAbove α p r)
      ((Ideal.span_singleton_le_iff_mem (I := primeAbove α p r)).mp
        (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hmem)))).2

theorem span_natCast_eq_prod_three (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α)
    (h3 : Module.finrank ℚ F = 3) {r₁ r₂ r₃ : ℤ}
    (h₁ : (p : ℤ) ∣ (minpoly ℤ α).eval r₁) (h₂ : (p : ℤ) ∣ (minpoly ℤ α).eval r₂)
    (h₃ : (p : ℤ) ∣ (minpoly ℤ α).eval r₃)
    (h₁₂ : ¬ (p : ℤ) ∣ r₁ - r₂) (h₁₃ : ¬ (p : ℤ) ∣ r₁ - r₃) (h₂₃ : ¬ (p : ℤ) ∣ r₂ - r₃) :
    Ideal.span {(p : 𝓞 F)} = primeAbove α p r₁ * primeAbove α p r₂ * primeAbove α p r₃ := by
  have hpos := hpp.out.pos
  have m1 := primeAbove_isMaximal hp h₁
  have m2 := primeAbove_isMaximal hp h₂
  have m3 := primeAbove_isMaximal hp h₃
  have c12 : IsCoprime (primeAbove α p r₁) (primeAbove α p r₂) :=
    Ideal.isCoprime_iff_sup_eq.mpr (m1.coprime_of_ne m2 fun h => h₁₂ (primeAbove_inj hp h₁ h))
  have c13 : IsCoprime (primeAbove α p r₁) (primeAbove α p r₃) :=
    Ideal.isCoprime_iff_sup_eq.mpr (m1.coprime_of_ne m3 fun h => h₁₃ (primeAbove_inj hp h₁ h))
  have c23 : IsCoprime (primeAbove α p r₂) (primeAbove α p r₃) :=
    Ideal.isCoprime_iff_sup_eq.mpr (m2.coprime_of_ne m3 fun h => h₂₃ (primeAbove_inj hp h₂ h))
  have hle : Ideal.span {(p : 𝓞 F)} ≤
      primeAbove α p r₁ * primeAbove α p r₂ * primeAbove α p r₃ := by
    rw [Ideal.mul_eq_inf_of_isCoprime (c13.mul_left c23), Ideal.mul_eq_inf_of_isCoprime c12]
    refine le_inf (le_inf ?_ ?_) ?_
    · exact (Ideal.span_singleton_le_iff_mem (I := primeAbove α p r₁)).mpr (natCast_mem_primeAbove α p r₁)
    · exact (Ideal.span_singleton_le_iff_mem (I := primeAbove α p r₂)).mpr (natCast_mem_primeAbove α p r₂)
    · exact (Ideal.span_singleton_le_iff_mem (I := primeAbove α p r₃)).mpr (natCast_mem_primeAbove α p r₃)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hn := congrArg Ideal.absNorm hJ
  rw [absNorm_span_natCast_of_finrank h3, map_mul, map_mul, map_mul, absNorm_primeAbove hp h₁,
    absNorm_primeAbove hp h₂, absNorm_primeAbove hp h₃] at hn
  have hJ1 : Ideal.absNorm J = 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hpos hpos) hpos) (by rw [← hn]; ring)
  rw [Ideal.absNorm_eq_one_iff] at hJ1; rw [hJ, hJ1, Ideal.mul_top]

end Generic

section LocalClass

variable {F : Type*} [Field F] [NumberField F]

open Classical in
noncomputable def factorsOver (p : ℕ) (I : Ideal (𝓞 F)) : Multiset (Ideal (𝓞 F)) :=
  (normalizedFactors I).filter fun P => (p : 𝓞 F) ∈ P

noncomputable def localClass (p : ℕ) (I : Ideal (𝓞 F)) : ClassGroup (𝓞 F) :=
  ((factorsOver p I).map idealClass).prod

theorem localClass_eq_prod_pow_count [DecidableEq (Ideal (𝓞 F))] {q : ℕ} (I : Ideal (𝓞 F))
    (t : Finset (Ideal (𝓞 F))) (ht : ∀ P ∈ normalizedFactors I, (q : 𝓞 F) ∈ P → P ∈ t)
    (ht' : ∀ P ∈ t, (q : 𝓞 F) ∈ P) :
    localClass q I = ∏ P ∈ t, idealClass P ^ (normalizedFactors I).count P := by
  classical
  rw [localClass, Finset.prod_multiset_map_count]
  have hsub : (factorsOver q I).toFinset ⊆ t := fun P hP => by
    obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hP)
    exact ht P h1 h2
  rw [Finset.prod_subset hsub (fun P _ hP => by
    rw [Multiset.count_eq_zero_of_notMem (fun h => hP (Multiset.mem_toFinset.mpr h)), pow_zero])]
  refine Finset.prod_congr rfl fun P hP => ?_
  unfold factorsOver
  rw [Multiset.count_filter_of_pos (p := fun P : Ideal (𝓞 F) => (q : 𝓞 F) ∈ P) (ht' P hP)]

theorem prod_localClass {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime)
    (hs' : ∀ q : ℕ, q.Prime → q ∣ Ideal.absNorm I → q ∈ s) :
    ∏ q ∈ s, localClass q I = idealClass I := by
  classical
  rw [← prod_idealClass_normalizedFactors hI]
  unfold localClass factorsOver
  refine prod_filter_map_prod_eq s (fun q P => (q : 𝓞 F) ∈ P) idealClass _ ?_
  intro P hP
  have hPprime : Prime P := prime_of_normalized_factor P hP
  have : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have : NeZero P := ⟨hPprime.ne_zero⟩
  have hq := Nat.absNorm_under_prime P
  refine ⟨Ideal.absNorm (Ideal.under ℤ P), hs' _ hq ((Int.absNorm_under_dvd_absNorm P).trans
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hP)))),
    Int.absNorm_under_mem P, fun j hj hjP => ?_⟩
  have h1 : ((j : ℤ) : 𝓞 F) ∈ P := by simpa using hjP
  rw [Int.cast_mem_ideal_iff, Int.natCast_dvd_natCast] at h1
  exact ((Nat.prime_dvd_prime_iff_eq hq (hs j hj)).mp h1).symm

theorem prod_localClass_span_singleton {β : 𝓞 F} (hβ : β ≠ 0) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime)
    (hs' : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ Algebra.norm ℤ β → q ∈ s) :
    ∏ q ∈ s, localClass q (Ideal.span {β}) = 1 := by
  rw [prod_localClass (mt Ideal.span_singleton_eq_bot.mp hβ) s hs, idealClass_span_singleton]
  intro q hq hdvd; rw [Ideal.absNorm_span_singleton] at hdvd
  exact hs' q hq (Int.natCast_dvd.mpr hdvd)

theorem localClass_span_linear {α : 𝓞 F} {p : ℕ} [hpp : Fact p.Prime]
    (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent α) {A B r : ℤ} (hB : ¬ (p : ℤ) ∣ B)
    (hr : (p : ℤ) ∣ A + B * r) (hβ : (A : 𝓞 F) + B * α ≠ 0) :
    localClass p (Ideal.span {(A : 𝓞 F) + B * α}) =
      idealClass (primeAbove α p r) ^ padicValInt p (Algebra.norm ℤ ((A : 𝓞 F) + B * α)) := by
  classical
  have h1 := localClass_eq_prod_pow_count (q := p) (Ideal.span {(A : 𝓞 F) + B * α})
    {primeAbove α p r}
    (fun P hP hpP => by
      have := Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)
      rw [Finset.mem_singleton]
      exact (eq_primeAbove_of_mem hp hB hr P hpP
        ((Ideal.span_singleton_le_iff_mem (I := P)).mp
          (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hP)))).1)
    (fun P hP => by rw [Finset.mem_singleton.mp hP]; exact natCast_mem_primeAbove α p r)
  rw [h1, Finset.prod_singleton, count_primeAbove_span_linear hp hB hr hβ]

end LocalClass

section Exponent

variable {F : Type*} [Field F] [NumberField F]

omit [NumberField F] in
theorem not_dvd_exponent_of_intCast_mem_conductor {α : 𝓞 F} {p : ℕ} [hpp : Fact p.Prime] {d : ℤ}
    (hd : (d : 𝓞 F) ∈ conductor ℤ α) (hpd : ¬ (p : ℤ) ∣ d) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent α := by
  rw [NumberField.RingOfIntegers.not_dvd_exponent_iff, codisjoint_iff, Ideal.eq_top_iff_one]
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hpp.out).coprime_iff_not_dvd.mpr hpd
  have h1 : a * (p : ℤ) + b * d ∈
      Ideal.comap (algebraMap ℤ (𝓞 F)) (conductor ℤ α) ⊔ Ideal.span {(p : ℤ)} := by
    refine Submodule.mem_sup.mpr ⟨b * d, ?_, a * (p : ℤ), ?_, by ring⟩
    · have e : algebraMap ℤ (𝓞 F) (b * d) = (b : 𝓞 F) * (d : 𝓞 F) := by simp
      rw [Ideal.mem_comap, e]; exact Ideal.mul_mem_left _ _ hd
    · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  rwa [hab] at h1

theorem exists_intCast_mem_conductor_sq_mul (α : 𝓞 F) (B : PowerBasis ℚ F) (hB : B.gen = (α : F))
    (d : ℤ) (hd : Algebra.discr ℚ B.basis = (d : ℚ)) :
    ∃ t : ℤ, (t : 𝓞 F) ∈ conductor ℤ α ∧ d = t ^ 2 * NumberField.discr F := by
  classical
  let σ := (NumberField.integralBasis F).indexEquiv B.basis
  let e := (NumberField.integralBasis F).reindex σ
  let e' := (NumberField.RingOfIntegers.basis F).reindex σ
  let T : Matrix (Fin B.dim) (Fin B.dim) ℤ := e'.toMatrix (fun j => α ^ (j : ℕ))
  have hT : e.toMatrix B.basis = T.map (Int.castRingHom ℚ) := by
    ext i j
    have h1 : B.basis j = algebraMap (𝓞 F) F (α ^ (j : ℕ)) := by
      rw [PowerBasis.basis_eq_pow, hB]; exact (map_pow (algebraMap (𝓞 F) F) α _).symm
    rw [Module.Basis.toMatrix_apply, Matrix.map_apply, h1]
    show ((NumberField.integralBasis F).reindex σ).repr _ i =
      Int.castRingHom ℚ (((NumberField.RingOfIntegers.basis F).reindex σ).repr _ i)
    rw [Module.Basis.repr_reindex_apply, Module.Basis.repr_reindex_apply,
      NumberField.integralBasis_repr_apply]; rfl
  have hsum : ∀ j : Fin B.dim, α ^ (j : ℕ) = ∑ i, T i j • e' i := fun j =>
    (e'.sum_repr (α ^ (j : ℕ))).symm
  have hdet : ∀ k, T.det • e' k = ∑ j, T.adjugate j k • α ^ (j : ℕ) := fun k => by
    have h1 : ∀ i, ∑ j, T.adjugate j k * T i j = if i = k then T.det else 0 := fun i => by
      have h := congrFun (congrFun (Matrix.mul_adjugate T) i) k
      rw [Matrix.mul_apply] at h
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
      rw [← h]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    calc T.det • e' k = ∑ i, (if i = k then T.det else 0) • e' i := by simp [ite_smul]
      _ = ∑ i, ∑ j, (T.adjugate j k * T i j) • e' i :=
          Finset.sum_congr rfl fun i _ => by rw [← h1 i, Finset.sum_smul]
      _ = ∑ j, ∑ i, (T.adjugate j k * T i j) • e' i := Finset.sum_comm
      _ = ∑ j, T.adjugate j k • α ^ (j : ℕ) := Finset.sum_congr rfl fun j _ => by
          rw [hsum j, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  refine ⟨T.det, ?_, ?_⟩
  · rw [mem_conductor_iff]; intro x
    have hx : (T.det : 𝓞 F) * x = ∑ k, e'.repr x k • (T.det • e' k) := by
      have h := congrArg (fun y => (T.det : 𝓞 F) * y) (e'.sum_repr x)
      simp only [Finset.mul_sum] at h
      rw [← h]; exact Finset.sum_congr rfl fun k _ => by simp only [zsmul_eq_mul]; ring
    rw [hx]
    refine Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ ?_ _
    rw [hdet k]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ α) _) _
  · have h1 : Algebra.discr ℚ B.basis = (e.toMatrix B.basis).det ^ 2 * Algebra.discr ℚ e := by
      conv_lhs => rw [← e.toMatrix_map_vecMul B.basis]
      rw [Algebra.discr_of_matrix_vecMul]
    have h2 : Algebra.discr ℚ e = (NumberField.discr F : ℚ) := by
      show Algebra.discr ℚ ⇑((NumberField.integralBasis F).reindex σ) = _
      rw [Module.Basis.coe_reindex, Algebra.discr_reindex, NumberField.coe_discr]
    have h3 : (e.toMatrix B.basis).det = ((T.det : ℤ) : ℚ) := by
      rw [hT, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    have h4 : (d : ℚ) = ((T.det ^ 2 * NumberField.discr F : ℤ) : ℚ) := by
      rw [← hd, h1, h2, h3]; push_cast; ring
    exact_mod_cast h4

theorem not_dvd_exponent_of_not_sq_dvd_discr (α : 𝓞 F) {p : ℕ} [Fact p.Prime] (B : PowerBasis ℚ F)
    (hB : B.gen = (α : F)) (d : ℤ) (hd : Algebra.discr ℚ B.basis = (d : ℚ))
    (hpd : ¬ (p : ℤ) ^ 2 ∣ d) : ¬ p ∣ NumberField.RingOfIntegers.exponent α := by
  obtain ⟨t, ht, hdt⟩ := exists_intCast_mem_conductor_sq_mul α B hB d hd
  refine not_dvd_exponent_of_intCast_mem_conductor ht fun hpt => hpd ?_
  rw [hdt]; exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpt 2) _

end Exponent

section Good29

def badPrimes29 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 31, 41, 43, 61, 241]

theorem gZ_eval (r : ℤ) : gZ.eval r = r ^ 3 + r ^ 2
    - 432098931866094755494954434324759260556288873949381727275798160 * r
    + 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808 := by
  unfold gZ
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]

theorem minpoly_θ'_eval (r : ℤ) : (minpoly ℤ θ').eval r = r ^ 3 + r ^ 2
    - 432098931866094755494954434324759260556288873949381727275798160 * r
    + 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808 := by
  rw [minpoly_θ', gZ_eval]

theorem not_dvd_exponent_of_not_sq_dvd_disc {p : ℕ} [Fact p.Prime] (h : ¬ (p : ℤ) ^ 2 ∣ discG) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent θ' :=
  not_dvd_exponent_of_not_sq_dvd_discr θ' (AdjoinRoot.powerBasis E.f_ne_zero)
    (AdjoinRoot.powerBasis_gen E.f_ne_zero) discG discr_powerBasis h

theorem not_dvd_exponent_of_good (p : ℕ) (hp : p.Prime) (hgood : p ∉ badPrimes29) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent θ' := by
  have : Fact p.Prime := ⟨hp⟩
  refine not_dvd_exponent_of_not_sq_dvd_disc ?_
  intro hd
  rw [discG_factorisation] at hd
  have hq : ∀ q e : ℕ, q.Prime → q ∈ badPrimes29 → ¬ p ∣ q ^ e := fun q e hqp hqm hdv =>
    hgood (((Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hdv)) ▸ hqm)
  have hA : ¬ p ∣ 2 ^ 27 * 3 ^ 7 * 5 ^ 7 * 7 ^ 4 * 11 ^ 5 * 13 ^ 3 * 17 ^ 4 * 31 ^ 3 *
      41 ^ 2 * 43 ^ 2 * 61 ^ 2 * 241 ^ 2 := by
    intro h
    simp only [Nat.Prime.dvd_mul hp] at h
    rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact hq 2 27 (by norm_num) (by decide) h
    · exact hq 3 7 (by norm_num) (by decide) h
    · exact hq 5 7 (by norm_num) (by decide) h
    · exact hq 7 4 (by norm_num) (by decide) h
    · exact hq 11 5 (by norm_num) (by decide) h
    · exact hq 13 3 (by norm_num) (by decide) h
    · exact hq 17 4 (by norm_num) (by decide) h
    · exact hq 31 3 (by norm_num) (by decide) h
    · exact hq 41 2 (by norm_num) (by decide) h
    · exact hq 43 2 (by norm_num) (by decide) h
    · exact hq 61 2 (by norm_num) (by decide) h
    · exact hq 241 2 (by norm_num) (by decide) h
  have hdN : p ^ 2 ∣ 2 ^ 27 * 3 ^ 7 * 5 ^ 7 * 7 ^ 4 * 11 ^ 5 * 13 ^ 3 * 17 ^ 4 * 31 ^ 3 *
      41 ^ 2 * 43 ^ 2 * 61 ^ 2 * 241 ^ 2 * (233 * 4139 * rem29) := by
    refine Int.natCast_dvd_natCast.mp ?_
    rw [← dvd_neg] at hd; unfold rem29; push_cast; convert hd using 1; ring
  exact hp.not_isUnit (squarefree_cofactor29_nat p
    (by rw [← pow_two]; exact hp.prime.pow_dvd_of_dvd_mul_left 2 hA hdN))

theorem not_dvd_exponent_233 : ¬ 233 ∣ NumberField.RingOfIntegers.exponent θ' :=
  not_dvd_exponent_of_good 233 prime_233 (by decide)

theorem not_dvd_exponent_4139 : ¬ 4139 ∣ NumberField.RingOfIntegers.exponent θ' :=
  not_dvd_exponent_of_good 4139 prime_4139 (by decide)

theorem idealClass_mem_of_forall_primeAbove_mem_θ' {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ') (H : Subgroup (ClassGroup (𝓞 K)))
    (hH : ∀ r : ℤ, 0 ≤ r → r < p → (p : ℤ) ∣ gZ.eval r → idealClass (primeAbove θ' p r) ∈ H)
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : (p : 𝓞 K) ∈ P) : idealClass P ∈ H :=
  idealClass_mem_of_forall_primeAbove_mem hp finrank_K H
    (fun r h0 h1 h2 => hH r h0 h1 (by rwa [minpoly_θ'] at h2)) P hP

end Good29

end Conjectures.MathEncyclopedia.ExactRank29
end

section
open NumberField UniqueFactorizationMonoid

namespace Conjectures.MathEncyclopedia.ExactRank29.BadKD

section Generic

variable {F : Type*} [Field F] [NumberField F]

theorem eq_and_eq_of_dvd_of_mul_dvd {a b A B : ℕ} (hA : 0 < A) (hB : 0 < B) (ha : a ∣ A)
    (hb : b ∣ B) (h : A * B ∣ a * b) : a = A ∧ b = B := by
  have ha' : a ≤ A := Nat.le_of_dvd hA ha
  have hb' : b ≤ B := Nat.le_of_dvd hB hb
  have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha hA
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb hB
  have hab : A * B ≤ a * b := Nat.le_of_dvd (Nat.mul_pos ha0 hb0) h
  constructor
  · by_contra hne; exact absurd hab (not_le.mpr (lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (lt_of_le_of_ne ha' hne) hb0) (Nat.mul_le_mul_left A hb')))
  · by_contra hne; exact absurd hab (not_le.mpr (lt_of_lt_of_le
      (mul_lt_mul_of_pos_left (lt_of_le_of_ne hb' hne) ha0) (Nat.mul_le_mul_right B ha')))

omit [NumberField F] in
theorem span_singleton_ne_bot {x : 𝓞 F} (hx : x ≠ 0) : Ideal.span {x} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]; exact hx

omit [NumberField F] in
theorem left_mem_span_pair (a b : 𝓞 F) : a ∈ Ideal.span {a, b} :=
  Ideal.subset_span (Set.mem_insert _ _)

omit [NumberField F] in
theorem right_mem_span_pair (a b : 𝓞 F) : b ∈ Ideal.span {a, b} :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

omit [NumberField F] in
theorem span_pair_le {a b : 𝓞 F} {I : Ideal (𝓞 F)} (ha : a ∈ I) (hb : b ∈ I) :
    Ideal.span {a, b} ≤ I := by
  rw [Ideal.span_le]; rintro x (rfl | rfl) <;> assumption

omit [NumberField F] in
theorem span_pair_mul_span_pair_le (c a b : 𝓞 F) :
    Ideal.span {c, a} * Ideal.span {c, b} ≤ Ideal.span {c, a * b} := by
  have hc := left_mem_span_pair c (a * b)
  rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
  rintro x (rfl | rfl | rfl | rfl)
  · exact (Ideal.span {c, a * b}).mul_mem_left _ hc
  · exact (Ideal.span {c, a * b}).mul_mem_right _ hc
  · exact (Ideal.span {c, a * b}).mul_mem_left _ hc
  · exact right_mem_span_pair c (a * b)

omit [NumberField F] in
theorem span_pair_le_span_of_dvd {c x : 𝓞 F} (h : c ∣ x) :
    Ideal.span {c, x} ≤ Ideal.span {c} :=
  span_pair_le (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton.mpr h)

theorem eq_of_le_of_absNorm_dvd {I J : Ideal (𝓞 F)} (hJ : J ≠ ⊥) (h : I ≤ J)
    (hd : Ideal.absNorm I ∣ Ideal.absNorm J) : I = J := by
  obtain ⟨L, rfl⟩ := Ideal.dvd_iff_le.mpr h
  have hJ0 : Ideal.absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  rw [map_mul] at hd
  have hL : Ideal.absNorm L = 1 :=
    Nat.dvd_one.mp ((mul_dvd_mul_iff_left hJ0).mp (by rwa [mul_one]))
  rw [Ideal.absNorm_eq_one_iff.mp hL, Ideal.mul_top]

theorem eq_of_isPrime_of_le {P Q : Ideal (𝓞 F)} (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hP : P.IsPrime)
    (h : Q ≤ P) : P = Q := ((hQ.isMaximal hQ0).eq_of_le hP.ne_top h).symm

omit [NumberField F] in
theorem le_of_pow_le {I P : Ideal (𝓞 F)} (hP : P.IsPrime) {n : ℕ} (h : I ^ n ≤ P) : I ≤ P :=
  fun _ hx => hP.mem_of_pow_mem n (h (Ideal.pow_mem_pow hx n))

theorem mem_pow_of_mul_mem {Q : Ideal (𝓞 F)} (hQ : Prime Q) {a b : 𝓞 F} {k : ℕ}
    (h : a * b ∈ Q ^ k) (hb : b ∉ Q) : a ∈ Q ^ k := by
  rw [← Ideal.dvd_span_singleton] at h ⊢
  rw [← Ideal.span_singleton_mul_span_singleton] at h
  exact hQ.pow_dvd_of_dvd_mul_right k (fun hd => hb (Ideal.dvd_span_singleton.mp hd)) h

theorem count_normalizedFactors_eq_multiplicity [DecidableEq (Ideal (𝓞 F))] {Q I : Ideal (𝓞 F)}
    (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hI : I ≠ ⊥) :
    (normalizedFactors I).count Q = multiplicity Q I := by
  have hP : Prime Q := Ideal.prime_of_isPrime hQ0 hQ
  have hI0 : I ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have h := emultiplicity_eq_count_normalizedFactors hP.irreducible hI0
  rw [normalize_eq, (FiniteMultiplicity.of_prime_left hP hI0).emultiplicity_eq_multiplicity] at h
  exact_mod_cast h.symm

theorem multiplicity_pow_mul_of_ne {Q Q' J : Ideal (𝓞 F)} (hQ' : Q'.IsPrime) (hQ'0 : Q' ≠ ⊥)
    (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hne : Q' ≠ Q) (a : ℕ) (hJ : J ≠ ⊥) :
    multiplicity Q' (Q ^ a * J) = multiplicity Q' J := by
  have hP' : Prime Q' := Ideal.prime_of_isPrime hQ'0 hQ'
  have hnd : ¬ Q' ∣ Q ^ a := fun h =>
    hne ((hQ.isMaximal hQ0).eq_of_le hQ'.ne_top (Ideal.dvd_iff_le.mp (hP'.dvd_of_dvd_pow h))).symm
  have hQ0' : Q ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hJ0' : J ≠ 0 := by rwa [Ideal.zero_eq_bot]
  rw [multiplicity_mul hP' (FiniteMultiplicity.of_prime_left hP' (mul_ne_zero (pow_ne_zero a hQ0') hJ0')),
    multiplicity_eq_zero_of_not_dvd hnd, zero_add]

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

theorem le_exp_of_natAbs {s n m : ℕ} {N : ℤ} (hN : N.natAbs = p ^ s * m) (hm : ¬ p ∣ m)
    (h1 : (p : ℤ) ^ n ∣ N) : n ≤ s := by
  have h1' : p ^ n ∣ N.natAbs := Int.natCast_dvd.mp (by exact_mod_cast h1)
  rw [hN] at h1'
  have hcop : Nat.Coprime (p ^ n) m :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hm)
  exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp (hcop.dvd_of_dvd_mul_right h1')

omit hp in
theorem exp_le_of_natAbs {s n m : ℕ} {N : ℤ} (hN : N.natAbs = p ^ s * m)
    (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ N) : s ≤ n := by
  by_contra hlt; rw [not_le] at hlt; apply h2
  exact_mod_cast Int.natCast_dvd.mpr
    (hN ▸ Dvd.dvd.mul_right (pow_dvd_pow p (Nat.succ_le_of_lt hlt)) m)

theorem not_dvd_of_mul_eq {q D N M : ℤ} {m f : ℕ} (h : D * N = M) (hD : q ^ m ∣ D)
    (hM : ¬ q ^ (m + f) ∣ M) : ¬ q ^ f ∣ N :=
  fun hN => hM (by rw [← h, pow_add]; exact mul_dvd_mul hD hN)

theorem ne_bot_of_absNorm_eq_pow {Q : Ideal (𝓞 F)} {f : ℕ} (hQ : Ideal.absNorm Q = p ^ f) :
    Q ≠ ⊥ := by
  rintro rfl; rw [Ideal.absNorm_bot] at hQ; exact pow_ne_zero f hp.out.ne_zero hQ.symm

theorem ne_top_of_absNorm_eq_pow {Q : Ideal (𝓞 F)} {f : ℕ} (hf : f ≠ 0)
    (hQ : Ideal.absNorm Q = p ^ f) : Q ≠ ⊤ := by
  rintro rfl; rw [Ideal.absNorm_top] at hQ
  have h1 : 1 < p ^ f := Nat.one_lt_pow hf hp.out.one_lt; omega

theorem ne_bot_of_absNorm {Q : Ideal (𝓞 F)} (hQ : Ideal.absNorm Q = p) : Q ≠ ⊥ :=
  ne_bot_of_absNorm_eq_pow (f := 1) (by rw [hQ, pow_one])

theorem ne_top_of_absNorm {Q : Ideal (𝓞 F)} (hQ : Ideal.absNorm Q = p) : Q ≠ ⊤ :=
  ne_top_of_absNorm_eq_pow (f := 1) one_ne_zero (by rw [hQ, pow_one])

theorem isPrime_of_absNorm {Q : Ideal (𝓞 F)} (hQ : Ideal.absNorm Q = p) : Q.IsPrime :=
  Ideal.isPrime_of_irreducible_absNorm (by rw [hQ]; exact hp.out.prime.irreducible)

omit hp in
theorem natCast_mem_of_absNorm {Q : Ideal (𝓞 F)} (hQ : Ideal.absNorm Q = p) : (p : 𝓞 F) ∈ Q := by
  have h := Ideal.absNorm_mem Q; rwa [hQ] at h

omit hp in
theorem natCast_mem_of_absNorm_eq_pow {Q : Ideal (𝓞 F)} {f : ℕ} (hQ : Q.IsPrime)
    (hN : Ideal.absNorm Q = p ^ f) : (p : 𝓞 F) ∈ Q := by
  have h := Ideal.absNorm_mem Q; rw [hN, Nat.cast_pow] at h; exact hQ.mem_of_pow_mem f h

theorem exists_int_sub_mem {Q : Ideal (𝓞 F)} (hQ : Ideal.absNorm Q = p) (x : 𝓞 F) :
    ∃ n : ℤ, x - (n : 𝓞 F) ∈ Q := by
  have hcard : Nat.card (𝓞 F ⧸ Q) = p := by rw [← Ideal.absNorm_eq_natCard]; exact hQ
  have h1 : (Ideal.Quotient.mk Q) 1 ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.eq_top_iff_one]; exact ne_top_of_absNorm hQ
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (mem_zmultiples_of_prime_card hcard h1 : (Ideal.Quotient.mk Q) x ∈ _)
  exact ⟨n, by rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← hn]; simp⟩

theorem exists_maximal_of_dvd_absNorm {J : Ideal (𝓞 F)} (h : p ∣ Ideal.absNorm J) :
    ∃ P : Ideal (𝓞 F), P.IsMaximal ∧ J ≤ P ∧ (p : 𝓞 F) ∈ P := by
  obtain ⟨P, hP, hunder, hdvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp.out J h
  exact ⟨P, hP, Ideal.le_of_dvd hdvd, natCast_mem_of_under_eq hunder⟩

theorem absNorm_span_pair_dvd (h3 : Module.finrank ℚ F = 3) {π : 𝓞 F} (f : ℕ)
    (hN : ¬ (p : ℤ) ^ (f + 1) ∣ Algebra.norm ℤ π) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 F), π}) ∣ p ^ f := by
  have h1 : Ideal.absNorm (Ideal.span {(p : 𝓞 F), π}) ∣ p ^ 3 := by
    have h := Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (left_mem_span_pair (p : 𝓞 F) π)))
    rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank, h3] at h
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp h1
  rw [hk]; apply pow_dvd_pow; by_contra hlt; rw [not_le] at hlt; apply hN
  have h2 : (Ideal.absNorm (Ideal.span {(p : 𝓞 F), π}) : ℤ) ∣ Algebra.norm ℤ π :=
    Ideal.absNorm_dvd_norm_of_mem (right_mem_span_pair _ _)
  rw [hk] at h2; push_cast at h2
  exact (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hlt)).trans h2

theorem eq_of_mul_le_span (h3 : Module.finrank ℚ F = 3) {I1 I2 : Ideal (𝓞 F)} {a b : ℕ}
    (hab : a + b = 3) (h1 : Ideal.absNorm I1 ∣ p ^ a) (h2 : Ideal.absNorm I2 ∣ p ^ b)
    (hle : I1 * I2 ≤ Ideal.span {(p : 𝓞 F)}) :
    Ideal.absNorm I1 = p ^ a ∧ Ideal.absNorm I2 = p ^ b ∧
      Ideal.span {(p : 𝓞 F)} = I1 * I2 := by
  have hpos : 0 < p := hp.out.pos
  have hN : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ a * p ^ b := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, h3, ← pow_add, hab]
  have hd : p ^ a * p ^ b ∣ Ideal.absNorm I1 * Ideal.absNorm I2 := by
    rw [← hN, ← map_mul]; exact Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨e1, e2⟩ := eq_and_eq_of_dvd_of_mul_dvd (pow_pos hpos a) (pow_pos hpos b) h1 h2 hd
  have hbot : Ideal.span {(p : 𝓞 F)} ≠ ⊥ :=
    span_singleton_ne_bot (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  exact ⟨e1, e2, (eq_of_le_of_absNorm_dvd hbot hle (Eq.dvd (by rw [map_mul, e1, e2, hN]))).symm⟩

theorem shapeT (h3 : Module.finrank ℚ F = 3) {π1 π2 π3 w : 𝓞 F}
    (h1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π1) (h2 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π2)
    (h3' : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π3) (hid : π1 * π2 * π3 = (p : 𝓞 F) * w) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 F), π1}) = p ∧
    Ideal.absNorm (Ideal.span {(p : 𝓞 F), π2}) = p ∧
    Ideal.absNorm (Ideal.span {(p : 𝓞 F), π3}) = p ∧
    Ideal.span {(p : 𝓞 F)} =
      Ideal.span {(p : 𝓞 F), π1} * Ideal.span {(p : 𝓞 F), π2} * Ideal.span {(p : 𝓞 F), π3} := by
  have d1 := absNorm_span_pair_dvd h3 1 h1
  have d2 := absNorm_span_pair_dvd h3 1 h2
  have d3 := absNorm_span_pair_dvd h3 1 h3'
  rw [pow_one] at d2 d3
  have d23 : Ideal.absNorm (Ideal.span {(p : 𝓞 F), π2} * Ideal.span {(p : 𝓞 F), π3}) ∣ p ^ 2 := by
    rw [map_mul, pow_two]; exact mul_dvd_mul d2 d3
  have hle : Ideal.span {(p : 𝓞 F), π1} *
      (Ideal.span {(p : 𝓞 F), π2} * Ideal.span {(p : 𝓞 F), π3}) ≤ Ideal.span {(p : 𝓞 F)} :=
    ((Ideal.mul_mono le_rfl (span_pair_mul_span_pair_le _ π2 π3)).trans
      (span_pair_mul_span_pair_le _ π1 (π2 * π3))).trans
      (span_pair_le_span_of_dvd ⟨w, by rw [← hid]; ring⟩)
  obtain ⟨e1, e23, hs⟩ := eq_of_mul_le_span h3 (a := 1) (b := 2) rfl d1 d23 hle
  rw [pow_one] at e1; rw [map_mul] at e23
  obtain ⟨e2, e3⟩ := eq_and_eq_of_dvd_of_mul_dvd hp.out.pos hp.out.pos d2 d3
    (Eq.dvd (by rw [e23, pow_two]))
  exact ⟨e1, e2, e3, by rw [mul_assoc]; exact hs⟩

theorem shapeR (h3 : Module.finrank ℚ F = 3) {π1 π2 w : 𝓞 F}
    (h1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π1) (h2 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π2)
    (hid : π1 * π2 ^ 2 = (p : 𝓞 F) * w) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 F), π1}) = p ∧
    Ideal.absNorm (Ideal.span {(p : 𝓞 F), π2}) = p ∧
    Ideal.span {(p : 𝓞 F)} = Ideal.span {(p : 𝓞 F), π1} * Ideal.span {(p : 𝓞 F), π2} ^ 2 := by
  obtain ⟨e1, e2, -, hs⟩ := shapeT h3 h1 h2 h2 (w := w) (by rw [← hid]; ring)
  exact ⟨e1, e2, by rw [pow_two, ← mul_assoc]; exact hs⟩

theorem shapeA (h3 : Module.finrank ℚ F = 3) {π1 π2 w : 𝓞 F}
    (h1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π1) (h2 : ¬ (p : ℤ) ^ 3 ∣ Algebra.norm ℤ π2)
    (hid : π1 * π2 = (p : 𝓞 F) * w) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 F), π1}) = p ∧
    Ideal.absNorm (Ideal.span {(p : 𝓞 F), π2}) = p ^ 2 ∧
    Ideal.span {(p : 𝓞 F)} = Ideal.span {(p : 𝓞 F), π1} * Ideal.span {(p : 𝓞 F), π2} := by
  have hle : Ideal.span {(p : 𝓞 F), π1} * Ideal.span {(p : 𝓞 F), π2} ≤ Ideal.span {(p : 𝓞 F)} :=
    (span_pair_mul_span_pair_le _ π1 π2).trans (span_pair_le_span_of_dvd ⟨w, hid⟩)
  obtain ⟨e1, e2, hs⟩ := eq_of_mul_le_span h3 (a := 1) (b := 2) rfl
    (absNorm_span_pair_dvd h3 1 h1) (absNorm_span_pair_dvd h3 2 h2) hle
  rw [pow_one] at e1; exact ⟨e1, e2, hs⟩

theorem isPrime_of_absNorm_sq {Q : Ideal (𝓞 F)} (hQ : Ideal.absNorm Q = p ^ 2)
    (x : 𝓞 F) (s t : ℤ) (hx : x ^ 2 + (s : 𝓞 F) * x + (t : 𝓞 F) ∈ Q)
    (hirr : ∀ n : ZMod p, n ^ 2 + (s : ZMod p) * n + (t : ZMod p) ≠ 0) : Q.IsPrime := by
  have hQtop : Q ≠ ⊤ := ne_top_of_absNorm_eq_pow two_ne_zero hQ
  have hQbot : Q ≠ ⊥ := ne_bot_of_absNorm_eq_pow hQ
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal Q hQtop
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp.out).mp (hQ ▸ Ideal.absNorm_dvd_absNorm_of_le hle)
  have hk2 : k = 2 := by
    by_contra hne
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [pow_zero] at hk'; exact hM.ne_top (Ideal.absNorm_eq_one_iff.mp hk')
    · rw [pow_one] at hk'
      obtain ⟨n, hn⟩ := exists_int_sub_mem hk' x
      have hmem : ((n ^ 2 + s * n + t : ℤ) : 𝓞 F) ∈ M := by
        have e : ((n ^ 2 + s * n + t : ℤ) : 𝓞 F) =
            (x ^ 2 + (s : 𝓞 F) * x + (t : 𝓞 F)) - (x - (n : 𝓞 F)) * (x + (n : 𝓞 F) + (s : 𝓞 F)) := by
          push_cast; ring
        rw [e]; exact M.sub_mem (hle hx) (M.mul_mem_right _ hn)
      have hdvd := (intCast_mem_iff_of_natCast_mem hM.ne_top (natCast_mem_of_absNorm hk') _).mp hmem
      have h0 := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hdvd
      push_cast at h0; exact hirr (n : ZMod p) h0
  subst hk2
  have hMbot : M ≠ ⊥ := fun h0 => hQbot (le_bot_iff.mp (h0 ▸ hle))
  rw [eq_of_le_of_absNorm_dvd hMbot hle (Eq.dvd (by rw [hQ, hk']))]
  exact hM.isPrime

omit hp in
theorem multiplicity_span_natCast {Q J : Ideal (𝓞 F)} (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) {e : ℕ}
    (hspan : Ideal.span {(p : 𝓞 F)} = Q ^ e * J) (hJ : ¬ J ≤ Q) :
    multiplicity Q (Ideal.span {(p : 𝓞 F)}) = e := by
  have hP : Prime Q := Ideal.prime_of_isPrime hQ0 hQ
  rw [hspan]
  refine multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl) (fun h => hJ ?_)
  rw [pow_succ] at h
  exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left (pow_ne_zero e hP.ne_zero)).mp h)

theorem intCast_mem_pow_iff {Q : Ideal (𝓞 F)} (hQ : Ideal.absNorm Q = p)
    (hp2 : (p : 𝓞 F) ∉ Q ^ 2) (j : ℕ) (n : ℤ) :
    (n : 𝓞 F) ∈ Q ^ j ↔ (p : ℤ) ^ j ∣ n := by
  have hQp : Prime Q := Ideal.prime_of_isPrime (ne_bot_of_absNorm hQ) (isPrime_of_absNorm hQ)
  have hpQ : (p : 𝓞 F) ∈ Q := natCast_mem_of_absNorm hQ
  have hQtop : Q ≠ ⊤ := ne_top_of_absNorm hQ
  constructor
  · induction j generalizing n with
    | zero => intro _; simp
    | succ j ih =>
      intro hn
      obtain ⟨m, rfl⟩ := (intCast_mem_iff_of_natCast_mem hQtop hpQ n).mp
        (Ideal.pow_le_self (Nat.succ_ne_zero j) hn)
      have hm : (m : 𝓞 F) ∈ Q ^ j := by
        rw [Int.cast_mul, Int.cast_natCast] at hn
        obtain ⟨J, hJ⟩ : Q ∣ Ideal.span {(p : 𝓞 F)} := Ideal.dvd_span_singleton.mpr hpQ
        have hJQ : ¬ Q ∣ J := by
          rintro ⟨L, rfl⟩; apply hp2
          rw [← Ideal.dvd_span_singleton, hJ, pow_two, ← mul_assoc]; exact Dvd.intro _ rfl
        rw [← Ideal.dvd_span_singleton, ← Ideal.span_singleton_mul_span_singleton, hJ,
          pow_succ', mul_assoc] at hn
        exact Ideal.dvd_span_singleton.mp (hQp.pow_dvd_of_dvd_mul_left j hJQ
          ((mul_dvd_mul_iff_left hQp.ne_zero).mp hn))
      rw [pow_succ']; exact mul_dvd_mul_left _ (ih m hm)
  · rintro ⟨m, rfl⟩
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact (Q ^ j).mul_mem_right _ (Ideal.pow_mem_pow hpQ j)

theorem multiplicity_linear {Q : Ideal (𝓞 F)} (hQ : Ideal.absNorm Q = p)
    (hp2 : (p : 𝓞 F) ∉ Q ^ 2) {t : 𝓞 F} {R : ℤ} {k : ℕ} (ht : t - (R : 𝓞 F) ∈ Q ^ k)
    (A B : ℤ) {j : ℕ} (hj : j < k) (h1 : (p : ℤ) ^ j ∣ A + B * R)
    (h2 : ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R) :
    multiplicity Q (Ideal.span {(A : 𝓞 F) + (B : 𝓞 F) * t}) = j := by
  have e : (A : 𝓞 F) + (B : 𝓞 F) * t = ((A + B * R : ℤ) : 𝓞 F) + (B : 𝓞 F) * (t - (R : 𝓞 F)) := by
    push_cast; ring
  have ht1 : t - (R : 𝓞 F) ∈ Q ^ (j + 1) := Ideal.pow_le_pow_right (Nat.succ_le_of_lt hj) ht
  have hmem : (A : 𝓞 F) + (B : 𝓞 F) * t ∈ Q ^ j := by
    rw [e]; exact (Q ^ j).add_mem ((intCast_mem_pow_iff hQ hp2 j _).mpr h1)
      ((Q ^ j).mul_mem_left _ (Ideal.pow_le_pow_right (Nat.le_succ j) ht1))
  have hnot : (A : 𝓞 F) + (B : 𝓞 F) * t ∉ Q ^ (j + 1) := by
    intro hm; apply h2; rw [← intCast_mem_pow_iff hQ hp2 (j + 1)]
    have e' : ((A + B * R : ℤ) : 𝓞 F) =
        ((A : 𝓞 F) + (B : 𝓞 F) * t) - (B : 𝓞 F) * (t - (R : 𝓞 F)) := by push_cast; ring
    rw [e']; exact (Q ^ (j + 1)).sub_mem hm ((Q ^ (j + 1)).mul_mem_left _ ht1)
  exact multiplicity_eq_of_dvd_of_not_dvd (Ideal.dvd_span_singleton.mpr hmem)
    (fun h => hnot (Ideal.dvd_span_singleton.mp h))

theorem peel {Q I : Ideal (𝓞 F)} {f : ℕ} (hQ : Q.IsPrime) (hN : Ideal.absNorm Q = p ^ f)
    (hI : I ≠ ⊥) :
    ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ ¬ J ≤ Q ∧ J ∣ I ∧
      Ideal.absNorm I = p ^ (f * multiplicity Q I) * Ideal.absNorm J ∧
      ∀ Q' : Ideal (𝓞 F), Q'.IsPrime → Q' ≠ ⊥ → Q' ≠ Q →
        multiplicity Q' J = multiplicity Q' I := by
  have hQ0 : Q ≠ ⊥ := ne_bot_of_absNorm_eq_pow hN
  have hP : Prime Q := Ideal.prime_of_isPrime hQ0 hQ
  have hI0 : I ≠ 0 := by rwa [Ideal.zero_eq_bot]
  obtain ⟨J, hJ, hJ'⟩ := (FiniteMultiplicity.of_prime_left hP hI0).exists_eq_pow_mul_and_not_dvd
  have hJ0 : J ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hJ; exact hI hJ
  refine ⟨J, hJ0, fun h => hJ' (Ideal.dvd_iff_le.mpr h), ⟨_, hJ.trans (mul_comm _ _)⟩, ?_, ?_⟩
  · conv_lhs => rw [hJ]; rw [map_mul, map_pow, hN, ← pow_mul]
  · intro Q' hQ' hQ'0 hne
    conv_rhs => rw [hJ]
    exact (multiplicity_pow_mul_of_ne hQ' hQ'0 hQ hQ0 hne _ hJ0).symm

theorem absNorm_eq_two {Q1 Q2 : Ideal (𝓞 F)} {f1 f2 : ℕ} (hQ1 : Q1.IsPrime) (hQ2 : Q2.IsPrime)
    (hN1 : Ideal.absNorm Q1 = p ^ f1) (hN2 : Ideal.absNorm Q2 = p ^ f2) (hne : Q1 ≠ Q2)
    (hall : ∀ P : Ideal (𝓞 F), P.IsPrime → (p : 𝓞 F) ∈ P → P = Q1 ∨ P = Q2)
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∃ m : ℕ, ¬ p ∣ m ∧
      Ideal.absNorm I = p ^ (f1 * multiplicity Q1 I + f2 * multiplicity Q2 I) * m := by
  have hb2 : Q2 ≠ ⊥ := ne_bot_of_absNorm_eq_pow hN2
  obtain ⟨J1, hJ1, hJ1Q, _, hn1, hm1⟩ := peel hQ1 hN1 hI
  obtain ⟨J2, _, hJ2Q, hJ2I, hn2, _⟩ := peel hQ2 hN2 hJ1
  refine ⟨Ideal.absNorm J2, fun hdvd => ?_, by rw [hn1, hn2, hm1 Q2 hQ2 hb2 (Ne.symm hne)]; ring⟩
  obtain ⟨P, hP, hle, hpP⟩ := exists_maximal_of_dvd_absNorm hdvd
  rcases hall P hP.isPrime hpP with rfl | rfl
  · exact hJ1Q ((Ideal.dvd_iff_le.mp hJ2I).trans hle)
  · exact hJ2Q hle

theorem absNorm_eq_three {Q1 Q2 Q3 : Ideal (𝓞 F)} {f1 f2 f3 : ℕ} (hQ1 : Q1.IsPrime)
    (hQ2 : Q2.IsPrime) (hQ3 : Q3.IsPrime) (hN1 : Ideal.absNorm Q1 = p ^ f1)
    (hN2 : Ideal.absNorm Q2 = p ^ f2) (hN3 : Ideal.absNorm Q3 = p ^ f3) (h12 : Q1 ≠ Q2)
    (h13 : Q1 ≠ Q3) (h23 : Q2 ≠ Q3)
    (hall : ∀ P : Ideal (𝓞 F), P.IsPrime → (p : 𝓞 F) ∈ P → P = Q1 ∨ P = Q2 ∨ P = Q3)
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∃ m : ℕ, ¬ p ∣ m ∧ Ideal.absNorm I =
      p ^ (f1 * multiplicity Q1 I + f2 * multiplicity Q2 I + f3 * multiplicity Q3 I) * m := by
  have hb2 : Q2 ≠ ⊥ := ne_bot_of_absNorm_eq_pow hN2
  have hb3 : Q3 ≠ ⊥ := ne_bot_of_absNorm_eq_pow hN3
  obtain ⟨J1, hJ1, hJ1Q, _, hn1, hm1⟩ := peel hQ1 hN1 hI
  obtain ⟨J2, hJ2, hJ2Q, hJ2I, hn2, hm2⟩ := peel hQ2 hN2 hJ1
  obtain ⟨J3, _, hJ3Q, hJ3I, hn3, _⟩ := peel hQ3 hN3 hJ2
  refine ⟨Ideal.absNorm J3, fun hdvd => ?_, by
    rw [hn1, hn2, hn3, hm2 Q3 hQ3 hb3 (Ne.symm h23), hm1 Q3 hQ3 hb3 (Ne.symm h13),
      hm1 Q2 hQ2 hb2 (Ne.symm h12)]; ring⟩
  obtain ⟨P, hP, hle, hpP⟩ := exists_maximal_of_dvd_absNorm hdvd
  rcases hall P hP.isPrime hpP with rfl | rfl | rfl
  · exact hJ1Q ((Ideal.dvd_iff_le.mp hJ2I).trans ((Ideal.dvd_iff_le.mp hJ3I).trans hle))
  · exact hJ2Q ((Ideal.dvd_iff_le.mp hJ3I).trans hle)
  · exact hJ3Q hle

structure TwoPrimes (p : ℕ) (Q1 Q2 : Ideal (𝓞 F)) (f1 f2 e1 e2 : ℕ) : Prop where
  prime1 : Q1.IsPrime
  prime2 : Q2.IsPrime
  norm1 : Ideal.absNorm Q1 = p ^ f1
  norm2 : Ideal.absNorm Q2 = p ^ f2
  ne : Q1 ≠ Q2
  span_eq : Ideal.span {(p : 𝓞 F)} = Q1 ^ e1 * Q2 ^ e2

namespace TwoPrimes

variable {Q1 Q2 : Ideal (𝓞 F)} {f1 f2 e1 e2 : ℕ}

theorem ne_bot1 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) : Q1 ≠ ⊥ := ne_bot_of_absNorm_eq_pow h.norm1

theorem ne_bot2 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) : Q2 ≠ ⊥ := ne_bot_of_absNorm_eq_pow h.norm2

omit hp in
theorem natCast_mem1 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) : (p : 𝓞 F) ∈ Q1 :=
  natCast_mem_of_absNorm_eq_pow h.prime1 h.norm1

omit hp in
theorem natCast_mem2 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) : (p : 𝓞 F) ∈ Q2 :=
  natCast_mem_of_absNorm_eq_pow h.prime2 h.norm2

theorem eq_of_mem (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) {P : Ideal (𝓞 F)} (hP : P.IsPrime)
    (hpP : (p : 𝓞 F) ∈ P) : P = Q1 ∨ P = Q2 := by
  have hle : Q1 ^ e1 * Q2 ^ e2 ≤ P := by
    rw [← h.span_eq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpP)
  rcases hP.mul_le.mp hle with h' | h'
  · exact Or.inl (eq_of_isPrime_of_le h.prime1 h.ne_bot1 hP (le_of_pow_le hP h'))
  · exact Or.inr (eq_of_isPrime_of_le h.prime2 h.ne_bot2 hP (le_of_pow_le hP h'))

theorem sum (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) {x : 𝓞 F} {n : ℕ}
    (h1 : (p : ℤ) ^ n ∣ Algebra.norm ℤ x) (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ Algebra.norm ℤ x) :
    f1 * multiplicity Q1 (Ideal.span {x}) + f2 * multiplicity Q2 (Ideal.span {x}) = n := by
  have hx : x ≠ 0 := by rintro rfl; exact h2 (by rw [Algebra.norm_zero]; exact dvd_zero _)
  obtain ⟨m, hm, hI⟩ := absNorm_eq_two h.prime1 h.prime2 h.norm1 h.norm2 h.ne
    (fun P hP hpP => h.eq_of_mem hP hpP) (span_singleton_ne_bot hx)
  rw [Ideal.absNorm_span_singleton] at hI
  exact le_antisymm (exp_le_of_natAbs hI h2) (le_exp_of_natAbs hI hm h1)

theorem localClass_eq (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    localClass p I = idealClass Q1 ^ multiplicity Q1 I * idealClass Q2 ^ multiplicity Q2 I := by
  classical
  have ht : ∀ P ∈ normalizedFactors I, (p : 𝓞 F) ∈ P → P ∈ ({Q1, Q2} : Finset (Ideal (𝓞 F))) := by
    intro P hP hpP
    rcases h.eq_of_mem (Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)) hpP with rfl | rfl <;> simp
  have ht' : ∀ P ∈ ({Q1, Q2} : Finset (Ideal (𝓞 F))), (p : 𝓞 F) ∈ P := by
    intro P hP; rw [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact h.natCast_mem1
    · exact h.natCast_mem2
  rw [localClass_eq_prod_pow_count I {Q1, Q2} ht ht', Finset.prod_pair h.ne,
    count_normalizedFactors_eq_multiplicity h.prime1 h.ne_bot1 hI,
    count_normalizedFactors_eq_multiplicity h.prime2 h.ne_bot2 hI]

end TwoPrimes

structure ThreePrimes (p : ℕ) (Q1 Q2 Q3 : Ideal (𝓞 F)) : Prop where
  norm1 : Ideal.absNorm Q1 = p
  norm2 : Ideal.absNorm Q2 = p
  norm3 : Ideal.absNorm Q3 = p
  ne12 : Q1 ≠ Q2
  ne13 : Q1 ≠ Q3
  ne23 : Q2 ≠ Q3
  span_eq : Ideal.span {(p : 𝓞 F)} = Q1 * Q2 * Q3

namespace ThreePrimes

variable {Q1 Q2 Q3 : Ideal (𝓞 F)}

omit hp in
theorem rot (h : ThreePrimes p Q1 Q2 Q3) : ThreePrimes p Q2 Q3 Q1 :=
  ⟨h.norm2, h.norm3, h.norm1, h.ne23, h.ne12.symm, h.ne13.symm,
    by rw [h.span_eq, mul_assoc, mul_comm Q1 (Q2 * Q3)]⟩

omit hp in
theorem swap23 (h : ThreePrimes p Q1 Q2 Q3) : ThreePrimes p Q1 Q3 Q2 :=
  ⟨h.norm1, h.norm3, h.norm2, h.ne13, h.ne12, h.ne23.symm,
    by rw [h.span_eq, mul_assoc, mul_comm Q2 Q3, ← mul_assoc]⟩

omit hp in
theorem swap12 (h : ThreePrimes p Q1 Q2 Q3) : ThreePrimes p Q2 Q1 Q3 :=
  ⟨h.norm2, h.norm1, h.norm3, h.ne12.symm, h.ne23, h.ne13,
    by rw [h.span_eq, mul_comm Q1 Q2]⟩

theorem prime1 (h : ThreePrimes p Q1 Q2 Q3) : Q1.IsPrime := isPrime_of_absNorm h.norm1
theorem prime2 (h : ThreePrimes p Q1 Q2 Q3) : Q2.IsPrime := isPrime_of_absNorm h.norm2
theorem prime3 (h : ThreePrimes p Q1 Q2 Q3) : Q3.IsPrime := isPrime_of_absNorm h.norm3
theorem ne_bot1 (h : ThreePrimes p Q1 Q2 Q3) : Q1 ≠ ⊥ := ne_bot_of_absNorm h.norm1
theorem ne_bot2 (h : ThreePrimes p Q1 Q2 Q3) : Q2 ≠ ⊥ := ne_bot_of_absNorm h.norm2
theorem ne_bot3 (h : ThreePrimes p Q1 Q2 Q3) : Q3 ≠ ⊥ := ne_bot_of_absNorm h.norm3

theorem eq_of_mem (h : ThreePrimes p Q1 Q2 Q3) {P : Ideal (𝓞 F)} (hP : P.IsPrime)
    (hpP : (p : 𝓞 F) ∈ P) : P = Q1 ∨ P = Q2 ∨ P = Q3 := by
  have hle : Q1 * Q2 * Q3 ≤ P := by
    rw [← h.span_eq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpP)
  rcases hP.mul_le.mp hle with h' | h'
  · rcases hP.mul_le.mp h' with h'' | h''
    · exact Or.inl (eq_of_isPrime_of_le h.prime1 h.ne_bot1 hP h'')
    · exact Or.inr (Or.inl (eq_of_isPrime_of_le h.prime2 h.ne_bot2 hP h''))
  · exact Or.inr (Or.inr (eq_of_isPrime_of_le h.prime3 h.ne_bot3 hP h'))

theorem multiplicity_p1 (h : ThreePrimes p Q1 Q2 Q3) :
    multiplicity Q1 (Ideal.span {(p : 𝓞 F)}) = 1 := by
  refine multiplicity_span_natCast (J := Q2 * Q3) h.prime1 h.ne_bot1
    (by rw [h.span_eq, pow_one, mul_assoc]) (fun hle => ?_)
  rcases h.prime1.mul_le.mp hle with h' | h'
  · exact h.ne12 (eq_of_isPrime_of_le h.prime2 h.ne_bot2 h.prime1 h')
  · exact h.ne13 (eq_of_isPrime_of_le h.prime3 h.ne_bot3 h.prime1 h')

theorem natCast_notMem_sq1 (h : ThreePrimes p Q1 Q2 Q3) : (p : 𝓞 F) ∉ Q1 ^ 2 := by
  intro hmem
  have h1 := h.multiplicity_p1
  have hP : Prime Q1 := Ideal.prime_of_isPrime h.ne_bot1 h.prime1
  have hsp : Ideal.span {(p : 𝓞 F)} ≠ 0 := by
    rw [Ideal.zero_eq_bot]; exact span_singleton_ne_bot (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hle : 2 ≤ multiplicity Q1 (Ideal.span {(p : 𝓞 F)}) :=
    (FiniteMultiplicity.of_prime_left hP hsp).le_multiplicity_of_pow_dvd
      (Ideal.dvd_span_singleton.mpr hmem)
  omega

theorem sum (h : ThreePrimes p Q1 Q2 Q3) {x : 𝓞 F} {n : ℕ}
    (h1 : (p : ℤ) ^ n ∣ Algebra.norm ℤ x) (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ Algebra.norm ℤ x) :
    multiplicity Q1 (Ideal.span {x}) + multiplicity Q2 (Ideal.span {x}) +
      multiplicity Q3 (Ideal.span {x}) = n := by
  have hx : x ≠ 0 := by rintro rfl; exact h2 (by rw [Algebra.norm_zero]; exact dvd_zero _)
  obtain ⟨m, hm, hI⟩ := absNorm_eq_three (f1 := 1) (f2 := 1) (f3 := 1) h.prime1 h.prime2 h.prime3
    (by rw [h.norm1, pow_one]) (by rw [h.norm2, pow_one]) (by rw [h.norm3, pow_one])
    h.ne12 h.ne13 h.ne23 (fun P hP hpP => h.eq_of_mem hP hpP) (span_singleton_ne_bot hx)
  rw [Ideal.absNorm_span_singleton] at hI
  have ha := exp_le_of_natAbs hI h2
  have hb := le_exp_of_natAbs hI hm h1
  omega

theorem mem_pow1 (h : ThreePrimes p Q1 Q2 Q3) {x : 𝓞 F} (hx : x ≠ 0) {n c2 c3 k : ℕ}
    (hn : (p : ℤ) ^ n ∣ Algebra.norm ℤ x) (h2 : x ∉ Q2 ^ (c2 + 1)) (h3 : x ∉ Q3 ^ (c3 + 1))
    (hk : k + c2 + c3 ≤ n) : x ∈ Q1 ^ k := by
  obtain ⟨m, hm, hI⟩ := absNorm_eq_three (f1 := 1) (f2 := 1) (f3 := 1) h.prime1 h.prime2 h.prime3
    (by rw [h.norm1, pow_one]) (by rw [h.norm2, pow_one]) (by rw [h.norm3, pow_one])
    h.ne12 h.ne13 h.ne23 (fun P hP hpP => h.eq_of_mem hP hpP) (span_singleton_ne_bot hx)
  rw [Ideal.absNorm_span_singleton] at hI
  have hle := le_exp_of_natAbs hI hm hn
  have hm2 : multiplicity Q2 (Ideal.span {x}) ≤ c2 := by
    by_contra hlt; rw [not_le] at hlt
    exact h2 (Ideal.dvd_span_singleton.mp (pow_dvd_of_le_multiplicity (Nat.succ_le_of_lt hlt)))
  have hm3 : multiplicity Q3 (Ideal.span {x}) ≤ c3 := by
    by_contra hlt; rw [not_le] at hlt
    exact h3 (Ideal.dvd_span_singleton.mp (pow_dvd_of_le_multiplicity (Nat.succ_le_of_lt hlt)))
  exact Ideal.dvd_span_singleton.mp (pow_dvd_of_le_multiplicity (by omega : k ≤ _))

theorem localClass_eq (h : ThreePrimes p Q1 Q2 Q3) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    localClass p I = idealClass Q1 ^ multiplicity Q1 I *
      (idealClass Q2 ^ multiplicity Q2 I * idealClass Q3 ^ multiplicity Q3 I) := by
  classical
  have ht : ∀ P ∈ normalizedFactors I, (p : 𝓞 F) ∈ P →
      P ∈ ({Q1, Q2, Q3} : Finset (Ideal (𝓞 F))) := by
    intro P hP hpP
    rcases h.eq_of_mem (Ideal.isPrime_of_prime (prime_of_normalized_factor P hP)) hpP with rfl | rfl | rfl <;> simp
  have ht' : ∀ P ∈ ({Q1, Q2, Q3} : Finset (Ideal (𝓞 F))), (p : 𝓞 F) ∈ P := by
    intro P hP; rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact natCast_mem_of_absNorm h.norm1
    · exact natCast_mem_of_absNorm h.norm2
    · exact natCast_mem_of_absNorm h.norm3
  have hnot : Q1 ∉ ({Q2, Q3} : Finset (Ideal (𝓞 F))) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h1 | h1)
    · exact h.ne12 h1
    · exact h.ne13 h1
  rw [localClass_eq_prod_pow_count I {Q1, Q2, Q3} ht ht', Finset.prod_insert hnot,
    Finset.prod_pair h.ne23,
    count_normalizedFactors_eq_multiplicity h.prime1 h.ne_bot1 hI,
    count_normalizedFactors_eq_multiplicity h.prime2 h.ne_bot2 hI,
    count_normalizedFactors_eq_multiplicity h.prime3 h.ne_bot3 hI]

end ThreePrimes

end Prime

end Generic

noncomputable section Basic

def ω₃' : 𝓞 K := ⟨ω₃, isIntegral_ω₃⟩

@[simp] theorem algebraMap_ω₃' : algebraMap (𝓞 K) K ω₃' = ω₃ := rfl

def el (a b c : ℤ) : 𝓞 K := (a : 𝓞 K) + (b : 𝓞 K) * θ' + (c : 𝓞 K) * ω₃'

@[simp] theorem coe_el (a b c : ℤ) :
    algebraMap (𝓞 K) K (el a b c) = (a : K) + (b : K) * θ + (c : K) * ω₃ := by
  simp only [el, map_add, map_mul, map_intCast, algebraMap_θ', algebraMap_ω₃']

private def cA4 : ℤ := 432098931866094755494954434324759260556288873949381727275798160

private def cA6 : ℤ := 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808

def gI (R : ℤ) : ℤ := R ^ 3 + R ^ 2 - cA4 * R + cA6

def gI' (R : ℤ) : ℤ := 3 * R ^ 2 + 2 * R - cA4

def Nlin (A B : ℤ) : ℤ := A ^ 3 - A ^ 2 * B - cA4 * A * B ^ 2 - cA6 * B ^ 3

def hθ (R : ℤ) : 𝓞 K :=
  θ' ^ 2 + ((R : 𝓞 K) + 1) * θ' + ((R : 𝓞 K) ^ 2 + (R : 𝓞 K) - (cA4 : 𝓞 K))

theorem θ'_rel : θ' ^ 3 + θ' ^ 2 - (cA4 : 𝓞 K) * θ' + (cA6 : 𝓞 K) = 0 := by
  apply RingOfIntegers.coe_injective
  simp only [cA4, cA6, map_sub, map_add, map_mul, map_pow, map_intCast, map_zero, algebraMap_θ']
  exact θ_rel

theorem sub_mul_hθ (R : ℤ) : (θ' - (R : 𝓞 K)) * hθ R = -((gI R : ℤ) : 𝓞 K) := by
  rw [hθ, gI]; push_cast; linear_combination θ'_rel

theorem hθ_eq (R : ℤ) :
    hθ R = ((gI' R : ℤ) : 𝓞 K) + (θ' - (R : 𝓞 K)) * (θ' + 2 * (R : 𝓞 K) + 1) := by
  rw [hθ, gI']; push_cast; ring

theorem norm_sub (R : ℤ) : Algebra.norm ℤ (θ' - (R : 𝓞 K)) = -gI R := by
  have h := norm_θ' (-R) 1
  have e : ((-R : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ' = θ' - (R : 𝓞 K) := by push_cast; ring
  rw [e] at h; rw [h, gI, cA4, cA6]; ring

theorem norm_linear (A B : ℤ) : Algebra.norm ℤ ((A : 𝓞 K) + (B : 𝓞 K) * θ') = Nlin A B := by
  rw [norm_θ', Nlin, cA4, cA6]

theorem norm_intCast (d : ℤ) : Algebra.norm ℤ ((d : ℤ) : 𝓞 K) = d ^ 3 := by
  rw [← eq_intCast (algebraMap ℤ (𝓞 K)) d, Algebra.norm_algebraMap, RingOfIntegers.rank, finrank_K]

theorem not_sq_dvd_norm_of_mul {p : ℕ} {d a b : ℤ} {π : 𝓞 K} (m : ℕ)
    (h : (d : 𝓞 K) * π = (θ' - (a : 𝓞 K)) * (θ' - (b : 𝓞 K))) (hd : (p : ℤ) ^ m ∣ d ^ 3)
    (hM : ¬ (p : ℤ) ^ (m + 2) ∣ gI a * gI b) : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π := by
  have h' : d ^ 3 * Algebra.norm ℤ π = gI a * gI b := by
    rw [← norm_intCast d, ← map_mul, h, map_mul, norm_sub, norm_sub, neg_mul_neg]
  exact not_dvd_of_mul_eq h' hd hM

theorem norm_hθ {R : ℤ} (hR : gI R ≠ 0) : Algebra.norm ℤ (hθ R) = gI R ^ 2 := by
  have h := congrArg (Algebra.norm ℤ) (sub_mul_hθ R)
  rw [map_mul, norm_sub, ← Int.cast_neg, norm_intCast] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr hR) (by rw [h]; ring)

def P1 (p : ℕ) (R : ℤ) : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), θ' - (R : 𝓞 K)}

def P2A (p : ℕ) (R : ℤ) : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), hθ R}

theorem sub_mem_P1 {p : ℕ} {R0 R : ℤ} (hR : (p : ℤ) ∣ R - R0) : θ' - (R : 𝓞 K) ∈ P1 p R0 := by
  obtain ⟨c, hc⟩ := hR
  have h2 : R = R0 + p * c := by linarith
  have e : θ' - (R : 𝓞 K) = (θ' - (R0 : 𝓞 K)) - (p : 𝓞 K) * (c : 𝓞 K) := by rw [h2]; push_cast; ring
  rw [e]; exact (P1 p R0).sub_mem (right_mem_span_pair _ _)
    ((P1 p R0).mul_mem_right _ (left_mem_span_pair _ _))

theorem P1_le_of_mem {p : ℕ} {R0 a0 : ℤ} {Q : Ideal (𝓞 K)} (hpQ : (p : 𝓞 K) ∈ Q)
    (ha : θ' - (a0 : 𝓞 K) ∈ Q) (hd : (p : ℤ) ∣ a0 - R0) : P1 p R0 ≤ Q := by
  obtain ⟨c, hc⟩ := hd
  have h2 : a0 = R0 + p * c := by linarith
  have e : θ' - (R0 : 𝓞 K) = (θ' - (a0 : 𝓞 K)) + (p : 𝓞 K) * (c : 𝓞 K) := by rw [h2]; push_cast; ring
  exact span_pair_le hpQ (by rw [e]; exact Q.add_mem ha (Q.mul_mem_right _ hpQ))

section SimpleRoot

variable {p : ℕ} [hp : Fact p.Prime] {R0 : ℤ}

theorem hθ_notMem_P1 (hQ : Ideal.absNorm (P1 p R0) = p) (hd : ¬ (p : ℤ) ∣ gI' R0) {R : ℤ}
    (hR : (p : ℤ) ∣ R - R0) : hθ R ∉ P1 p R0 := by
  intro hmem
  have h1 : ((gI' R : ℤ) : 𝓞 K) ∈ P1 p R0 := by
    have e : ((gI' R : ℤ) : 𝓞 K) = hθ R - (θ' - (R : 𝓞 K)) * (θ' + 2 * (R : 𝓞 K) + 1) := by
      rw [hθ_eq R]; ring
    rw [e]; exact (P1 p R0).sub_mem hmem ((P1 p R0).mul_mem_right _ (sub_mem_P1 hR))
  have h2 := (intCast_mem_iff_of_natCast_mem (ne_top_of_absNorm hQ) (left_mem_span_pair _ _) _).mp h1
  apply hd
  obtain ⟨c, hc⟩ := hR
  have e : gI' R0 = gI' R - (p : ℤ) * (c * (3 * (R + R0) + 2)) := by
    simp only [gI']; linear_combination (-(3 * (R + R0) + 2)) * hc
  rw [e]; exact dvd_sub h2 (Dvd.intro _ rfl)

theorem sub_mem_P1_pow (hQ : Ideal.absNorm (P1 p R0) = p) (hd : ¬ (p : ℤ) ∣ gI' R0) {R : ℤ}
    (hR : (p : ℤ) ∣ R - R0) {k : ℕ} (hk : (p : ℤ) ^ k ∣ gI R) :
    θ' - (R : 𝓞 K) ∈ P1 p R0 ^ k := by
  have hP : Prime (P1 p R0) :=
    Ideal.prime_of_isPrime (ne_bot_of_absNorm hQ) (isPrime_of_absNorm hQ)
  refine mem_pow_of_mul_mem hP (b := hθ R) ?_ (hθ_notMem_P1 hQ hd hR)
  rw [sub_mul_hθ]; obtain ⟨c, hc⟩ := hk; rw [hc, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  exact neg_mem ((P1 p R0 ^ k).mul_mem_right _ (Ideal.pow_mem_pow (left_mem_span_pair _ _) k))

theorem natCast_notMem_P1_sq (hQ : Ideal.absNorm (P1 p R0) = p) (hd : ¬ (p : ℤ) ∣ gI' R0)
    (h2 : ¬ (p : ℤ) ^ 2 ∣ gI R0) : (p : 𝓞 K) ∉ P1 p R0 ^ 2 := by
  intro hmem
  have hP : Prime (P1 p R0) :=
    Ideal.prime_of_isPrime (ne_bot_of_absNorm hQ) (isPrime_of_absNorm hQ)
  have h1 : (p : ℤ) ∣ gI R0 := by
    have h := Ideal.absNorm_dvd_norm_of_mem (right_mem_span_pair (p : 𝓞 K) (θ' - (R0 : 𝓞 K)))
    change (Ideal.absNorm (P1 p R0) : ℤ) ∣ _ at h
    rw [hQ, norm_sub, dvd_neg] at h; exact h
  obtain ⟨c, hc⟩ := h1
  have hmem2 : θ' - (R0 : 𝓞 K) ∈ P1 p R0 ^ 2 := by
    refine mem_pow_of_mul_mem hP (b := hθ R0) ?_
      (hθ_notMem_P1 hQ hd (by rw [sub_self]; exact dvd_zero _))
    rw [sub_mul_hθ, hc, Int.cast_mul, Int.cast_natCast]
    exact neg_mem ((P1 p R0 ^ 2).mul_mem_right _ hmem)
  have h := Ideal.absNorm_dvd_norm_of_mem hmem2
  rw [map_pow, hQ, norm_sub, dvd_neg] at h
  exact h2 (by exact_mod_cast h)

theorem multiplicity_P1 (hQ : Ideal.absNorm (P1 p R0) = p) (hd : ¬ (p : ℤ) ∣ gI' R0)
    (h2 : ¬ (p : ℤ) ^ 2 ∣ gI R0) {R : ℤ} {k : ℕ} (hR : (p : ℤ) ∣ R - R0)
    (hk : (p : ℤ) ^ k ∣ gI R) (A B : ℤ) {j : ℕ} (hj : j < k) (h1 : (p : ℤ) ^ j ∣ A + B * R)
    (h2' : ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R) :
    multiplicity (P1 p R0) (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear hQ (natCast_notMem_P1_sq hQ hd h2) (sub_mem_P1_pow hQ hd hR hk) A B hj h1 h2'

theorem twoPrimes_A (h1 : (p : ℤ) ∣ gI R0) (h2 : ¬ (p : ℤ) ^ 2 ∣ gI R0) {x u v : 𝓞 K} {s t : ℤ}
    (hx : x ^ 2 + (s : 𝓞 K) * x + (t : 𝓞 K) = (p : 𝓞 K) * u + hθ R0 * v)
    (hirr : ∀ n : ZMod p, n ^ 2 + (s : ZMod p) * n + (t : ZMod p) ≠ 0) :
    TwoPrimes p (P1 p R0) (P2A p R0) 1 2 1 1 := by
  have hg0 : gI R0 ≠ 0 := fun h0 => h2 (by rw [h0]; exact dvd_zero _)
  obtain ⟨c, hc⟩ := h1
  have hpc : ¬ (p : ℤ) ∣ c := fun ⟨e, he⟩ => h2 ⟨e, by rw [hc, he]; ring⟩
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hN2 : ¬ (p : ℤ) ^ 3 ∣ Algebra.norm ℤ (hθ R0) := by
    rw [norm_hθ hg0, hc]; intro h
    have h' : (p : ℤ) ^ 2 * (p : ℤ) ∣ (p : ℤ) ^ 2 * c ^ 2 := by
      have e : ((p : ℤ) * c) ^ 2 = (p : ℤ) ^ 2 * c ^ 2 := by ring
      rw [← e, ← pow_succ]; exact h
    exact hpc (hpi.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero 2 hpi.ne_zero)).mp h'))
  have hN1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - (R0 : 𝓞 K)) := by rw [norm_sub, dvd_neg]; exact h2
  have hid : (θ' - (R0 : 𝓞 K)) * hθ R0 = (p : 𝓞 K) * (-(c : 𝓞 K)) := by
    rw [sub_mul_hθ, hc, Int.cast_mul, Int.cast_natCast]; ring
  obtain ⟨e1, e2, hs⟩ := shapeA finrank_K hN1 hN2 hid
  have hmem : x ^ 2 + (s : 𝓞 K) * x + (t : 𝓞 K) ∈ P2A p R0 := by
    rw [hx]; exact (P2A p R0).add_mem ((P2A p R0).mul_mem_right _ (left_mem_span_pair _ _))
      ((P2A p R0).mul_mem_right _ (right_mem_span_pair _ _))
  refine ⟨isPrime_of_absNorm e1, isPrime_of_absNorm_sq e2 x s t hmem hirr,
    by rw [pow_one]; exact e1, e2, ?_, by rw [pow_one, pow_one]; exact hs⟩
  intro heq; have h := congrArg Ideal.absNorm heq; rw [P1, P2A, e1, e2] at h
  have := hp.out.two_le; nlinarith

theorem twoPrimes_R {π w : 𝓞 K} (h2 : ¬ (p : ℤ) ^ 2 ∣ gI R0) (hd : ¬ (p : ℤ) ∣ gI' R0)
    (hπ : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π)
    (hid : (θ' - (R0 : 𝓞 K)) * π ^ 2 = (p : 𝓞 K) * w) :
    TwoPrimes p (P1 p R0) (Ideal.span {(p : 𝓞 K), π}) 1 1 1 2 := by
  have hN1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - (R0 : 𝓞 K)) := by rw [norm_sub, dvd_neg]; exact h2
  obtain ⟨e1, e2, hs⟩ := shapeR finrank_K hN1 hπ hid
  have hsq := natCast_notMem_P1_sq e1 hd h2
  refine ⟨isPrime_of_absNorm e1, isPrime_of_absNorm e2, by rw [pow_one]; exact e1,
    by rw [pow_one]; exact e2, ?_, by rw [pow_one]; exact hs⟩
  intro heq; apply hsq
  have hle : Ideal.span {(p : 𝓞 K)} ≤ P1 p R0 ^ 2 := by rw [hs, ← P1, ← heq]; exact Ideal.mul_le_right
  exact hle (Ideal.mem_span_singleton_self _)

theorem threePrimes_of_double {a0 c : ℤ} {πa πb w : 𝓞 K}
    (h2 : ¬ (p : ℤ) ^ 2 ∣ gI R0) (hd : ¬ (p : ℤ) ∣ gI' R0) (ha0 : (p : ℤ) ∣ a0 - R0)
    (hπa : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ πa) (hπb : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ πb)
    (hsub : πa - πb = (c : 𝓞 K) * (θ' - (a0 : 𝓞 K))) (hc : ¬ (p : ℤ) ∣ c)
    (hid : (θ' - (R0 : 𝓞 K)) * πa * πb = (p : 𝓞 K) * w) :
    ThreePrimes p (P1 p R0) (Ideal.span {(p : 𝓞 K), πa}) (Ideal.span {(p : 𝓞 K), πb}) := by
  have hN1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - (R0 : 𝓞 K)) := by rw [norm_sub, dvd_neg]; exact h2
  obtain ⟨e1, e2, e3, hs⟩ := shapeT finrank_K hN1 hπa hπb hid
  have hsq := natCast_notMem_P1_sq e1 hd h2
  have h12 : P1 p R0 ≠ Ideal.span {(p : 𝓞 K), πa} := fun heq => hsq <|
    (show Ideal.span {(p : 𝓞 K)} ≤ P1 p R0 ^ 2 by rw [hs, ← P1, ← heq, sq]; exact Ideal.mul_le_left)
      (Ideal.mem_span_singleton_self _)
  have h13 : P1 p R0 ≠ Ideal.span {(p : 𝓞 K), πb} := fun heq => hsq <|
    (show Ideal.span {(p : 𝓞 K)} ≤ P1 p R0 ^ 2 by
      rw [hs, ← P1, ← heq, mul_right_comm (P1 p R0) _ (P1 p R0), sq]; exact Ideal.mul_le_left)
      (Ideal.mem_span_singleton_self _)
  have h23 : Ideal.span {(p : 𝓞 K), πa} ≠ Ideal.span {(p : 𝓞 K), πb} := by
    intro heq
    have hQ2 : (Ideal.span {(p : 𝓞 K), πa}).IsPrime := isPrime_of_absNorm e2
    have hpQ2 : (p : 𝓞 K) ∈ Ideal.span {(p : 𝓞 K), πa} := left_mem_span_pair _ _
    have hdiff : πa - πb ∈ Ideal.span {(p : 𝓞 K), πa} :=
      (Ideal.span {(p : 𝓞 K), πa}).sub_mem (right_mem_span_pair _ _)
        (by rw [heq]; exact right_mem_span_pair _ _)
    rw [hsub] at hdiff
    rcases hQ2.mem_or_mem hdiff with hcM | haM
    · exact hc ((intCast_mem_iff_of_natCast_mem hQ2.ne_top hpQ2 _).mp hcM)
    · exact h12 (eq_of_le_of_absNorm_dvd (ne_bot_of_absNorm e2) (P1_le_of_mem hpQ2 haM ha0)
        (by change Ideal.absNorm (Ideal.span _) ∣ _; simp only [e1, e2, dvd_refl]))
  exact ⟨e1, e2, e3, h12, h13, h23, hs⟩

theorem sub_mem_pow_of_double {m : ℕ} {a0 Rb R : ℤ} {Qa Qb : Ideal (𝓞 K)} {πb : 𝓞 K}
    (h : ThreePrimes p Qa Qb (P1 p R0)) (hπb : πb ∈ Qb) (ha0 : (p : ℤ) ∣ a0 - R0)
    (eb : (((p : ℤ) ^ m : ℤ) : 𝓞 K) * πb = (θ' - (a0 : 𝓞 K)) * (θ' - (Rb : 𝓞 K)))
    {k : ℕ} (hR1 : ¬ (p : ℤ) ∣ R - R0) (hRb : ¬ (p : ℤ) ^ (m + 1) ∣ Rb - R)
    (hk : (p : ℤ) ^ (k + m) ∣ gI R) : θ' - (R : 𝓞 K) ∈ Qa ^ k := by
  have hpb : (p : 𝓞 K) ∈ Qb := natCast_mem_of_absNorm h.norm2
  have hPb : Prime Qb := Ideal.prime_of_isPrime h.ne_bot2 h.prime2
  have ha_not : θ' - (a0 : 𝓞 K) ∉ Qb := fun hm =>
    h.ne23 (eq_of_le_of_absNorm_dvd h.ne_bot2 (P1_le_of_mem hpb hm ha0)
      (by simp only [h.norm3, h.norm2, dvd_refl])).symm
  have hRbm : θ' - (Rb : 𝓞 K) ∈ Qb ^ (m + 1) := by
    refine mem_pow_of_mul_mem hPb (b := θ' - (a0 : 𝓞 K)) ?_ ha_not
    rw [mul_comm (θ' - (Rb : 𝓞 K)), ← eb, pow_succ]
    exact Ideal.mul_mem_mul (by rw [show (((p : ℤ) ^ m : ℤ) : 𝓞 K) = (p : 𝓞 K) ^ m by push_cast; rfl]; exact Ideal.pow_mem_pow hpb m) hπb
  have hbm : θ' - (R : 𝓞 K) ∉ Qb ^ (m + 1) := by
    intro hm
    have hm' : ((Rb - R : ℤ) : 𝓞 K) ∈ Qb ^ (m + 1) := by
      have e : ((Rb - R : ℤ) : 𝓞 K) = (θ' - (R : 𝓞 K)) - (θ' - (Rb : 𝓞 K)) := by push_cast; ring
      rw [e]; exact (Qb ^ (m + 1)).sub_mem hm hRbm
    exact hRb ((intCast_mem_pow_iff h.norm2 h.rot.natCast_notMem_sq1 (m + 1) _).mp hm')
  have h1 : θ' - (R : 𝓞 K) ∉ P1 p R0 ^ (0 + 1) := by
    rw [zero_add, pow_one]; intro hm
    have hm' : ((R - R0 : ℤ) : 𝓞 K) ∈ P1 p R0 := by
      have e : ((R - R0 : ℤ) : 𝓞 K) = (θ' - (R0 : 𝓞 K)) - (θ' - (R : 𝓞 K)) := by push_cast; ring
      rw [e]; exact (P1 p R0).sub_mem (right_mem_span_pair _ _) hm
    exact hR1 ((intCast_mem_iff_of_natCast_mem h.prime3.ne_top (natCast_mem_of_absNorm h.norm3) _).mp hm')
  have hx0 : θ' - (R : 𝓞 K) ≠ 0 := fun h0 => h1 (by rw [h0]; exact zero_mem _)
  exact h.mem_pow1 (n := k + m) (c2 := m) (c3 := 0) hx0
    (by rw [norm_sub, dvd_neg]; exact hk) hbm h1 (by omega)

end SimpleRoot

theorem TwoPrimes.sum_linear {p : ℕ} [Fact p.Prime] {Q1 Q2 : Ideal (𝓞 K)} {f1 f2 e1 e2 : ℕ}
    (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) (A B : ℤ) {n : ℕ} (h1 : (p : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ Nlin A B) :
    f1 * multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      f2 * multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n :=
  h.sum (by rw [norm_linear]; exact h1) (by rw [norm_linear]; exact h2)

theorem ThreePrimes.sum_linear {p : ℕ} [Fact p.Prime] {Q1 Q2 Q3 : Ideal (𝓞 K)}
    (h : ThreePrimes p Q1 Q2 Q3) (A B : ℤ) {n : ℕ} (h1 : (p : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n :=
  h.sum (by rw [norm_linear]; exact h1) (by rw [norm_linear]; exact h2)

end Basic

namespace P2
noncomputable section

theorem fact : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 2) := fact

def Rk : ℤ := 2971358843471193995311
private def π : 𝓞 K := el 70328602191747193277173573295044483272664062054219777169918 (-2907875508240570437215013167) 60402832723826467875
def Q1 : Ideal (𝓞 K) := P1 2 1
def Q2 : Ideal (𝓞 K) := Ideal.span {((2 : ℕ) : 𝓞 K), π}

theorem pi_mul : ((4096 : ℤ) : 𝓞 K) * π = (θ' - ((2095 : ℤ) : 𝓞 K)) * (θ' - ((1000 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((1 : ℤ) : 𝓞 K)) * π ^ 2 = ((2 : ℕ) : 𝓞 K) * (el (-75902773784094378790270890951322023478843352307110717036284056058435777473857298087158012768397216459831306877905366371831211568171496599756405021103) 6819716596200437198211258794939362560383857552274104497812134438632019129470980819256354323975192327943769634490242378 (-26076119275938611590568497253151167973165426482298962349324299595390157771710374373068639330483753307167872500)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_pow, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((432098931866094755494954434324759260556288873949381727289579567/16777216 : K) + (-387/1048576 : K) * θ + (1/16777216 : K) * θ ^ 2) * θ_rel

theorem dec : TwoPrimes 2 Q1 Q2 1 1 1 2 :=
  twoPrimes_R (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4])
    (not_sq_dvd_norm_of_mul 36 pi_mul (by norm_num) (by norm_num [gI, cA4, cA6])) ident

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 73) (h1 : (2 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (2 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 2) (R0 := 1) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P2

namespace P3
noncomputable section

theorem fact : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 3) := fact

def Rk : ℤ := 10438283339774421328743
private def π : 𝓞 K := el 10669109428792463098640850230240822351290074006447563232810822 (-441135484509384315216025701076) 9163333438399748608000
def Q1 : Ideal (𝓞 K) := P1 3 0
def Q2 : Ideal (𝓞 K) := Ideal.span {((3 : ℕ) : 𝓞 K), π}

theorem pi_mul : ((27 : ℤ) : 𝓞 K) * π = (θ' - ((42 : ℤ) : 𝓞 K)) * (θ' - ((73 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((0 : ℤ) : 𝓞 K)) * π ^ 2 = ((3 : ℕ) : 𝓞 K) * (el (-1164551651371640381664557325680643185141238240799768979650071521538856803399448450846404594740767590471393993422031599848553871339273715904110226877485056) 104632700862587575828829540382914876862940223955531392868273916447552236072369977009647074069337403089861148023072556978828 (-400077444475707077636096242243156553289416585207052189968051453654542722380874962260348953652843217479350140928000)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_pow, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((1778184904798743849773475038373494899408596189092105873563036/3 : K) + (-77/243 : K) * θ + (1/729 : K) * θ ^ 2) * θ_rel

theorem dec : TwoPrimes 3 Q1 Q2 1 1 1 2 :=
  twoPrimes_R (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4])
    (not_sq_dvd_norm_of_mul 9 pi_mul (by norm_num) (by norm_num [gI, cA4, cA6])) ident

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 47) (h1 : (3 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (3 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 3) (R0 := 0) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P3

namespace P5
noncomputable section

theorem fact : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 5) := fact

def Rk : ℤ := 43330931218612790827377
private def π : 𝓞 K := el 2304527636619172029306423649732017627878655985392673658287114 (-95285264654027012086661551432) 1979280022694345699328
def Q1 : Ideal (𝓞 K) := P1 5 7
def Q2 : Ideal (𝓞 K) := Ideal.span {((5 : ℕ) : 𝓞 K), π}

theorem pi_mul : ((125 : ℤ) : 𝓞 K) * π = (θ' - ((2 : ℤ) : 𝓞 K)) * (θ' - ((61 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((7 : ℤ) : 𝓞 K)) * π ^ 2 = ((5 : ℕ) : 𝓞 K) * (el (-32599993107837152188164951952019107401596667811524520151872766306057575547601069614504102618877261870409939533801192912368045098826128086610846193952140) 2929045974866931562721922621652384961999021948382257231919421369448424760352862968027442558323181128754538317983377873940 (-11199607949675153648513823766725293299737008476960373638194558542511868505692791677156355034375998751379323502592)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_pow, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((432098931866094755494954434324759260556288873949381727275803389/15625 : K) + (-134/15625 : K) * θ + (1/15625 : K) * θ ^ 2) * θ_rel

theorem dec : TwoPrimes 5 Q1 Q2 1 1 1 2 :=
  twoPrimes_R (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4])
    (not_sq_dvd_norm_of_mul 9 pi_mul (by norm_num) (by norm_num [gI, cA4, cA6])) ident

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 33) (h1 : (5 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (5 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 5) (R0 := 7) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P5

namespace P7
noncomputable section

theorem fact : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := fact

def Rk1 : ℤ := 5001137306913679070041
def Rk2 : ℤ := 16502199699821022464941
def Rk3 : ℤ := 44209025356799578604560
private def πa : 𝓞 K := el 5878897032191765380883733800336779662955755064777228720120551 (-243074654729660745119034569985) 5049183731363126784000
private def πb : 𝓞 K := el 5878897032191765380883733800336779662955755064777228720120275 (-243074654729660745119034569981) 5049183731363126784000
def Q1 : Ideal (𝓞 K) := Ideal.span {((7 : ℕ) : 𝓞 K), πa}
def Q2 : Ideal (𝓞 K) := P1 7 6
def Q3 : Ideal (𝓞 K) := Ideal.span {((7 : ℕ) : 𝓞 K), πb}

theorem pia_mul : ((49 : ℤ) : 𝓞 K) * πa = (θ' - ((69 : ℤ) : 𝓞 K)) * (θ' - ((259 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem pib_mul : ((49 : ℤ) : 𝓞 K) * πb = (θ' - ((69 : ℤ) : 𝓞 K)) * (θ' - ((63 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πb, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem pi_sub : πa - πb = ((-4 : ℤ) : 𝓞 K) * (θ' - ((69 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, πb, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((6 : ℤ) : 𝓞 K)) * πa * πb = ((7 : ℕ) : 𝓞 K) * (el (-151536530109464955952899795995296142788477403003108801793182630435450670477172900710502988376988125410497268843443195692949111521790942770998713703408394) 13615262496964302275102647993067415179238260854136583555365049676130650870590836592301880194698882170114209430057356078614 (-52059818591561336275964924246505212302149271462963220703947377765943686569802679843595079128085384260278450688000)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, πb, coe_el, map_sub, map_mul, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((432098931866094755494954434324759260556288873949381727275866901/2401 : K) + (-467/2401 : K) * θ + (1/2401 : K) * θ ^ 2) * θ_rel

theorem dec : ThreePrimes 7 Q1 Q2 Q3 :=
  (threePrimes_of_double (p := 7) (R0 := 6) (a0 := 69) (c := -4)
    (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4]) (by norm_num)
    (not_sq_dvd_norm_of_mul 6 pia_mul (by norm_num) (by norm_num [gI, cA4, cA6]))
    (not_sq_dvd_norm_of_mul 6 pib_mul (by norm_num) (by norm_num [gI, cA4, cA6]))
    pi_sub (by norm_num) ident).swap12

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 27) (h1 : (7 : ℤ) ^ j ∣ A + B * Rk1)
    (h2 : ¬ (7 : ℤ) ^ (j + 1) ∣ A + B * Rk1) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm1 dec.natCast_notMem_sq1
    (sub_mem_pow_of_double (m := 2) (R0 := 6) (a0 := 69) (Rb := 63) (R := Rk1) (k := 27)
      dec.swap23 (right_mem_span_pair _ _) (by norm_num) (by convert pib_mul using 1; norm_num)
      (by norm_num [Rk1]) (by norm_num [Rk1]) (by norm_num [gI, cA4, cA6, Rk1])) A B hj h1 h2

theorem mult_Q2 (A B : ℤ) {j : ℕ} (hj : j < 27) (h1 : (7 : ℤ) ^ j ∣ A + B * Rk2)
    (h2 : ¬ (7 : ℤ) ^ (j + 1) ∣ A + B * Rk2) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 7) (R0 := 6) dec.norm2 (by norm_num [gI', cA4])
    (by norm_num [gI, cA4, cA6]) (by norm_num [Rk2]) (by norm_num [gI, cA4, cA6, Rk2]) A B hj h1 h2

theorem mult_Q3 (A B : ℤ) {j : ℕ} (hj : j < 27) (h1 : (7 : ℤ) ^ j ∣ A + B * Rk3)
    (h2 : ¬ (7 : ℤ) ^ (j + 1) ∣ A + B * Rk3) :
    multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm3 dec.rot.rot.natCast_notMem_sq1
    (sub_mem_pow_of_double (m := 2) (R0 := 6) (a0 := 69) (Rb := 259) (R := Rk3) (k := 27)
      dec.rot.rot (right_mem_span_pair _ _) (by norm_num) (by convert pia_mul using 1; norm_num)
      (by norm_num [Rk3]) (by norm_num [Rk3]) (by norm_num [gI, cA4, cA6, Rk3])) A B hj h1 h2

end
end P7

namespace P11
noncomputable section

theorem fact : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := fact

def Rk : ℤ := 46266420546256546523085
private def π : 𝓞 K := el 2380710368408235567465313687739687632106049571686646341206672 (-98435190758292367858121437436) 2044710767246224896000
def Q1 : Ideal (𝓞 K) := P1 11 0
def Q2 : Ideal (𝓞 K) := Ideal.span {((11 : ℕ) : 𝓞 K), π}

theorem pi_mul : ((121 : ℤ) : 𝓞 K) * π = (θ' - ((187 : ℤ) : 𝓞 K)) * (θ' - ((632 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((0 : ℤ) : 𝓞 K)) * π ^ 2 = ((11 : ℕ) : 𝓞 K) * (el (-15814086603310612878531563737193961028655264919224882457273884716918843350758240164161752331313055651788995874394811550008262705833477915739605045318528) 1420864923449584469128724471314432311636906828132637665092535541620074447227519723114638783123095806555355104139480265264 (-5432871395200100457557807663015482449471883732887630759859318219626163743449398267718935398162014501571698688000)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_pow, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((324642322964759395563451866509961878704950318519445324775888/11 : K) + (-149/1331 : K) * θ + (1/14641 : K) * θ ^ 2) * θ_rel

theorem dec : TwoPrimes 11 Q1 Q2 1 1 1 2 :=
  twoPrimes_R (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4])
    (not_sq_dvd_norm_of_mul 6 pi_mul (by norm_num) (by norm_num [gI, cA4, cA6])) ident

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 23) (h1 : (11 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (11 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 11) (R0 := 0) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P11

namespace P13
noncomputable section

theorem fact : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := fact

def Rk : ℤ := 224976624034181851865711
private def π : 𝓞 K := el 22158919582876654127946381247423246421910153705698785175837626 (-916204467827182808525591840688) 19031538679753324032000
def Q1 : Ideal (𝓞 K) := P1 13 2
def Q2 : Ideal (𝓞 K) := Ideal.span {((13 : ℕ) : 𝓞 K), π}

theorem pi_mul : ((13 : ℤ) : 𝓞 K) * π = (θ' - ((2 : ℤ) : 𝓞 K)) * (θ' - ((5 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((2 : ℤ) : 𝓞 K)) * π ^ 2 = ((13 : ℕ) : 𝓞 K) * (el (-1159251006622566005780786013307660184692759996791883423718596340448565495224833768313609132705510547540943816833916338460477084453635529543127514062404456) 104156448241456089366249524267444994376628235475735167545304403348703830719169878279539995901399806700750105165027808010228 (-398256427432121701770661120511108595394072911364540866161120542646953269544953316773303798320695664901692682240000)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_pow, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((432098931866094755494954434324759260556288873949381727275798274/169 : K) + (-17/169 : K) * θ + (1/169 : K) * θ ^ 2) * θ_rel

theorem dec : TwoPrimes 13 Q1 Q2 1 1 1 2 :=
  twoPrimes_R (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4])
    (not_sq_dvd_norm_of_mul 3 pi_mul (by norm_num) (by norm_num [gI, cA4, cA6])) ident

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 21) (h1 : (13 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (13 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 13) (R0 := 2) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P13

namespace P17
noncomputable section

theorem fact : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 17) := fact

def Rk1 : ℤ := 1412871192527611681745547
def Rk2 : ℤ := 2882255310063697362006450
def Rk3 : ℤ := 3833336310703836001051204
private def πa : 𝓞 K := el 996768008918327002295165938465405548390422139010671997529832 (-41213349763852513878313819831) 856089975213817344000
private def πb : 𝓞 K := el 996768008918327002295165938465405548390422139010671997529612 (-41213349763852513878313819829) 856089975213817344000
def Q1 : Ideal (𝓞 K) := Ideal.span {((17 : ℕ) : 𝓞 K), πa}
def Q2 : Ideal (𝓞 K) := Ideal.span {((17 : ℕ) : 𝓞 K), πb}
def Q3 : Ideal (𝓞 K) := P1 17 8

theorem pia_mul : ((289 : ℤ) : 𝓞 K) * πa = (θ' - ((110 : ℤ) : 𝓞 K)) * (θ' - ((2112 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem pib_mul : ((289 : ℤ) : 𝓞 K) * πb = (θ' - ((110 : ℤ) : 𝓞 K)) * (θ' - ((1534 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πb, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem pi_sub : πa - πb = ((-2 : ℤ) : 𝓞 K) * (θ' - ((110 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, πb, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((8 : ℤ) : 𝓞 K)) * πa * πb = ((17 : ℕ) : 𝓞 K) * (el (-1793754203099169504182735917572788123119279439503136407715557202165118028960174589293808981686383969107669787443621713431161981434611709427213612310936) 161165326357850845780702003687044572942282421639188418946944323344183853655431651838996737436622803408844511233676666223 (-616237671165738084039549392773601412681486038121713234217360762754673605232246030563198350693481909678600704000)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, πb, coe_el, map_sub, map_mul, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((432098931866094755494954434324759260556288873949381727279886991/83521 : K) + (-3875/83521 : K) * θ + (1/83521 : K) * θ ^ 2) * θ_rel

theorem dec : ThreePrimes 17 Q1 Q2 Q3 :=
  (threePrimes_of_double (p := 17) (R0 := 8) (a0 := 110) (c := -2)
    (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4]) (by norm_num)
    (not_sq_dvd_norm_of_mul 6 pia_mul (by norm_num) (by norm_num [gI, cA4, cA6]))
    (not_sq_dvd_norm_of_mul 6 pib_mul (by norm_num) (by norm_num [gI, cA4, cA6]))
    pi_sub (by norm_num) ident).rot

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 20) (h1 : (17 : ℤ) ^ j ∣ A + B * Rk1)
    (h2 : ¬ (17 : ℤ) ^ (j + 1) ∣ A + B * Rk1) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm1 dec.natCast_notMem_sq1
    (sub_mem_pow_of_double (m := 2) (R0 := 8) (a0 := 110) (Rb := 1534) (R := Rk1) (k := 20)
      dec (right_mem_span_pair _ _) (by norm_num) (by convert pib_mul using 1; norm_num)
      (by norm_num [Rk1]) (by norm_num [Rk1]) (by norm_num [gI, cA4, cA6, Rk1])) A B hj h1 h2

theorem mult_Q2 (A B : ℤ) {j : ℕ} (hj : j < 20) (h1 : (17 : ℤ) ^ j ∣ A + B * Rk2)
    (h2 : ¬ (17 : ℤ) ^ (j + 1) ∣ A + B * Rk2) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm2 dec.rot.natCast_notMem_sq1
    (sub_mem_pow_of_double (m := 2) (R0 := 8) (a0 := 110) (Rb := 2112) (R := Rk2) (k := 20)
      dec.swap12 (right_mem_span_pair _ _) (by norm_num) (by convert pia_mul using 1; norm_num)
      (by norm_num [Rk2]) (by norm_num [Rk2]) (by norm_num [gI, cA4, cA6, Rk2])) A B hj h1 h2

theorem mult_Q3 (A B : ℤ) {j : ℕ} (hj : j < 20) (h1 : (17 : ℤ) ^ j ∣ A + B * Rk3)
    (h2 : ¬ (17 : ℤ) ^ (j + 1) ∣ A + B * Rk3) :
    multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 17) (R0 := 8) dec.norm3 (by norm_num [gI', cA4])
    (by norm_num [gI, cA4, cA6]) (by norm_num [Rk3]) (by norm_num [gI, cA4, cA6, Rk3]) A B hj h1 h2

end
end P17

namespace P31
noncomputable section

theorem fact : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := fact

def Rk : ℤ := 874274046840483989870218
private def π : 𝓞 K := el 9292450147657951731074288910209748499510709618518845396319017 (-384214776830754080994603029967) 7980967833444942336000
def Q1 : Ideal (𝓞 K) := P1 31 19
def Q2 : Ideal (𝓞 K) := Ideal.span {((31 : ℕ) : 𝓞 K), π}

theorem pi_mul : ((31 : ℤ) : 𝓞 K) * π = (θ' - ((19 : ℤ) : 𝓞 K)) * (θ' - ((21 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((19 : ℤ) : 𝓞 K)) * π ^ 2 = ((31 : ℕ) : 𝓞 K) * (el (-85491405510045903618555499018067895809010229694425127058889692898077679514212758564872301573886204856183306204293407774642853208389922246501666649639117) 7681236507216240755182780195908071223227741264171065483703608124458654430321827159394139216479492992420890450231911281347 (-29370258503184565096510438782577917784275645307866569129801211357569561583897912978333956802255444743215699968000)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_pow, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((432098931866094755494954434324759260556288873949381727275802178/961 : K) + (-100/961 : K) * θ + (1/961 : K) * θ ^ 2) * θ_rel

theorem dec : TwoPrimes 31 Q1 Q2 1 1 1 2 :=
  twoPrimes_R (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4])
    (not_sq_dvd_norm_of_mul 3 pi_mul (by norm_num) (by norm_num [gI, cA4, cA6])) ident

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 17) (h1 : (31 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (31 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 31) (R0 := 19) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P31

namespace P41
noncomputable section

theorem fact : Fact (Nat.Prime 41) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 41) := fact

def Rk : ℤ := 22622826513337091044872790
def Q1 : Ideal (𝓞 K) := P1 41 32
def Q2 : Ideal (𝓞 K) := P2A 41 32

theorem cert : ω₃' ^ 2 + ((13 : ℤ) : 𝓞 K) * ω₃' + ((2 : ℤ) : 𝓞 K) =
    ((41 : ℕ) : 𝓞 K) * (el 3277746302362552672150211869659931566439262127729916756546942992647310506057972655061109618828 (-31726769510765287187065741784678690289286502) (-213844829848319972523901140179782455)) + hθ 32 * (el 0 38 0) := by
  apply RingOfIntegers.coe_injective
  simp only [coe_el, hθ, cA4, map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, algebraMap_θ', algebraMap_ω₃', ω₃]
  push_cast; linear_combination ((-70486210943656877028841095056176516590992125519/1854900287990970467123662121499663532032000000 : K) + (1/61211709503702025415080850009488896557056000000 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 41, n ^ 2 + ((13 : ℤ) : ZMod 41) * n + ((2 : ℤ) : ZMod 41) ≠ 0 := by
  decide

theorem dec : TwoPrimes 41 Q1 Q2 1 2 1 1 :=
  twoPrimes_A (by norm_num [gI, cA4, cA6]) (by norm_num [gI, cA4, cA6]) cert irr

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 16) (h1 : (41 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (41 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 41) (R0 := 32) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P41

namespace P43
noncomputable section

theorem fact : Fact (Nat.Prime 43) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 43) := fact

def Rk1 : ℤ := 1026431758464558001709478
def Rk2 : ℤ := 2450310552349510023651855
def Rk3 : ℤ := 2877398420781843298467280
private def πa : 𝓞 K := el 6699208245985965201472161772476795429879813911025214122927708 (-276992048412869221182155672784) 5753720996204493312000
private def πb : 𝓞 K := el 6699208245985965201472161772476795429879813911025214122927750 (-276992048412869221182155672798) 5753720996204493312000
def Q1 : Ideal (𝓞 K) := Ideal.span {((43 : ℕ) : 𝓞 K), πa}
def Q2 : Ideal (𝓞 K) := P1 43 3
def Q3 : Ideal (𝓞 K) := Ideal.span {((43 : ℕ) : 𝓞 K), πb}

theorem pia_mul : ((43 : ℤ) : 𝓞 K) * πa = (θ' - ((3 : ℤ) : 𝓞 K)) * (θ' - ((772 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem pib_mul : ((43 : ℤ) : 𝓞 K) * πb = (θ' - ((3 : ℤ) : 𝓞 K)) * (θ' - ((1374 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πb, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem pi_sub : πa - πb = ((14 : ℤ) : 𝓞 K) * (θ' - ((3 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, πb, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((3 : ℤ) : 𝓞 K)) * πa * πb = ((43 : ℕ) : 𝓞 K) * (el (-32033336203727690828485377029735459193752210871074804307747902013852784119064176081531028924676133214482708053684551491135502318919678885816349708399144) 2878132954161005047827866789517272694040151987002032217249509850224110233459009189132237963044973781366756439637977353112 (-11004935050603989319055460298987216950892101025654318488558986392646690610996646283575396038272048094240678912000)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, πb, coe_el, map_sub, map_mul, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((432098931866094755494954434324759260556288873949381727276880385/1849 : K) + (-2156/1849 : K) * θ + (1/1849 : K) * θ ^ 2) * θ_rel

theorem dec : ThreePrimes 43 Q1 Q2 Q3 :=
  (threePrimes_of_double (p := 43) (R0 := 3) (a0 := 3) (c := 14)
    (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4]) (by norm_num)
    (not_sq_dvd_norm_of_mul 3 pia_mul (by norm_num) (by norm_num [gI, cA4, cA6]))
    (not_sq_dvd_norm_of_mul 3 pib_mul (by norm_num) (by norm_num [gI, cA4, cA6]))
    pi_sub (by norm_num) ident).swap12

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 15) (h1 : (43 : ℤ) ^ j ∣ A + B * Rk1)
    (h2 : ¬ (43 : ℤ) ^ (j + 1) ∣ A + B * Rk1) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm1 dec.natCast_notMem_sq1
    (sub_mem_pow_of_double (m := 1) (R0 := 3) (a0 := 3) (Rb := 1374) (R := Rk1) (k := 15)
      dec.swap23 (right_mem_span_pair _ _) (by norm_num) (by convert pib_mul using 1; norm_num)
      (by norm_num [Rk1]) (by norm_num [Rk1]) (by norm_num [gI, cA4, cA6, Rk1])) A B hj h1 h2

theorem mult_Q2 (A B : ℤ) {j : ℕ} (hj : j < 15) (h1 : (43 : ℤ) ^ j ∣ A + B * Rk2)
    (h2 : ¬ (43 : ℤ) ^ (j + 1) ∣ A + B * Rk2) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 43) (R0 := 3) dec.norm2 (by norm_num [gI', cA4])
    (by norm_num [gI, cA4, cA6]) (by norm_num [Rk2]) (by norm_num [gI, cA4, cA6, Rk2]) A B hj h1 h2

theorem mult_Q3 (A B : ℤ) {j : ℕ} (hj : j < 15) (h1 : (43 : ℤ) ^ j ∣ A + B * Rk3)
    (h2 : ¬ (43 : ℤ) ^ (j + 1) ∣ A + B * Rk3) :
    multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm3 dec.rot.rot.natCast_notMem_sq1
    (sub_mem_pow_of_double (m := 1) (R0 := 3) (a0 := 3) (Rb := 772) (R := Rk3) (k := 15)
      dec.rot.rot (right_mem_span_pair _ _) (by norm_num) (by convert pia_mul using 1; norm_num)
      (by norm_num [Rk3]) (by norm_num [Rk3]) (by norm_num [gI, cA4, cA6, Rk3])) A B hj h1 h2

end
end P43

namespace P61
noncomputable section

theorem fact : Fact (Nat.Prime 61) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 61) := fact

def Rk1 : ℤ := 97256346856573442509634
def Rk2 : ℤ := 1082920702189543918955195
def Rk3 : ℤ := 8696655484315200733647611
private def πa : 𝓞 K := el 4722392697990106617431196003549216450571016363509577168622043 (-195256689864809450997257277541) 4055901685849069056000
private def πb : 𝓞 K := el 4722392697990106617431196003549216450571016363509577168624353 (-195256689864809450997257277583) 4055901685849069056000
def Q1 : Ideal (𝓞 K) := Ideal.span {((61 : ℕ) : 𝓞 K), πa}
def Q2 : Ideal (𝓞 K) := P1 61 55
def Q3 : Ideal (𝓞 K) := Ideal.span {((61 : ℕ) : 𝓞 K), πb}

theorem pia_mul : ((61 : ℤ) : 𝓞 K) * πa = (θ' - ((55 : ℤ) : 𝓞 K)) * (θ' - ((1009 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem pib_mul : ((61 : ℤ) : 𝓞 K) * πb = (θ' - ((55 : ℤ) : 𝓞 K)) * (θ' - ((3571 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πb, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem pi_sub : πa - πb = ((42 : ℤ) : 𝓞 K) * (θ' - ((55 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, πb, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((55 : ℤ) : 𝓞 K)) * πa * πb = ((61 : ℕ) : 𝓞 K) * (el (-11220650457746584580649423836468965250538794990863970912915991229347099379523282886568790944843527440870315176942762108464942572084811248297626232323009) 1008153619846943261055551807669536326366682433205527789880933643775576559912614640679629218060983065162864700465421987599 (-3854813271015509574766797583359233402037094520052749051799877727687804899811141083936907667427079097800598528000)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, πb, coe_el, map_sub, map_mul, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((432098931866094755494954434324759260556288873949381727280170820/3721 : K) + (-4746/3721 : K) * θ + (1/3721 : K) * θ ^ 2) * θ_rel

theorem dec : ThreePrimes 61 Q1 Q2 Q3 :=
  (threePrimes_of_double (p := 61) (R0 := 55) (a0 := 55) (c := 42)
    (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4]) (by norm_num)
    (not_sq_dvd_norm_of_mul 3 pia_mul (by norm_num) (by norm_num [gI, cA4, cA6]))
    (not_sq_dvd_norm_of_mul 3 pib_mul (by norm_num) (by norm_num [gI, cA4, cA6]))
    pi_sub (by norm_num) ident).swap12

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 14) (h1 : (61 : ℤ) ^ j ∣ A + B * Rk1)
    (h2 : ¬ (61 : ℤ) ^ (j + 1) ∣ A + B * Rk1) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm1 dec.natCast_notMem_sq1
    (sub_mem_pow_of_double (m := 1) (R0 := 55) (a0 := 55) (Rb := 3571) (R := Rk1) (k := 14)
      dec.swap23 (right_mem_span_pair _ _) (by norm_num) (by convert pib_mul using 1; norm_num)
      (by norm_num [Rk1]) (by norm_num [Rk1]) (by norm_num [gI, cA4, cA6, Rk1])) A B hj h1 h2

theorem mult_Q2 (A B : ℤ) {j : ℕ} (hj : j < 14) (h1 : (61 : ℤ) ^ j ∣ A + B * Rk2)
    (h2 : ¬ (61 : ℤ) ^ (j + 1) ∣ A + B * Rk2) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 61) (R0 := 55) dec.norm2 (by norm_num [gI', cA4])
    (by norm_num [gI, cA4, cA6]) (by norm_num [Rk2]) (by norm_num [gI, cA4, cA6, Rk2]) A B hj h1 h2

theorem mult_Q3 (A B : ℤ) {j : ℕ} (hj : j < 14) (h1 : (61 : ℤ) ^ j ∣ A + B * Rk3)
    (h2 : ¬ (61 : ℤ) ^ (j + 1) ∣ A + B * Rk3) :
    multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm3 dec.rot.rot.natCast_notMem_sq1
    (sub_mem_pow_of_double (m := 1) (R0 := 55) (a0 := 55) (Rb := 1009) (R := Rk3) (k := 14)
      dec.rot.rot (right_mem_span_pair _ _) (by norm_num) (by convert pia_mul using 1; norm_num)
      (by norm_num [Rk3]) (by norm_num [Rk3]) (by norm_num [gI, cA4, cA6, Rk3])) A B hj h1 h2

end
end P61

namespace P241
noncomputable section

theorem fact : Fact (Nat.Prime 241) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 241) := fact

def Rk1 : ℤ := 77882713723666282982801356
def Rk2 : ℤ := 119669311194784744715837265
def Rk3 : ℤ := 121027209290557429272822660
private def πa : 𝓞 K := el 1195294417333595450885074507122415782094738581635204179612084 (-49421817766611520791836904369) 1026597522144370176000
private def πb : 𝓞 K := el 1195294417333595450885074507122415782094738581635204179610004 (-49421817766611520791836904289) 1026597522144370176000
def Q1 : Ideal (𝓞 K) := Ideal.span {((241 : ℕ) : 𝓞 K), πa}
def Q2 : Ideal (𝓞 K) := P1 241 26
def Q3 : Ideal (𝓞 K) := Ideal.span {((241 : ℕ) : 𝓞 K), πb}

theorem pia_mul : ((241 : ℤ) : 𝓞 K) * πa = (θ' - ((26 : ℤ) : 𝓞 K)) * (θ' - ((23966 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem pib_mul : ((241 : ℤ) : 𝓞 K) * πb = (θ' - ((26 : ℤ) : 𝓞 K)) * (θ' - ((4686 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πb, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem pi_sub : πa - πb = ((-80 : ℤ) : 𝓞 K) * (θ' - ((26 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, πb, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((26 : ℤ) : 𝓞 K)) * πa * πb = ((241 : ℕ) : 𝓞 K) * (el (-181951822865618670241708290690262004063467237495573126699209955684296786851263677782755133177260060200512371721625509320238000371336975816613457245976) 16348017394399981849475361034636285924694380004289970230420555023712392229120114655277295119222051633251996540567390891 (-62508880755983247232859481677690851392098640548982857447403658396147530441022359879863698225021798122576384000)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, πb, coe_el, map_sub, map_mul, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((432098931866094755494954434324759260556288873949381727390368451/58081 : K) + (-28731/58081 : K) * θ + (1/58081 : K) * θ ^ 2) * θ_rel

theorem dec : ThreePrimes 241 Q1 Q2 Q3 :=
  (threePrimes_of_double (p := 241) (R0 := 26) (a0 := 26) (c := -80)
    (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4]) (by norm_num)
    (not_sq_dvd_norm_of_mul 3 pia_mul (by norm_num) (by norm_num [gI, cA4, cA6]))
    (not_sq_dvd_norm_of_mul 3 pib_mul (by norm_num) (by norm_num [gI, cA4, cA6]))
    pi_sub (by norm_num) ident).swap12

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 11) (h1 : (241 : ℤ) ^ j ∣ A + B * Rk1)
    (h2 : ¬ (241 : ℤ) ^ (j + 1) ∣ A + B * Rk1) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm1 dec.natCast_notMem_sq1
    (sub_mem_pow_of_double (m := 1) (R0 := 26) (a0 := 26) (Rb := 4686) (R := Rk1) (k := 11)
      dec.swap23 (right_mem_span_pair _ _) (by norm_num) (by convert pib_mul using 1; norm_num)
      (by norm_num [Rk1]) (by norm_num [Rk1]) (by norm_num [gI, cA4, cA6, Rk1])) A B hj h1 h2

theorem mult_Q2 (A B : ℤ) {j : ℕ} (hj : j < 11) (h1 : (241 : ℤ) ^ j ∣ A + B * Rk2)
    (h2 : ¬ (241 : ℤ) ^ (j + 1) ∣ A + B * Rk2) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 241) (R0 := 26) dec.norm2 (by norm_num [gI', cA4])
    (by norm_num [gI, cA4, cA6]) (by norm_num [Rk2]) (by norm_num [gI, cA4, cA6, Rk2]) A B hj h1 h2

theorem mult_Q3 (A B : ℤ) {j : ℕ} (hj : j < 11) (h1 : (241 : ℤ) ^ j ∣ A + B * Rk3)
    (h2 : ¬ (241 : ℤ) ^ (j + 1) ∣ A + B * Rk3) :
    multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm3 dec.rot.rot.natCast_notMem_sq1
    (sub_mem_pow_of_double (m := 1) (R0 := 26) (a0 := 26) (Rb := 23966) (R := Rk3) (k := 11)
      dec.rot.rot (right_mem_span_pair _ _) (by norm_num) (by convert pia_mul using 1; norm_num)
      (by norm_num [Rk3]) (by norm_num [Rk3]) (by norm_num [gI, cA4, cA6, Rk3])) A B hj h1 h2

end
end P241

namespace P233
noncomputable section

theorem fact : Fact (Nat.Prime 233) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 233) := fact

def Q1 : Ideal (𝓞 K) := P1 233 115
def Q2 : Ideal (𝓞 K) := Ideal.span {((233 : ℕ) : 𝓞 K), θ' - ((175 : ℤ) : 𝓞 K)}

theorem ident : (θ' - ((115 : ℤ) : 𝓞 K)) * (θ' - ((175 : ℤ) : 𝓞 K)) ^ 2 = ((233 : ℕ) : 𝓞 K) * (el (-15178179172900910276597205038479841250688476655748258680397956792658773222845314763244540907) 1854501853502552598690791563649397541726978315036179238827269 (-494820005673586424832000)) := by
  apply RingOfIntegers.coe_injective
  simp only [coe_el, map_sub, map_mul, map_pow, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((1 : K)) * θ_rel

theorem norm_pi : ¬ ((233 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - ((175 : ℤ) : 𝓞 K)) := by
  rw [norm_sub, dvd_neg]; norm_num [gI, cA4, cA6]

theorem dec : TwoPrimes 233 Q1 Q2 1 1 1 2 :=
  twoPrimes_R (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4]) norm_pi ident

theorem sq_233 : ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
    Ideal.span {((233 : ℕ) : 𝓞 K)} = primeAbove θ' 233 115 * J ^ 2 :=
  ⟨Q2, dec.ne_bot2, by have h := dec.span_eq; rwa [pow_one] at h⟩

end
end P233

namespace P4139
noncomputable section

theorem fact : Fact (Nat.Prime 4139) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 4139) := fact

def Q1 : Ideal (𝓞 K) := P1 4139 1224
def Q2 : Ideal (𝓞 K) := Ideal.span {((4139 : ℕ) : 𝓞 K), θ' - ((1457 : ℤ) : 𝓞 K)}

theorem ident : (θ' - ((1224 : ℤ) : 𝓞 K)) * (θ' - ((1457 : ℤ) : 𝓞 K)) ^ 2 = ((4139 : ℕ) : 𝓞 K) * (el (-854437242639746821562490643881099121182216095371987443999984664433264578452855673640889984) 104396939324980612586362511324971605304823894498119895494892 (-247410002836793212416000)) := by
  apply RingOfIntegers.coe_injective
  simp only [coe_el, map_sub, map_mul, map_pow, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((1 : K)) * θ_rel

theorem norm_pi : ¬ ((4139 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - ((1457 : ℤ) : 𝓞 K)) := by
  rw [norm_sub, dvd_neg]; norm_num [gI, cA4, cA6]

theorem dec : TwoPrimes 4139 Q1 Q2 1 1 1 2 :=
  twoPrimes_R (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4]) norm_pi ident

theorem sq_4139 : ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
    Ideal.span {((4139 : ℕ) : 𝓞 K)} = primeAbove θ' 4139 1224 * J ^ 2 :=
  ⟨Q2, dec.ne_bot2, by have h := dec.span_eq; rwa [pow_one] at h⟩

end
end P4139

theorem bad_primes_decomposition :
    TwoPrimes 2 P2.Q1 P2.Q2 1 1 1 2 ∧ TwoPrimes 3 P3.Q1 P3.Q2 1 1 1 2 ∧
    TwoPrimes 5 P5.Q1 P5.Q2 1 1 1 2 ∧ ThreePrimes 7 P7.Q1 P7.Q2 P7.Q3 ∧
    TwoPrimes 11 P11.Q1 P11.Q2 1 1 1 2 ∧ TwoPrimes 13 P13.Q1 P13.Q2 1 1 1 2 ∧
    ThreePrimes 17 P17.Q1 P17.Q2 P17.Q3 ∧ TwoPrimes 31 P31.Q1 P31.Q2 1 1 1 2 ∧
    TwoPrimes 41 P41.Q1 P41.Q2 1 2 1 1 ∧ ThreePrimes 43 P43.Q1 P43.Q2 P43.Q3 ∧
    ThreePrimes 61 P61.Q1 P61.Q2 P61.Q3 ∧ ThreePrimes 241 P241.Q1 P241.Q2 P241.Q3 ∧
    TwoPrimes 233 P233.Q1 P233.Q2 1 1 1 2 ∧ TwoPrimes 4139 P4139.Q1 P4139.Q2 1 1 1 2 :=
  ⟨P2.dec, P3.dec, P5.dec, P7.dec, P11.dec, P13.dec, P17.dec, P31.dec,
    P41.dec, P43.dec, P61.dec, P241.dec, P233.dec, P4139.dec⟩

end Conjectures.MathEncyclopedia.ExactRank29.BadKD
end
