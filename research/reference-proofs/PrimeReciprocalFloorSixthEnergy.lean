import Mathlib

/-!
# Sixth energy of prime reciprocal floors

`frozen_statement_iff_twelve` identifies the registered sixth-moment estimate with the
estimate for twelve pairwise distinct prime inputs. `all_denominators` and `sixth_energy_large`
give the permutation conclusion and count at the larger scale `24576 * K^12`.
`bin_small_residue` gives one Dirichlet approximant for a whole floor-sum class at the
registered scale, together with the induced congruence modulo each of its prime inputs.

Research task: `L-goldbach-prime-reciprocal-floor-sixth-energy`.
Contributor: Hachiwii, with Codex.
-/

open Finset
open scoped BigOperators

namespace PrimeReciprocalFloors

/-! ## Separation and prime multiplicities -/

private def cofactor (s : Finset ℕ) (p : ℕ) : ℕ := ∏ q ∈ s.erase p, q

private lemma mul_cofactor {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) :
    p * cofactor s p = ∏ q ∈ s, q :=
  s.mul_prod_erase id hp

private lemma floor_error {s : Finset ℕ} {X : ℕ} (a : ℕ → ℕ)
    (hpos : ∀ p ∈ s, 0 < p) (ha : ∑ p ∈ s, a p ≤ 6) :
    let Q := ∏ q ∈ s, q
    let rem := ∑ p ∈ s, a p * (X % p * cofactor s p)
    X * (∑ p ∈ s, a p * cofactor s p) = (∑ p ∈ s, a p * (X / p)) * Q + rem ∧
      rem < 6 * Q := by
  dsimp only
  have hQ : 0 < ∏ q ∈ s, q := Finset.prod_pos hpos
  constructor
  · rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← mul_cofactor hp]
    calc
      X * (a p * cofactor s p) =
          (p * (X / p) + X % p) * (a p * cofactor s p) := by rw [Nat.div_add_mod]
      _ = _ := by ring
  · have hb (p : ℕ) (hp : p ∈ s) :
        X % p * cofactor s p ≤ (∏ q ∈ s, q) - 1 := by
      have hc : 0 < cofactor s p :=
        Finset.prod_pos fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      have h := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt X (hpos p hp)) hc
      rw [mul_cofactor hp] at h
      omega
    calc
      ∑ p ∈ s, a p * (X % p * cofactor s p)
          ≤ ∑ p ∈ s, a p * ((∏ q ∈ s, q) - 1) :=
        Finset.sum_le_sum fun p hp => Nat.mul_le_mul_left _ (hb p hp)
      _ = (∑ p ∈ s, a p) * ((∏ q ∈ s, q) - 1) := (Finset.sum_mul ..).symm
      _ ≤ 6 * ((∏ q ∈ s, q) - 1) := Nat.mul_le_mul_right _ ha
      _ < 6 * ∏ q ∈ s, q := by omega

private lemma sum_cofactor_mod {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) (a : ℕ → ℕ) :
    (∑ q ∈ s, a q * cofactor s q) ≡ a p * cofactor s p [MOD p] := by
  rw [← s.sum_erase_add _ hp]
  have hd : p ∣ ∑ q ∈ s.erase p, a q * cofactor s q := by
    refine Finset.dvd_sum fun q hq => dvd_mul_of_dvd_right ?_ _
    exact Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hq).1.symm, hp⟩)
  change (_ + _) % p = _ % p
  simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]

/-- Equal sums of reciprocal floors determine the multiplicities once the error
    is smaller than the inverse product of the distinct prime denominators. -/
theorem weighted_injective {s : Finset ℕ} {X : ℕ} {a b : ℕ → ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ 6 < p)
    (ha : ∑ p ∈ s, a p ≤ 6) (hb : ∑ p ∈ s, b p ≤ 6)
    (hX : 6 * (∏ q ∈ s, q) ≤ X)
    (hfloor : ∑ p ∈ s, a p * (X / p) = ∑ p ∈ s, b p * (X / p)) :
    ∀ p ∈ s, a p = b p := by
  have hpos (p : ℕ) (hp : p ∈ s) := (hs p hp).1.pos
  obtain ⟨ea,ra⟩ := floor_error (X := X) a hpos ha
  obtain ⟨eb,rb⟩ := floor_error (X := X) b hpos hb
  rw [hfloor] at ea
  have hsum : ∑ p ∈ s, a p * cofactor s p = ∑ p ∈ s, b p * cofactor s p := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have g := Nat.mul_le_mul_left X (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at g
      omega
    · have g := Nat.mul_le_mul_left X (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at g
      omega
  intro p hp
  have ha' := sum_cofactor_mod hp a
  rw [hsum] at ha'
  have hcon := ha'.symm.trans (sum_cofactor_mod hp b)
  have hcop : p.Coprime (cofactor s p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (hs p hp).1 (hs q (Finset.mem_of_mem_erase hq)).1).mpr
      (Finset.mem_erase.mp hq).1.symm
  apply (Nat.ModEq.cancel_right_of_coprime hcop hcon).eq_of_lt_of_lt
  · exact (Finset.single_le_sum (fun q _ => Nat.zero_le (a q)) hp).trans_lt
      (ha.trans_lt (hs p hp).2)
  · exact (Finset.single_le_sum (fun q _ => Nat.zero_le (b q)) hp).trans_lt
      (hb.trans_lt (hs p hp).2)

def floors (X : ℕ) (a : Multiset ℕ) : ℕ := (a.map fun p => X / p).sum

private lemma count_floors {s : Finset ℕ} {a : Multiset ℕ}
    (h : ∀ p ∈ a, p ∈ s) (X : ℕ) :
    ∑ p ∈ s, a.count p * (X / p) = floors X a := by
  have hsub : a.toFinset ⊆ s := fun p hp => h p (Multiset.mem_toFinset.mp hp)
  calc
    ∑ p ∈ s, a.count p * (X / p) =
        ∑ p ∈ a.toFinset, a.count p * (X / p) := by
      symm
      apply Finset.sum_subset hsub
      intro p _ hp
      simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hp)]
    _ = floors X a := by
      simpa [floors, nsmul_eq_mul] using
        (Finset.sum_multiset_map_count a (fun p => X / p)).symm

theorem multiset_injective {K X d : ℕ} {a b : Multiset ℕ}
    (hK : 7 ≤ K) (ha : a.card ≤ 6) (hb : b.card ≤ 6)
    (hpr : ∀ p ∈ a + b, p.Prime ∧ K < p ∧ p ≤ 2 * K)
    (hd : (a + b).toFinset.card ≤ d) (hX : 6 * (2 * K)^d ≤ X)
    (hf : floors X a = floors X b) : a = b := by
  let s := (a + b).toFinset
  have h₁ : ∀ p ∈ a, p ∈ s := fun p hp => Multiset.mem_toFinset.mpr
    (Multiset.mem_add.mpr (Or.inl hp))
  have h₂ : ∀ p ∈ b, p ∈ s := fun p hp => Multiset.mem_toFinset.mpr
    (Multiset.mem_add.mpr (Or.inr hp))
  have hh (p : ℕ) (hp : p ∈ s) := hpr p (Multiset.mem_toFinset.mp hp)
  have hs : ∀ p ∈ s, p.Prime ∧ 6 < p := by
    intro p hp
    exact ⟨(hh p hp).1, (show 6 ≤ K by omega).trans_lt (hh p hp).2.1⟩
  have hprod : ∏ p ∈ s, p ≤ (2 * K)^d :=
    (Finset.prod_le_pow_card s id _ (fun p hp => (hh p hp).2.2)).trans
      (Nat.pow_le_pow_right (by omega) hd)
  have heq := weighted_injective (a := a.count) (b := b.count) hs
    ((Multiset.sum_count_eq_card h₁).le.trans ha)
    ((Multiset.sum_count_eq_card h₂).le.trans hb)
    ((Nat.mul_le_mul_left 6 hprod).trans hX)
    ((count_floors h₁ X).trans (hf.trans (count_floors h₂ X).symm))
  apply Multiset.ext.mpr
  intro p
  by_cases hp : p ∈ s
  · exact heq p hp
  · rw [Multiset.count_eq_zero.mpr (mt (h₁ p) hp),
        Multiset.count_eq_zero.mpr (mt (h₂ p) hp)]

/-- The original bound for X suffices whenever there are at most ten distinct
    denominators across the two sextuples. -/
theorem ten_distinct {K X : ℕ} {a b : Multiset ℕ}
    (hK : 7 ≤ K) (ha : a.card ≤ 6) (hb : b.card ≤ 6)
    (hpr : ∀ p ∈ a + b, p.Prime ∧ K < p ∧ p ≤ 2 * K)
    (hd : (a + b).toFinset.card ≤ 10) (hX : 65536 * K^10 ≤ X)
    (hf : floors X a = floors X b) : a = b := by
  apply multiset_injective hK ha hb hpr hd _ hf
  calc
    6 * (2 * K)^10 = 6144 * K^10 := by ring
    _ ≤ 65536 * K^10 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ X := hX

/-- Cancel a common denominator and apply the ten-denominator estimate to the
    two remaining quintuples. -/
theorem shared_denominator {K X : ℕ} {a b : Multiset ℕ} {p : ℕ}
    (hK : 7 ≤ K) (ha : a.card ≤ 6) (hb : b.card ≤ 6)
    (hpr : ∀ q ∈ a + b, q.Prime ∧ K < q ∧ q ≤ 2 * K)
    (hpa : p ∈ a) (hpb : p ∈ b) (hX : 65536 * K^10 ≤ X)
    (hf : floors X a = floors X b) : a = b := by
  have ha' := Multiset.card_erase_add_one hpa
  have hb' := Multiset.card_erase_add_one hpb
  have hpr' : ∀ q ∈ a.erase p + b.erase p, q.Prime ∧ K < q ∧ q ≤ 2 * K := by
    intro q hq
    exact hpr q (Multiset.mem_add.mpr ((Multiset.mem_add.mp hq).imp
      Multiset.mem_of_mem_erase Multiset.mem_of_mem_erase))
  have hd : (a.erase p + b.erase p).toFinset.card ≤ 10 :=
    (a.erase p + b.erase p).toFinset_card_le.trans (by rw [Multiset.card_add]; omega)
  have hfloor (v : Multiset ℕ) (hp : p ∈ v) : X / p + floors X (v.erase p) = floors X v := by
    conv_rhs => rw [← Multiset.cons_erase hp]
    simp [floors]
  have hf' : floors X (a.erase p) = floors X (b.erase p) :=
    Nat.add_left_cancel ((hfloor a hpa).trans (hf.trans (hfloor b hpb).symm))
  have hr := ten_distinct hK (by omega) (by omega) hpr' hd hX hf'
  calc
    a = p ::ₘ a.erase p := (Multiset.cons_erase hpa).symm
    _ = p ::ₘ b.erase p := by rw [hr]
    _ = b := Multiset.cons_erase hpb

/-- With two more powers of K, every collision between sextuples consists of
    the same six primes with the same multiplicities. -/
theorem all_denominators {K X : ℕ} {a b : Multiset ℕ}
    (hK : 7 ≤ K) (ha : a.card ≤ 6) (hb : b.card ≤ 6)
    (hpr : ∀ p ∈ a + b, p.Prime ∧ K < p ∧ p ≤ 2 * K)
    (hX : 24576 * K^12 ≤ X) (hf : floors X a = floors X b) : a = b := by
  apply multiset_injective (d := 12) hK ha hb hpr _ _ hf
  · exact (a + b).toFinset_card_le.trans (by rw [Multiset.card_add]; omega)
  · convert hX using 1
    ring

/-! ## Counting ordered prime tuples and recovering the frozen estimate -/

abbrev Sextuple (P : Finset ℕ) := Fin 6 → ↥P

def entries {P : Finset ℕ} (u : Sextuple P) : Multiset ℕ :=
  (List.ofFn fun i => (u i : ℕ) : List ℕ)

def score {P : Finset ℕ} (X : ℕ) (u : Sextuple P) : ℕ := ∑ i, X / (u i : ℕ)

private lemma score_eq {P : Finset ℕ} (X : ℕ) (u : Sextuple P) :
    score X u = floors X (entries u) := by
  simp only [score, floors, entries, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply]

private lemma card_entries {P : Finset ℕ} (u : Sextuple P) : (entries u).card = 6 := by
  simp [entries]

private lemma entry_mem {P : Finset ℕ} (u : Sextuple P) {p : ℕ} (hp : p ∈ entries u) :
    p ∈ P := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  exact (u i).property

private lemma repeated_support {P : Finset ℕ} (u : Sextuple P) (hu : ¬ Function.Injective u) :
    (entries u).toFinset.card ≤ 5 := by
  have hs : (entries u).toFinset = Finset.univ.image (fun i => (u i : ℕ)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp (Multiset.mem_toFinset.mp hp)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    · intro hp
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
      exact Multiset.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,hi⟩)
  rw [hs]
  have hn : ¬ Set.InjOn (fun i => (u i : ℕ)) (Finset.univ : Finset (Fin 6)) := by
    intro h
    exact hu fun _ _ he => h (Finset.mem_univ _) (Finset.mem_univ _) (congrArg Subtype.val he)
  have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin 6))) (f := fun i => (u i : ℕ))
  have hne := mt Finset.injOn_of_card_image_eq hn
  simp at hc hne
  omega

private lemma count_fibers {P : Finset ℕ} (C : Finset (Sextuple P × Sextuple P))
    (h : ∀ z ∈ C, ∀ w ∈ C, z.1 = w.1 → entries z.2 = entries w.2) :
    C.card ≤ 720 * P.card^6 := by
  classical
  let T := (Finset.univ : Finset (Sextuple P))
  let list (u : Sextuple P) := List.ofFn fun i => (u i : ℕ)
  have hl : Function.Injective list := by
    intro u v he
    have hh := List.ofFn_injective he
    exact funext fun i => Subtype.ext (congrFun hh i)
  have fiber (u : Sextuple P) : (C.filter fun z => z.1 = u).card ≤ 720 := by
    let F := C.filter fun z => z.1 = u
    change F.card ≤ 720
    rcases F.eq_empty_or_nonempty with he | ⟨w,hw⟩
    · simp [he]
    let L := (list w.2).permutations.toFinset
    have hm : Set.MapsTo (fun z : Sextuple P × Sextuple P => list z.2) F L := by
      intro z hz
      obtain ⟨hzc,hzu⟩ := Finset.mem_filter.mp hz
      obtain ⟨hwc,hwu⟩ := Finset.mem_filter.mp hw
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr
        (Multiset.coe_eq_coe.mp (h z hzc w hwc (hzu.trans hwu.symm))))
    have hi : Set.InjOn (fun z : Sextuple P × Sextuple P => list z.2) F := by
      intro z hz w hw he
      exact Prod.ext ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm) (hl he)
    exact (Finset.card_le_card_of_injOn _ hm hi).trans ((list w.2).permutations.toFinset_card_le.trans
      (by simp [list, List.length_permutations]; decide))
  calc
    C.card = ∑ u ∈ T, (C.filter fun z => z.1 = u).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := C) (t := T)
        fun _ _ => Finset.mem_univ _
    _ ≤ ∑ _u ∈ T, 720 := Finset.sum_le_sum fun u _ => fiber u
    _ = 720 * P.card^6 := by simp [T, Sextuple, Nat.mul_comm]

noncomputable def primeCollisions (X : ℕ) (P : Finset ℕ) : Finset (Sextuple P × Sextuple P) :=
  Finset.univ.filter fun z => score X z.1 = score X z.2

/-- Every one of the twelve prime entries is distinct. -/
noncomputable def twelveDistinct (X : ℕ) (P : Finset ℕ) : Finset (Sextuple P × Sextuple P) := by
  classical
  exact (primeCollisions X P).filter fun z => Function.Injective (Sum.elim z.1 z.2)

/-- The ordered collisions outside the twelve-distinct remainder cost at most `3 * 6!`
    times the number of possible first sextuples. -/
theorem count_except_twelve {K X : ℕ} (P : Finset ℕ) (hK : 7 ≤ K)
    (hX : 65536 * K^10 ≤ X) (hP : ∀ p ∈ P, p.Prime ∧ K < p ∧ p ≤ 2 * K) :
    (primeCollisions X P).card ≤ 2160 * P.card^6 + (twelveDistinct X P).card := by
  classical
  let C := primeCollisions X P
  let R := C.filter fun z => ¬ Function.Injective z.2
  let L := C.filter fun z => ¬ Function.Injective z.1
  let D := C.filter fun z => entries z.1 = entries z.2
  have score_mem {z : Sextuple P × Sextuple P} (hz : z ∈ C) :
      score X z.1 = score X z.2 := (Finset.mem_filter.mp hz).2
  have prime_entries (u v : Sextuple P) : ∀ p ∈ entries u + entries v,
      p.Prime ∧ K < p ∧ p ≤ 2 * K := by
    intro p hp
    exact hP p ((Multiset.mem_add.mp hp).elim (entry_mem u) (entry_mem v))
  have hR : R.card ≤ 720 * P.card^6 := by
    apply count_fibers
    intro z hz w hw he
    obtain ⟨hzc,hzn⟩ := Finset.mem_filter.mp hz
    obtain ⟨hwc,hwn⟩ := Finset.mem_filter.mp hw
    have hs : score X z.2 = score X w.2 :=
      (score_mem hzc).symm.trans ((congrArg (score X) he).trans (score_mem hwc))
    apply ten_distinct hK (card_entries _).le (card_entries _).le (prime_entries _ _) _ hX
      ((score_eq _ _).symm.trans (hs.trans (score_eq _ _)))
    rw [Multiset.toFinset_add]
    exact (Finset.card_union_le _ _).trans (by
      have hz' := repeated_support z.2 hzn
      have hw' := repeated_support w.2 hwn
      omega)
  have hL : L.card ≤ 720 * P.card^6 := by
    apply le_trans _ hR
    apply Finset.card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    intro z hz
    obtain ⟨hzc,hn⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (score_mem hzc).symm⟩, hn⟩
  have hD : D.card ≤ 720 * P.card^6 := by
    apply count_fibers
    intro z hz w hw he
    exact ((Finset.mem_filter.mp hz).2).symm.trans
      ((congrArg entries he).trans (Finset.mem_filter.mp hw).2)
  have hs : C ⊆ ((R ∪ L) ∪ D) ∪ twelveDistinct X P := by
    intro z hz
    by_cases hu : Function.Injective z.1
    · by_cases hv : Function.Injective z.2
      · by_cases hboth : Function.Injective (Sum.elim z.1 z.2)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hboth⟩)
        · have hc : ∃ i j, z.1 i = z.2 j := by
            by_contra! h
            apply hboth
            rintro (i | i) (j | j) he
            · exact congrArg Sum.inl (hu he)
            · exact False.elim (h i j he)
            · exact False.elim (h j i he.symm)
            · exact congrArg Sum.inr (hv he)
          obtain ⟨i,j,hij⟩ := hc
          have hip : (z.1 i : ℕ) ∈ entries z.1 := List.mem_ofFn.mpr ⟨i,rfl⟩
          have hjp : (z.1 i : ℕ) ∈ entries z.2 :=
            List.mem_ofFn.mpr ⟨j, congrArg Subtype.val hij.symm⟩
          have he := shared_denominator hK (card_entries _).le (card_entries _).le
            (prime_entries _ _) hip hjp hX
            ((score_eq _ _).symm.trans ((score_mem hz).trans (score_eq _ _)))
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,he⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,hv⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hu⟩)))
  have h := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have h₁ : ((R ∪ L) ∪ D).card ≤ (R ∪ L).card + D.card := Finset.card_union_le _ _
  have h₂ : (R ∪ L).card ≤ R.card + L.card := Finset.card_union_le _ _
  change C.card ≤ _
  omega

/-- At one fixed sum, specifying a prime in the sextuple fixes its whole
    multiset. Summing over its first prime gives a uniform seventh-power bound. -/
theorem prime_card_le_seventh {K X : ℕ} (P : Finset ℕ) (hK : 7 ≤ K)
    (hX : 65536 * K^10 ≤ X) (hP : ∀ p ∈ P, p.Prime ∧ K < p ∧ p ≤ 2 * K) :
    (primeCollisions X P).card ≤ 720 * P.card^7 := by
  classical
  let C := primeCollisions X P
  let first (z : Sextuple P × Sextuple P) := (z.2 0 : ℕ)
  have fiber (p : ℕ) : (C.filter fun z => first z = p).card ≤ 720 * P.card^6 := by
    apply count_fibers
    intro z hz w hw he
    obtain ⟨hzc,hzp⟩ := Finset.mem_filter.mp hz
    obtain ⟨hwc,hwp⟩ := Finset.mem_filter.mp hw
    have sz : score X z.1 = score X z.2 := (Finset.mem_filter.mp hzc).2
    have sw : score X w.1 = score X w.2 := (Finset.mem_filter.mp hwc).2
    have hs := sz.symm.trans ((congrArg (score X) he).trans sw)
    apply shared_denominator (p := p) hK (card_entries _).le (card_entries _).le _ _ _ hX
      ((score_eq _ _).symm.trans (hs.trans (score_eq _ _)))
    · intro q hq
      exact hP q ((Multiset.mem_add.mp hq).elim (entry_mem _) (entry_mem _))
    · exact List.mem_ofFn.mpr ⟨0,hzp⟩
    · exact List.mem_ofFn.mpr ⟨0,hwp⟩
  calc
    C.card = ∑ p ∈ P, (C.filter fun z => first z = p).card :=
      Finset.card_eq_sum_card_fiberwise (f := first) (s := C) (t := P) fun z _ => (z.2 0).property
    _ ≤ ∑ _p ∈ P, 720 * P.card^6 := Finset.sum_le_sum fun p _ => fiber p
    _ = 720 * P.card^7 := by simp; ring

theorem twelve_empty_large {K X : ℕ} (P : Finset ℕ) (hK : 7 ≤ K) (hX : 24576 * K^12 ≤ X)
    (hP : ∀ p ∈ P, p.Prime ∧ K < p ∧ p ≤ 2 * K) : twelveDistinct X P = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hc,hi⟩ := Finset.mem_filter.mp hz
  have hs : score X z.1 = score X z.2 := (Finset.mem_filter.mp hc).2
  have hm : entries z.1 = entries z.2 := all_denominators hK (card_entries _).le
    (card_entries _).le (fun q hq => hP q
      ((Multiset.mem_add.mp hq).elim (entry_mem _) (entry_mem _))) hX
    ((score_eq _ _).symm.trans (hs.trans (score_eq _ _)))
  have hp : (z.1 0 : ℕ) ∈ entries z.1 := List.mem_ofFn.mpr ⟨0,rfl⟩
  rw [hm] at hp
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hp
  have he : Sum.inl (0 : Fin 6) = Sum.inr j := hi (a₁ := Sum.inl 0) (a₂ := Sum.inr j)
    (Subtype.ext hj.symm)
  cases he

private theorem scaled_score_bounds {P : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hP : ∀ p ∈ P, 0 < p) (X : ℕ) (u : Sextuple P) :
    m * score X u ≤ score (m*X) u ∧ score (m*X) u ≤ m * score X u + 6*(m-1) := by
  have term (i : Fin 6) : m * (X / (u i : ℕ)) ≤ m*X / (u i : ℕ) ∧
      m*X / (u i : ℕ) ≤ m * (X / (u i : ℕ)) + (m-1) := by
    let p := (u i : ℕ)
    have hp : 0 < p := hP p (u i).property
    change m*(X/p) ≤ m*X/p ∧ m*X/p ≤ m*(X/p) + (m-1)
    constructor
    · apply (Nat.le_div_iff_mul_le hp).mpr
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self X p)
    · have up : X < (X/p+1)*p := by
        calc
          X = (X/p)*p + X%p := by simpa [Nat.mul_comm] using (Nat.div_add_mod X p).symm
          _ < (X/p)*p + p := Nat.add_lt_add_left (Nat.mod_lt X hp) _
          _ = _ := by ring
      have t : m*X/p < m*(X/p)+m := (Nat.div_lt_iff_lt_mul hp).mpr <| calc
        m*X < m*((X/p+1)*p) := Nat.mul_lt_mul_of_pos_left up hm
        _ = (m*(X/p)+m)*p := by ring
      omega
  unfold score
  rw [Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => (term i).1
  · calc
      ∑ i, m*X/(u i : ℕ) ≤ ∑ i : Fin 6, (m * (X / (u i : ℕ)) + (m-1)) :=
        Finset.sum_le_sum fun i _ => (term i).2
      _ = _ := by simp [Finset.sum_add_distrib]

/-- Refining a floor-sum bin from `X` to `m*X` produces at most `6*(m-1)+1`
    different values. Once `m*X` reaches the twelve-prime separation scale,
    each refined value has at most `6!` ordered representatives. -/
theorem prime_card_le_scaled {K X m : ℕ} (P : Finset ℕ) (hK : 7 ≤ K) (hm : 0 < m)
    (hX : 24576*K^12 ≤ m*X) (hP : ∀ p ∈ P, p.Prime ∧ K < p ∧ p ≤ 2*K) :
    (primeCollisions X P).card ≤ 720 * (6*(m-1)+1) * P.card^6 := by
  classical
  let C := primeCollisions X P
  let label (z : Sextuple P × Sextuple P) := score (m*X) z.2 - m * score X z.2
  have sb (v : Sextuple P) := scaled_score_bounds hm (fun _ hp => (hP _ hp).1.pos) X v
  have fiber (j : ℕ) : (C.filter fun z => label z = j).card ≤ 720*P.card^6 := by
    apply count_fibers
    intro z hz w hw he
    obtain ⟨hzc,hzj⟩ := Finset.mem_filter.mp hz
    obtain ⟨hwc,hwj⟩ := Finset.mem_filter.mp hw
    have sz : score X z.1 = score X z.2 := (Finset.mem_filter.mp hzc).2
    have sw : score X w.1 = score X w.2 := (Finset.mem_filter.mp hwc).2
    have hs := (sz.symm.trans ((congrArg (score X) he).trans sw))
    have hr : score (m*X) z.2 = score (m*X) w.2 := by
      have hzlo := (sb z.2).1
      have hwlo := (sb w.2).1
      dsimp [label] at hzj hwj
      rw [hs] at hzj hzlo
      omega
    exact all_denominators hK (card_entries _).le (card_entries _).le (fun p hp =>
      hP p ((Multiset.mem_add.mp hp).elim (entry_mem _) (entry_mem _))) hX
      ((score_eq _ _).symm.trans (hr.trans (score_eq _ _)))
  let R := Finset.range (6*(m-1)+1)
  calc
    C.card = ∑ j ∈ R, (C.filter fun z => label z = j).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro z _
      apply Finset.mem_range.mpr
      dsimp [label]
      have hhi := (sb z.2).2
      omega
    _ ≤ ∑ _j ∈ R, 720*P.card^6 := Finset.sum_le_sum fun j _ => fiber j
    _ = _ := by simp [R]; ring

def floorValues (X : ℕ) (P : Finset ℕ) : Finset ℕ :=
  P.image fun p => 2 * (X / p)

noncomputable def frozenCollisions (X : ℕ) (P : Finset ℕ) :
    Finset (Sextuple (floorValues X P) × Sextuple (floorValues X P)) := by
  classical
  let B := floorValues X P
  let T := (Finset.univ : Finset (Fin 6 → ↥B))
  exact (T.product T).filter fun z => (∑ i, (z.1 i : ℕ)) = ∑ i, (z.2 i : ℕ)

theorem frozen_card_eq {K X : ℕ} (P : Finset ℕ) (hK : 7 ≤ K)
    (hX : 65536 * K^10 ≤ X) (hP : ∀ p ∈ P, p.Prime ∧ K < p ∧ p ≤ 2 * K) :
    (primeCollisions X P).card = (frozenCollisions X P).card := by
  classical
  let B := floorValues X P
  let f (p : ↥P) : ↥B := ⟨2 * (X / (p : ℕ)), Finset.mem_image.mpr ⟨p,p.property,rfl⟩⟩
  have hfi : Function.Injective f := by
    intro p q he
    have h2 : 2 * (X / (p : ℕ)) = 2 * (X / (q : ℕ)) := congrArg Subtype.val he
    have hf : floors X ({(p : ℕ)} : Multiset ℕ) = floors X {(q : ℕ)} := by
      simp only [floors, Multiset.map_singleton, Multiset.sum_singleton]
      omega
    have hpr : ∀ r ∈ ({(p : ℕ)} : Multiset ℕ) + {(q : ℕ)}, r.Prime ∧ K < r ∧ r ≤ 2 * K := by
      intro r hr
      have hr' : r = (p : ℕ) ∨ r = (q : ℕ) := by simpa using hr
      rcases hr' with rfl | rfl
      · exact hP p p.property
      · exact hP q q.property
    have hd : (({(p : ℕ)} : Multiset ℕ) + {(q : ℕ)}).toFinset.card ≤ 10 :=
      (({(p : ℕ)} : Multiset ℕ) + {(q : ℕ)}).toFinset_card_le.trans (by simp)
    have hm := ten_distinct hK (by simp) (by simp) hpr hd hX hf
    exact Subtype.ext (by simpa using hm)
  have hfs : Function.Surjective f := by
    intro b
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp b.property
    exact ⟨⟨p,hp⟩, Subtype.ext he⟩
  let e := Equiv.ofBijective f ⟨hfi,hfs⟩
  let t : Sextuple P ≃ Sextuple B := Equiv.arrowCongr (Equiv.refl _) e
  have hsum (u : Sextuple P) : (∑ i, (t u i : ℕ)) = 2 * score X u := by
    change (∑ i, 2 * (X / (u i : ℕ))) = 2 * ∑ i, X / (u i : ℕ)
    rw [Finset.mul_sum]
  apply Finset.card_equiv (Equiv.prodCongr t t)
  intro z
  constructor
  · intro hz
    have he : score X z.1 = score X z.2 := (Finset.mem_filter.mp hz).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,?_⟩
    change (∑ i, (t z.1 i : ℕ)) = ∑ i, (t z.2 i : ℕ)
    rw [hsum, hsum, he]
  · intro hz
    have he : (∑ i, (t z.1 i : ℕ)) = ∑ i, (t z.2 i : ℕ) := (Finset.mem_filter.mp hz).2
    rw [hsum, hsum] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

def EnergyEstimate (count : ℕ → Finset ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (K X : ℕ) (P : Finset ℕ), 7 ≤ K → 65536 * K^10 ≤ X →
      (∀ p ∈ P, p.Prime ∧ K < p ∧ p ≤ 2 * K) →
        (count X P : ℝ) ≤ C * (K : ℝ)^ε * (P.card : ℝ)^6

/-- The original sixth-energy estimate is equivalent to its restriction to
    twelve pairwise distinct primes. Both directions keep the original
    threshold, the arbitrary subset of primes, and the exponent ε. -/
theorem frozen_iff_twelve :
    EnergyEstimate (fun X P => (frozenCollisions X P).card) ↔
    EnergyEstimate (fun X P => (twelveDistinct X P).card) := by
  constructor
  · intro h ε hε
    obtain ⟨C,hC,hh⟩ := h ε hε
    refine ⟨C,hC,fun K X P hK hX hP => ?_⟩
    have hbound := hh K X P hK hX hP
    have hs : (twelveDistinct X P).card ≤ (primeCollisions X P).card :=
      Finset.card_filter_le ..
    rw [frozen_card_eq P hK hX hP] at hs
    exact (Nat.cast_le.mpr hs).trans hbound
  · intro h ε hε
    obtain ⟨C,hC,hh⟩ := h ε hε
    refine ⟨C + 2160,by positivity,fun K X P hK hX hP => ?_⟩
    have hb := count_except_twelve P hK hX hP
    rw [frozen_card_eq P hK hX hP] at hb
    have hc : ((frozenCollisions X P).card : ℝ) ≤
        2160 * (P.card : ℝ)^6 + ((twelveDistinct X P).card : ℝ) := by exact_mod_cast hb
    have hbound := hh K X P hK hX hP
    have hone : 1 ≤ (K : ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ K by omega)) hε.le
    have hmul := mul_le_mul_of_nonneg_right hone (show 0 ≤ (P.card : ℝ)^6 by positivity)
    dsimp only at hbound ⊢
    nlinarith

/-- At the permutation threshold the original doubled-image energy is at most
    `6!` times the number of choices of its first prime sextuple. -/
theorem sixth_energy_large {K X : ℕ} (P : Finset ℕ)
    (hK : 7 ≤ K) (hX : 24576 * K^12 ≤ X)
    (hP : ∀ r ∈ P, r.Prime ∧ K < r ∧ r ≤ 2*K) :
    let B := P.image (fun r => 2 * (X/r))
    let T := (Finset.univ : Finset (Fin 6 → ↥B))
    ((T.product T).filter fun z => (∑ i, (z.1 i : ℕ)) = ∑ i, (z.2 i : ℕ)).card ≤
      720 * P.card^6 := by
  classical
  have hk2 : 3 ≤ K^2 := (show 3 ≤ 7^2 by decide).trans (Nat.pow_le_pow_left hK 2)
  have hx₀ : 65536*K^10 ≤ X := calc
    65536*K^10 ≤ (24576*3)*K^10 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ (24576*K^2)*K^10 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk2)
    _ = 24576*K^12 := by ring
    _ ≤ X := hX
  change (frozenCollisions X P).card ≤ _
  rw [← frozen_card_eq P hK hx₀ hP]
  simpa using prime_card_le_scaled (m := 1) P hK (by decide) (by simpa using hX) hP

def FrozenStatement : Prop := by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (K X : ℕ) (P : Finset ℕ), 7 ≤ K → 65536 * K^10 ≤ X →
        (∀ r ∈ P, Nat.Prime r ∧ K < r ∧ r ≤ 2*K) →
        let B := P.image (fun r => 2*(X/r))
        let T := (Finset.univ : Finset (Fin 6 → ↥B))
        (((T.product T).filter (fun uv =>
          (∑ i : Fin 6, (uv.1 i : ℕ)) = ∑ i : Fin 6, (uv.2 i : ℕ))).card : ℝ)
             ≤ C*(K:ℝ)^ε*(P.card:ℝ)^6

theorem frozen_statement_iff_twelve : FrozenStatement ↔
    EnergyEstimate (fun X P => (twelveDistinct X P).card) := frozen_iff_twelve

/-! ## Small integer residuals at the original floor scale -/

theorem nat_floor_interval {X d : ℕ} (hd : 0 < d) :
    ((X / d : ℕ) : ℝ) ≤ (X : ℝ)/d ∧ (X : ℝ)/d < (X / d : ℕ) + 1 := by
  refine ⟨Nat.cast_div_le, (div_lt_iff₀ (by exact_mod_cast hd)).mpr ?_⟩
  exact_mod_cast calc
    X = X / d * d + X % d := by simpa [Nat.mul_comm] using (Nat.div_add_mod X d).symm
    _ < X / d * d + d := Nat.add_lt_add_left (Nat.mod_lt X hd) _
    _ = (X / d + 1) * d := by ring

def sixProduct (u : Fin 6 → ℕ) : ℕ := ∏ i, u i

def sixCofactor (u : Fin 6 → ℕ) (i : Fin 6) : ℕ := ∏ j ∈ Finset.univ.erase i, u j

def sixNumerator (u : Fin 6 → ℕ) : ℕ := ∑ i, sixCofactor u i

private theorem cofactor_mul (u : Fin 6 → ℕ) (i : Fin 6) :
    u i * sixCofactor u i = sixProduct u := Finset.univ.mul_prod_erase u (Finset.mem_univ i)

private theorem ratio_six (u : Fin 6 → ℕ) (hp : ∀ i, 0 < u i) :
    (sixNumerator u : ℝ) / sixProduct u = ∑ i, (1 : ℝ)/(u i : ℝ) := by
  have hQ : 0 < sixProduct u := Finset.prod_pos fun i _ => hp i
  change (↑(∑ i, sixCofactor u i) : ℝ) / sixProduct u = _
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply (div_eq_div_iff (by exact_mod_cast hQ.ne') (by exact_mod_cast (hp i).ne')).mpr
  rw [one_mul, mul_comm]
  exact_mod_cast cofactor_mul u i

theorem center_distance {X s : ℕ} (hX : 0 < X)
    (u : Fin 6 → ℕ) (hp : ∀ i, 0 < u i) (hs : ∑ i, X/u i = s) :
    |(sixNumerator u : ℝ)/sixProduct u - ((s : ℝ)+3)/X| ≤ 3/(X : ℝ) := by
  have hsr : (∑ i, ((X/u i : ℕ) : ℝ)) = s := by exact_mod_cast hs
  have lo : (s : ℝ) ≤ ∑ i, (X : ℝ)/u i := by
    rw [← hsr]
    exact Finset.sum_le_sum fun i _ => (nat_floor_interval (X := X) (hp i)).1
  have hi : (∑ i, (X : ℝ)/u i) ≤ (s : ℝ)+6 := by
    calc
      _ ≤ ∑ i, (((X/u i : ℕ) : ℝ)+1) :=
        Finset.sum_le_sum fun i _ => (nat_floor_interval (X := X) (hp i)).2.le
      _ = _ := by simp [Finset.sum_add_distrib,hsr]
  have hsum : (X : ℝ)*((sixNumerator u : ℝ)/sixProduct u) = ∑ i, (X : ℝ)/u i := by
    rw [ratio_six u hp, Finset.mul_sum]
    simp only [mul_one_div]
  rw [le_div_iff₀ (by exact_mod_cast hX)]
  calc
    _ = |((sixNumerator u : ℝ)/sixProduct u - ((s : ℝ)+3)/X) * X| := by
      rw [abs_mul, abs_of_pos (by exact_mod_cast hX : (0:ℝ)<X)]
    _ = |(∑ i, (X : ℝ)/u i) - ((s : ℝ)+3)| := by
      rw [sub_mul, div_mul_cancel₀ _ (by exact_mod_cast hX.ne'), mul_comm _ (X : ℝ), hsum]
    _ ≤ _ := abs_le.mpr ⟨by linarith,by linarith⟩

/-- One Dirichlet approximant works for every representation of a fixed floor
    score `s`. Its residual has absolute value less than every prime in `(K,2K]`. -/
theorem exists_bin_approximant {K X : ℕ} (hK : 7 ≤ K) (hX : 65536*K^10 ≤ X) (s : ℕ) :
    ∃ a q : ℤ, 0 < q ∧ q ≤ (128*K^5 : ℕ) ∧
      ∀ u : Fin 6 → ℕ, (∀ i, K < u i ∧ u i ≤ 2*K) → (∑ i, X/u i) = s →
        8 * |q*(sixNumerator u : ℤ) - a*(sixProduct u : ℤ)| ≤ 7*(K : ℤ) := by
  let k : ℝ := K
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (show 0 < K by omega)
  have hXn : 0 < X := (show 0 < 65536*K^10 by positivity).trans_le hX
  have hx : (0:ℝ)<X := by exact_mod_cast hXn
  let α : ℝ := ((s : ℝ)+3)/X
  let N := 128*K^5
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨a,q,hq,hqn,ha⟩ := Real.exists_int_int_abs_mul_sub_le α hN
  refine ⟨a,q,hq,hqn,?_⟩
  intro u hu hscore
  have hQn : 0 < sixProduct u := Finset.prod_pos fun i _ => by have h := (hu i).1; omega
  have hQ : (0:ℝ)<sixProduct u := by exact_mod_cast hQn
  have HQ : sixProduct u ≤ (2*K)^6 := by
    simpa [sixProduct] using Finset.prod_le_pow_card Finset.univ u (2*K) (fun i _ => (hu i).2)
  have hdist := center_distance hXn u (fun i => by have h := (hu i).1; omega) hscore
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hqb : (q : ℝ) ≤ 128*k^5 := by dsimp [N] at hqn; dsimp [k]; exact_mod_cast hqn
  have haq : |(q : ℝ)*α - a| ≤ 1/(128*k^5) := by
    apply ha.trans
    have hn : (N : ℝ) = 128*k^5 := by dsimp [N,k]; push_cast; ring
    rw [hn]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hQb : (sixProduct u : ℝ) ≤ (2*k)^6 := by dsimp [k]; exact_mod_cast HQ
  have hxr : 65536*k^10 ≤ (X : ℝ) := by dsimp [k]; exact_mod_cast hX
  have exactResidual : (q : ℝ)*sixNumerator u-(a : ℝ)*sixProduct u =
      ((q : ℝ)*((sixNumerator u : ℝ)/sixProduct u-α) + ((q : ℝ)*α-a)) * sixProduct u := by
    field_simp
    ring
  have main : |(q : ℝ)*sixNumerator u-(a : ℝ)*sixProduct u| ≤ 7*k/8 := by
    rw [exactResidual, abs_mul, abs_of_pos hQ]
    calc
      _ ≤ (|(q : ℝ)*((sixNumerator u : ℝ)/sixProduct u-α)| + |(q : ℝ)*α-a|) * sixProduct u :=
        mul_le_mul_of_nonneg_right (abs_add_le ..) hQ.le
      _ ≤ (128*k^5*(3/(X : ℝ)) + 1/(128*k^5)) * (2*k)^6 := by
        rw [abs_mul,abs_of_pos hqr]
        exact mul_le_mul (add_le_add (mul_le_mul hqb hdist (abs_nonneg _) (by positivity)) haq)
          hQb hQ.le (by positivity)
      _ ≤ (128*k^5*(3/(65536*k^10)) + 1/(128*k^5)) * (2*k)^6 := by
        gcongr
      _ = _ := by field_simp; ring
  have hfinal : 8 * |(q : ℝ)*sixNumerator u-(a : ℝ)*sixProduct u| ≤ 7*(K : ℝ) := by
    change 8 * _ ≤ 7*k
    linarith
  exact_mod_cast hfinal

/-- This is the cyclic system satisfied by a six-prime representation after
    the real interval has been replaced by the integer residual. -/
theorem bin_residual_mod (a q : ℤ) (u : Fin 6 → ℕ) (i : Fin 6) :
    q*(sixNumerator u : ℤ)-a*(sixProduct u : ℤ) ≡ q*(sixCofactor u i : ℤ) [ZMOD (u i : ℤ)] := by
  have hp : u i ∣ sixProduct u := ⟨_, (cofactor_mul u i).symm⟩
  have hdiv : u i ∣ ∑ j ∈ Finset.univ.erase i, sixCofactor u j := by
    apply Finset.dvd_sum
    intro j hj
    exact Finset.dvd_prod_of_mem u (Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ _⟩)
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin 6)) (sixCofactor u) (Finset.mem_univ i)
  have hN : (sixNumerator u : ℤ) ≡ (sixCofactor u i : ℤ) [ZMOD (u i : ℤ)] := by
    change (↑(∑ j, sixCofactor u j) : ℤ) ≡ _ [ZMOD _]
    rw [← hs, Nat.cast_add]
    have hz : (↑(∑ j ∈ Finset.univ.erase i, sixCofactor u j) : ℤ) ≡ 0 [ZMOD (u i : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hdiv)
    simpa using hz.add_right (sixCofactor u i : ℤ)
  have hP : (sixProduct u : ℤ) ≡ 0 [ZMOD (u i : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hp)
  simpa using (hN.mul_left q).sub (hP.mul_left a)

theorem product_coprime_numerator (u : Fin 6 → ℕ) (hi : Function.Injective u)
    (hprime : ∀ i, (u i).Prime) : (sixProduct u).Coprime (sixNumerator u) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro i _
  apply (hprime i).coprime_iff_not_dvd.mpr
  intro hsum
  have hc : (u i).Coprime (sixCofactor u i) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    apply (Nat.coprime_primes (hprime i) (hprime j)).mpr
    exact fun he => (Finset.mem_erase.mp hj).1 (hi he.symm)
  have hd : u i ∣ ∑ j ∈ Finset.univ.erase i, sixCofactor u j := by
    apply Finset.dvd_sum
    intro j hj
    exact Finset.dvd_prod_of_mem u (Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ _⟩)
  have h := Nat.dvd_sub hsum hd
  unfold sixNumerator at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Nat.add_sub_cancel_left] at h
  exact ((hprime i).coprime_iff_not_dvd.mp hc) h

/-- Above `K = 128` an injective prime sextuple has reduced denominator bigger
    than the Dirichlet denominator, so its residual cannot vanish. -/
theorem bin_residual_ne_zero {K : ℕ} (hK : 128 ≤ K) {q : ℤ} (hq : 0 < q)
    (hqbound : q ≤ (128*K^5 : ℕ)) (a : ℤ) (u : Fin 6 → ℕ) (hi : Function.Injective u)
    (hprime : ∀ i, (u i).Prime) (hlo : ∀ i, K < u i) :
    q*(sixNumerator u : ℤ)-a*(sixProduct u : ℤ) ≠ 0 := by
  intro hz
  have he := sub_eq_zero.mp hz
  have hd : (sixProduct u : ℤ) ∣ q*(sixNumerator u : ℤ) := he ▸ dvd_mul_left _ _
  have hnat : sixProduct u ∣ q.natAbs * sixNumerator u := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  have hsmall := Nat.le_of_dvd (Int.natAbs_pos.mpr hq.ne')
    ((product_coprime_numerator u hi hprime).dvd_of_dvd_mul_right hnat)
  have hzsmall : (sixProduct u : ℤ) ≤ q := by
    have h' : (sixProduct u : ℤ) ≤ (q.natAbs : ℤ) := by exact_mod_cast hsmall
    simpa only [Int.natCast_natAbs,abs_of_pos hq] using h'
  have hlarge : 128*K^5 < sixProduct u := calc
    128*K^5 ≤ K*K^5 := Nat.mul_le_mul_right _ hK
    _ = K^6 := by ring
    _ < (K+1)^6 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ = ∏ _i : Fin 6, (K+1) := by simp
    _ ≤ sixProduct u := Finset.prod_le_prod fun i _ => hlo i
  have h' : ((128*K^5 : ℕ) : ℤ) < sixProduct u := by exact_mod_cast hlarge
  omega

/-- A nonzero residual smaller than the smallest input prime is coprime to
    every prime denominator. Its Dirichlet multiplier is coprime to them too. -/
theorem bin_prime_exclusions {K : ℕ} {a q : ℤ} (u : Fin 6 → ℕ) (hlo : ∀ i, K < u i)
    (hn : q*(sixNumerator u : ℤ)-a*(sixProduct u : ℤ) ≠ 0)
    (hb : 8*|q*(sixNumerator u : ℤ)-a*(sixProduct u : ℤ)| ≤ 7*(K : ℤ)) (i : Fin 6) :
    ¬ (u i : ℤ) ∣ (q*(sixNumerator u : ℤ)-a*(sixProduct u : ℤ)) ∧ ¬ (u i : ℤ) ∣ q := by
  let h := q*(sixNumerator u : ℤ)-a*(sixProduct u : ℤ)
  have hn' : h ≠ 0 := hn
  have hsmall : h.natAbs < u i := by
    have hy : (K : ℤ) < (u i : ℤ) := by exact_mod_cast hlo i
    have hb' : 8*|h| ≤ 7*(K : ℤ) := hb
    have hh : (h.natAbs : ℤ) < (u i : ℤ) := by
      rw [Int.natCast_natAbs]
      linarith [abs_nonneg h]
    exact_mod_cast hh
  have hcop : ¬(u i : ℤ) ∣ h := by
    intro hd
    have hd' : u i ∣ h.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact hsmall.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn') hd')
  refine ⟨hcop,?_⟩
  intro hq
  apply hcop
  have hp : (u i : ℤ) ∣ (sixProduct u : ℤ) := by
    exact_mod_cast (show u i ∣ sixProduct u from ⟨_, (cofactor_mul u i).symm⟩)
  exact dvd_sub (dvd_mul_of_dvd_left hq _) (dvd_mul_of_dvd_right hp _)

/-- The common approximant and the complete small-residual congruence for
    every injective prime sextuple contributing to the same score. -/
theorem bin_small_residue {K X : ℕ} (hK : 128 ≤ K) (hX : 65536*K^10 ≤ X) (s : ℕ) :
    ∃ a q : ℤ, 0 < q ∧ q ≤ (128*K^5 : ℕ) ∧
      ∀ u : Fin 6 → ℕ, Function.Injective u →
        (∀ i, (u i).Prime ∧ K < u i ∧ u i ≤ 2*K) → (∑ i, X/u i) = s →
        let h := q*(sixNumerator u : ℤ)-a*(sixProduct u : ℤ)
        h ≠ 0 ∧ 8*|h| ≤ 7*(K : ℤ) ∧
          ∀ i, (h ≡ q*(sixCofactor u i : ℤ) [ZMOD (u i : ℤ)]) ∧
            ¬ (u i : ℤ) ∣ h ∧ ¬ (u i : ℤ) ∣ q := by
  obtain ⟨a,q,hq,hqb,h⟩ := exists_bin_approximant (by omega : 7 ≤ K) hX s
  refine ⟨a,q,hq,hqb,?_⟩
  intro u hi hp hs
  have hb := h u (fun i => (hp i).2) hs
  have hn := bin_residual_ne_zero hK hq hqb a u hi (fun i => (hp i).1) (fun i => (hp i).2.1)
  exact ⟨hn,hb,fun i => ⟨bin_residual_mod a q u i,
    bin_prime_exclusions u (fun i => (hp i).2.1) hn hb i⟩⟩

end PrimeReciprocalFloors
