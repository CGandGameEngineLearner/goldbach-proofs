import R20PrimePrefixRank

/-!
# Finite prefixes of the binary odd-prime relation lattice

`R20Prefix.rank_through_million` certifies the exact rank for every cutoff from
5 to 1,000,000. For a target after a known smaller prime q, write d = p - q.
For every even d up to 2048 a small prime a at most 79 makes a+d prime.
Then p+a=q+(a+d), and a<q makes both terms strictly smaller than p.
The smaller prime anchors and all difference witnesses are checked in the kernel.

`R20Prefix.rank_through_four_e18_of_reported_gap` takes the consecutive prime
gap bound from Table 8 in T. Oliveira e Silva, S. Herzog and S. Pardi,
Math. Comp. 83 (2014), p. 2050, doi:10.1090/S0025-5718-2013-02787-1.
Its hypothesis states exactly the external numerical input.
-/

namespace PrimeRelationDescent

private def primeCheck (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt-1)).all (fun j => decide (n % (j+2) ≠ 0))

private theorem primeCheck_iff (n : ℕ) : primeCheck n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · intro h
    have hh : 2 ≤ n ∧ (List.range (n.sqrt-1)).all (fun j => decide (n % (j+2) ≠ 0)) = true := by
      simpa [primeCheck] using h
    refine ⟨hh.1,?_⟩
    intro d hd hbound hdiv
    have hj := List.all_eq_true.mp hh.2 (d-2) (List.mem_range.mpr (by omega))
    have hn := of_decide_eq_true hj
    have he : d-2+2 = d := by omega
    exact hn (by rw [he]; exact (Nat.dvd_iff_mod_eq_zero ..).mp hdiv)
  · rintro ⟨hn,hd⟩
    have hall : (List.range (n.sqrt-1)).all (fun j => decide (n % (j+2) ≠ 0)) = true := by
      apply List.all_eq_true.mpr
      intro j hj
      have h := List.mem_range.mp hj
      apply decide_eq_true
      exact fun hz => hd (j+2) (by omega) (by omega) ((Nat.dvd_iff_mod_eq_zero ..).mpr hz)
    unfold primeCheck
    rw [hall]
    simp [hn]

/-- Kernel evaluation of the finite certificates only has to inspect divisors up to the square root. -/
local instance (priority := high) squareRootPrimeDec (n : ℕ) : Decidable n.Prime :=
  decidable_of_iff (primeCheck n = true) (primeCheck_iff n)

def hasEarlier (p : ℕ) : Prop :=
  ∃ a b c : ℕ, earlierPrime p a ∧ earlierPrime p b ∧ earlierPrime p c ∧ p+a = b+c

def initialCheck (M : ℕ) : Bool :=
  (List.range (M+1)).all fun p =>
    if 7 ≤ p ∧ Odd p then (List.range p).any fun a =>
      (List.range p).any fun b =>
        let c := p+a-b
        decide (3 ≤ a ∧ a.Prime ∧ 3 ≤ b ∧ b.Prime ∧ 3 ≤ c ∧ c < p ∧ c.Prime ∧ p+a = b+c)
    else true

theorem initial_check_sound {M : ℕ} (h : initialCheck M = true) (p : ℕ)
    (hp : 7 ≤ p) (hm : p ≤ M) (ho : Odd p) : hasEarlier p := by
  have hk := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
  have htest : 7 ≤ p ∧ Odd p := ⟨hp,ho⟩
  simp only [ite_eq_left htest] at hk
  obtain ⟨a,ha,hk⟩ := List.any_eq_true.mp hk
  obtain ⟨b,hb,hh⟩ := List.any_eq_true.mp hk
  obtain ⟨ha',hpa,hb',hpb,hc,hcp,hpc,he⟩ := of_decide_eq_true hh
  exact ⟨a,b,p+a-b,⟨ha',List.mem_range.mp ha,hpa,hpa.odd_of_ne_two (by omega)⟩,
    ⟨hb',List.mem_range.mp hb,hpb,hpb.odd_of_ne_two (by omega)⟩,
    ⟨hc,hcp,hpc,hpc.odd_of_ne_two (by omega)⟩,he⟩

/-- For every even gap d up to D, select a small prime a for which a+d is prime. -/
def differenceCheck (D A : ℕ) (small : List ℕ) : Bool :=
  (List.range (D/2+1)).all fun k =>
    small.any fun a => decide (3 ≤ a ∧ a ≤ A ∧ a.Prime ∧ (a+2*k).Prime)

def gapWitnesses (D A : ℕ) : Prop :=
  ∀ d : ℕ, d ≤ D → Even d → ∃ a : ℕ, 3 ≤ a ∧ a ≤ A ∧ a.Prime ∧ (a+d).Prime

theorem difference_check_sound {D A : ℕ} {small : List ℕ} (h : differenceCheck D A small = true) :
    gapWitnesses D A := by
  intro d hd he
  obtain ⟨k,rfl⟩ := he
  have hk := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp hk
  obtain ⟨hs,hA,hp,hsum⟩ := of_decide_eq_true ha
  exact ⟨a,hs,hA,hp,by simpa [two_mul] using hsum⟩

theorem near_anchor {D A p q : ℕ} (hA : 2 ≤ A) (hgap : gapWitnesses D A)
    (hq : q.Prime) (haq : A < q) (hqp : q < p) (hbound : p ≤ q+D) (ho : Odd p) :
    hasEarlier p := by
  have hqo := hq.odd_of_ne_two (by omega)
  have hd : Even (p-q) := by
    obtain ⟨u,hu⟩ := ho
    obtain ⟨v,hv⟩ := hqo
    exact ⟨u-v,by omega⟩
  obtain ⟨a,ha,hsmall,hpa,hpc⟩ := hgap (p-q) (by omega) hd
  exact ⟨a,q,a+(p-q),⟨ha,by omega,hpa,hpa.odd_of_ne_two (by omega)⟩,
    ⟨by omega,hqp,hq,hqo⟩,⟨by omega,by omega,hpc,hpc.odd_of_ne_two (by omega)⟩,by omega⟩

/-- The ordered prime anchors have gaps at most D and reach to the prescribed endpoint. -/
def anchorCheck (D A M : ℕ) (q : ℕ) : List ℕ → Bool
  | [] => decide (A < q ∧ q.Prime ∧ M ≤ q+D)
  | r :: rest => decide (A < q ∧ q.Prime ∧ q < r ∧ r ≤ q+D) && anchorCheck D A M r rest

theorem anchor_check_sound {D A M : ℕ} (hA : 2 ≤ A) (hd : gapWitnesses D A) (q : ℕ) (qs : List ℕ)
    (hc : anchorCheck D A M q qs = true) :
    ∀ p : ℕ, q < p → p ≤ M → Odd p → hasEarlier p := by
  induction qs generalizing q with
  | nil =>
    obtain ⟨ha,hq,hm⟩ := of_decide_eq_true hc
    exact fun p hqp hpm ho => near_anchor hA hd hq ha hqp (hpm.trans hm) ho
  | cons r rs ih =>
    have hsplit : (A < q ∧ q.Prime ∧ q < r ∧ r ≤ q+D) ∧ anchorCheck D A M r rs = true := by
      simpa [anchorCheck] using hc
    obtain ⟨⟨ha,hq,_,hrd⟩,ht⟩ := hsplit
    intro p hqp hpm ho
    by_cases hpr : p ≤ r
    · exact near_anchor hA hd hq ha hqp (hpr.trans hrd) ho
    · exact ih r ht p (by omega) hpm ho

def descendsOn (L R : ℕ) : Prop := ∀ p : ℕ, L < p → p ≤ R → Odd p → hasEarlier p

theorem join_descends {L M R : ℕ} (h₁ : descendsOn L M) (h₂ : descendsOn M R) :
    descendsOn L R := by
  intro p hL hR ho
  by_cases h : p ≤ M
  · exact h₁ p hL h ho
  · exact h₂ p (by omega) hR ho

end PrimeRelationDescent

/-! Small prime pairs covering every even gap up to 2048. -/

namespace PrimeRelationDescent

private def small : List ℕ := [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 600000 in
private theorem base_checked : initialCheck 83 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 600000 in
private theorem gaps_checked : differenceCheck 2048 79 small = true := by decide +kernel

theorem gapWitnesses_2048_79 : gapWitnesses 2048 79 :=
  difference_check_sound gaps_checked

theorem earlier_small_83 (p : ℕ) (hp : 7 ≤ p) (hm : p ≤ 83) (ho : Odd p) : hasEarlier p :=
  initial_check_sound base_checked p hp hm ho

end PrimeRelationDescent

/-! Every odd integer from 7 through 1,000,000 has a binary relation using only
strictly smaller odd primes. The 491 prime anchors have successive gaps
at most 2048. Each group below has its own kernel check. -/

namespace PrimeRelationDescent

set_option maxRecDepth 9000
set_option maxHeartbeats 600000

private theorem block00 : descendsOn 83 65449 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 83 [
    2131, 4177, 6221, 8269, 10313, 12347, 14389, 16433, 18481, 20521, 22567, 24611, 26647, 28687,
    30727, 32771, 34819, 36857, 38903, 40949, 42989, 45013, 47059, 49103, 51151, 53197, 55243,
    57287, 59333, 61381, 63421]
    (by decide +kernel)

private theorem block01 : descendsOn 65449 130729 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 65449 [
    67493, 69539, 71569, 73613, 75659, 77699, 79699, 81737, 83777, 85819, 87853, 89899, 91943,
    93983, 96017, 98057, 100103, 102149, 104183, 106219, 108263, 110311, 112349, 114377, 116423,
    118471, 120511, 122557, 124601, 126641, 128683]
    (by decide +kernel)

private theorem block02 : descendsOn 130729 195931 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 130729 [
    132763, 134807, 136849, 138893, 140939, 142981, 145021, 147047, 149087, 151121, 153151,
    155191, 157231, 159233, 161281, 163327, 165367, 167413, 169457, 171491, 173539, 175573,
    177601, 179633, 181669, 183713, 185753, 187793, 189823, 191861, 193891]
    (by decide +kernel)

private theorem block03 : descendsOn 195931 261127 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 195931 [
    197971, 200017, 202063, 204107, 206153, 208189, 210233, 212281, 214309, 216347, 218389,
    220421, 222461, 224501, 226549, 228593, 230611, 232643, 234683, 236729, 238759, 240797,
    242819, 244861, 246907, 248909, 250951, 252983, 255023, 257069, 259099]
    (by decide +kernel)

private theorem block04 : descendsOn 261127 326257 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 261127 [
    263171, 265207, 267233, 269281, 271289, 273323, 275371, 277411, 279451, 281431, 283463,
    285497, 287537, 289577, 291619, 293659, 295703, 297727, 299771, 301813, 303859, 305873,
    307919, 309937, 311981, 314021, 316067, 318107, 320153, 322193, 324239]
    (by decide +kernel)

private theorem block05 : descendsOn 326257 391441 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 326257 [
    328303, 330347, 332393, 334429, 336463, 338497, 340541, 342569, 344611, 346657, 348671,
    350719, 352757, 354799, 356831, 358879, 360907, 362953, 364997, 367033, 369079, 371099,
    373127, 375169, 377197, 379207, 381253, 383297, 385331, 387371, 389401]
    (by decide +kernel)

private theorem block06 : descendsOn 391441 456623 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 391441 [
    393487, 395533, 397567, 399613, 401651, 403687, 405731, 407747, 409781, 411823, 413869,
    415901, 417947, 419959, 421997, 424037, 426077, 428093, 430139, 432167, 434209, 436253,
    438301, 440347, 442367, 444403, 446447, 448451, 450493, 452539, 454579]
    (by decide +kernel)

private theorem block07 : descendsOn 456623 521903 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 456623 [
    458669, 460711, 462739, 464777, 466819, 468859, 470903, 472939, 474983, 477031, 479041,
    481087, 483127, 485171, 487219, 489263, 491299, 493333, 495377, 497423, 499459, 501503,
    503551, 505573, 507607, 509653, 511691, 513739, 515783, 517831, 519863]
    (by decide +kernel)

private theorem block08 : descendsOn 521903 586961 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 521903 [
    523949, 525983, 528013, 530051, 532099, 534137, 536149, 538163, 540203, 542251, 544279,
    546323, 548371, 550379, 552403, 554447, 556487, 558533, 560561, 562607, 564653, 566701,
    568723, 570743, 572791, 574817, 576791, 578839, 580871, 582899, 584923]
    (by decide +kernel)

private theorem block09 : descendsOn 586961 652087 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 586961 [
    588977, 591023, 593071, 595117, 597137, 599153, 601201, 603227, 605261, 607309, 609337,
    611333, 613381, 615427, 617473, 619511, 621541, 623563, 625609, 627643, 629689, 631733,
    633781, 635821, 637841, 639857, 641897, 643927, 645973, 648019, 650059]
    (by decide +kernel)

private theorem block10 : descendsOn 652087 717191 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 652087 [
    654127, 656171, 658219, 660251, 662287, 664331, 666353, 668347, 670379, 672379, 674419,
    676463, 678499, 680539, 682547, 684587, 686611, 688657, 690689, 692729, 694763, 696811,
    698849, 700897, 702937, 704983, 707029, 709057, 711097, 713129, 715171]
    (by decide +kernel)

private theorem block11 : descendsOn 717191 782393 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 717191 [
    719239, 721283, 723319, 725359, 727399, 729413, 731447, 733489, 735533, 737573, 739621,
    741667, 743711, 745757, 747781, 749809, 751853, 753859, 755903, 757951, 759973, 762017,
    764059, 766097, 768139, 770183, 772231, 774239, 776287, 778333, 780379]
    (by decide +kernel)

private theorem block12 : descendsOn 782393 847477 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 782393 [
    784423, 786469, 788497, 790529, 792563, 794593, 796633, 798667, 800711, 802759, 804803,
    806821, 808867, 810913, 812939, 814949, 816971, 819017, 821063, 823051, 825073, 827087,
    829123, 831167, 833201, 835249, 837293, 839327, 841369, 843397, 845441]
    (by decide +kernel)

private theorem block13 : descendsOn 847477 912799 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 847477 [
    849523, 851569, 853597, 855641, 857687, 859709, 861743, 863783, 865829, 867871, 869909,
    871957, 874001, 876041, 878089, 880133, 882179, 884227, 886271, 888319, 890333, 892357,
    894403, 896449, 898493, 900539, 902579, 904627, 906673, 908711, 910751]
    (by decide +kernel)

private theorem block14 : descendsOn 912799 977971 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 912799 [
    914843, 916879, 918913, 920957, 922993, 925039, 927083, 929129, 931169, 933217, 935261,
    937253, 939299, 941329, 943373, 945409, 947449, 949477, 951497, 953543, 955541, 957587,
    959627, 961663, 963709, 965749, 967787, 969821, 971863, 973901, 975943]
    (by decide +kernel)

private theorem block15 : descendsOn 977971 1000000 :=
  anchor_check_sound (by decide) gapWitnesses_2048_79 977971 [
    979987, 982021, 984059, 986101, 988147, 990181, 992219, 994249, 996293, 998329]
    (by decide +kernel)

private theorem interior : descendsOn 83 1000000 := join_descends block00 (join_descends block01 (join_descends block02 (join_descends block03 (join_descends block04 (join_descends block05 (join_descends block06 (join_descends block07 (join_descends block08 (join_descends block09 (join_descends block10 (join_descends block11 (join_descends block12 (join_descends block13 (join_descends block14 (block15)))))))))))))))

theorem earlier_relation_through_1000000 (p : ℕ) (hp : 7 ≤ p) (hM : p ≤ 1000000) (ho : Odd p) :
    hasEarlier p := by
  by_cases h : p ≤ 83
  · exact earlier_small_83 p hp h ho
  · exact interior p (by omega) hM ho

end PrimeRelationDescent

namespace PrimeRelationDescent

/-- Upper bound for a consecutive prime gap whose right endpoint does not exceed `X`. -/
def primeGapBoundThrough (D X : ℕ) : Prop :=
  ∀ q p : ℕ, q.Prime → p.Prime → q < p → (∀ r : ℕ, q < r → r < p → ¬ r.Prime) →
    p ≤ X → p ≤ q + D

/-- A bounded prime gap and witnesses for the possible even differences extend a
previously certified prefix. The anchor is a prime inside the certified prefix. -/
theorem earlier_prime_of_gap_bound {A D G M X : ℕ} (anchor : ℕ) (hprime : anchor.Prime)
    (ha : A < anchor) (ham : anchor ≤ M) (hA : 2 ≤ A) (hGD : G ≤ D)
    (hbase : ∀ p : ℕ, 7 ≤ p → p ≤ M → Odd p → hasEarlier p)
    (hd : gapWitnesses D A) (hrep : primeGapBoundThrough G X)
    (p : ℕ) (h7 : 7 ≤ p) (hp : p.Prime) (hX : p ≤ X) : hasEarlier p := by
  have hodd := hp.odd_of_ne_two (by omega)
  by_cases hM : p ≤ M
  · exact hbase p h7 hM hodd
  let S := Nat.primesLE (p - 1)
  have hs : anchor ∈ S := Nat.mem_primesLE.mpr ⟨by omega, hprime⟩
  let q := S.max' ⟨anchor, hs⟩
  have hq : q ∈ S := S.max'_mem _
  have hqa : anchor ≤ q := S.le_max' anchor hs
  obtain ⟨hqp, hqprime⟩ := Nat.mem_primesLE.mp hq
  have hgap : p ≤ q + G := by
    apply hrep q p hqprime hp (by omega) _ hX
    intro r hqr hrp hrprime
    have hr : r ∈ S := Nat.mem_primesLE.mpr ⟨by omega, hrprime⟩
    have := S.le_max' r hr
    change r ≤ q at this
    omega
  exact near_anchor hA hd hqprime (by omega) (by omega) (by omega) hodd

/-- The numerical hypothesis is Table 8 of Oliveira e Silva, Herzog and Pardi,
Math. Comp. 83 (2014), p. 2050. The small base and the difference witnesses
are kernel-checked above. -/
theorem earlier_prime_through_four_e18_of_reported_gap
    (hrep : primeGapBoundThrough 1476 (4 * 10^18))
    (p : ℕ) (h7 : 7 ≤ p) (hp : p.Prime) (hX : p ≤ 4 * 10^18) : hasEarlier p :=
  earlier_prime_of_gap_bound 83 (by decide) (by decide) (by decide) (by decide)
    (by decide) earlier_small_83 gapWitnesses_2048_79 hrep p h7 hp hX

end PrimeRelationDescent

namespace R20Prefix

private theorem descends_of_earlier {p : ℕ} (h : PrimeRelationDescent.hasEarlier p) : Descends p := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := h
  have hmem (q : ℕ) (hs : PrimeRelationDescent.earlierPrime p q) : q ∈ primesTo (p-1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs.1,by have := hs.2.1; omega⟩,hs.2.2⟩
  exact ⟨a,b,c,hmem _ ha,hmem _ hb,hmem _ hc,he⟩

/-- The exact rank in the frozen R20 problem for every cutoff from 5 through one million. -/
theorem rank_through_million : ∀ m : ℕ, 5 ≤ m → m ≤ 1000000 → RankAt m := by
  apply (through_iff 1000000).mpr
  intro p hp h7 hM
  exact descends_of_earlier (PrimeRelationDescent.earlier_relation_through_1000000
    p h7 hM (hp.odd_of_ne_two (by omega)))

/-- The same rank throughout the published range, conditional on the reported
maximum gap between consecutive primes with right endpoint at most 4 × 10¹⁸. -/
theorem rank_through_four_e18_of_reported_gap
    (hrep : PrimeRelationDescent.primeGapBoundThrough 1476 (4 * 10^18)) :
    ∀ m : ℕ, 5 ≤ m → m ≤ 4 * 10^18 → RankAt m := by
  apply (through_iff (4 * 10^18)).mpr
  intro p hp h7 hM
  exact descends_of_earlier
    (PrimeRelationDescent.earlier_prime_through_four_e18_of_reported_gap hrep p h7 hp hM)

end R20Prefix
