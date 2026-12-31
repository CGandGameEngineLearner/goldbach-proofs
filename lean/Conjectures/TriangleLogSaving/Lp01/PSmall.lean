import Conjectures.TriangleLogSaving.Lp01.PCoreEdge

namespace LP01
open Finset

private def smallDivs : List ℕ := [
  3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,
  59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,
  131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,
  211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,
  293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,
  389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,
  479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,
  587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,
  673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,
  773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,
  881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,
  991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,
  1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,
  1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,
  1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,
  1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,
  1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,
  1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,
  1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,
  1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,
  1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,
  2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,
  2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,
  2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,
  2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,
  2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,
  2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,
  2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,
  2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,
  3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,
  3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,
  3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,
  3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,
  3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,
  3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,
  3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,
  3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,
  4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,
  4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,
  4273,4283,4289,4297,4327,4337,4339,4349,4357]

set_option maxRecDepth 3000 in
private theorem lowProd_eq : lowProd = smallDivs.prod := by decide +kernel

set_option maxRecDepth 3000 in
private theorem smallDivs_mem :
    smallDivs.all (fun d => Nat.blt 0 d && Nat.ble d 4357) = true := by decide +kernel

private theorem cp_list {x : ℕ} {l : List ℕ} (h : ∀ d ∈ l, x.Coprime d) :
    x.Coprime l.prod := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.prod_cons]
    exact (h y List.mem_cons_self).mul_right (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

private theorem entry_good {j i : ℕ} (hj : j ∈ A) (hi : i < 3) : admissible (entry j i) :=
  (mem_filter.mp hj).2 _ (mem_image_of_mem _ (mem_range.mpr hi))

private theorem min_large {x : ℕ} (h : admissible x) : 4357 < x.minFac := by
  have hb : 4357^3 ≤ N := by decide
  by_contra! H
  exact (hb.trans_lt h.2.2.2.1).not_ge (Nat.pow_le_pow_left H _)

private theorem row_large {x : ℕ} (h : admissible x) : (rowProd x).Coprime lowProd := by
  rw [lowProd_eq]
  apply cp_list
  intro d hd
  have hs := Bool.and_eq_true_iff.mp (List.all_eq_true.mp smallDivs_mem d hd)
  have hd0 := (Nat.blt_eq.mp hs.1).ne'
  have hdt := Nat.ble_eq.mp hs.2
  apply Nat.Coprime.mul_left
  · exact Nat.coprime_of_lt_minFac hd0 (lt_of_le_of_lt hdt (min_large h))
  · apply Nat.coprime_of_lt_minFac hd0
    rw [show Nat.sub 82990547640 x = N-x from rfl, h.2.2.1.minFac_eq]
    have hh := h.2.1
    unfold N at *
    omega

theorem ok_of_mem {j : ℕ} (hj : j ∈ A) : okLow j = true := by
  rw [okLow,Nat.beq_eq]
  have eq : testProd j = rowProd (entry j 0) * rowProd (entry j 1) * rowProd (entry j 2) := by
    change rowProd (20747636911 + 2*j) * rowProd (20747636911 + 2*j + 6973568802) *
      rowProd (20747636911 + 2*j + 13947137604) = _
    have h₁ : entry j 1 = 20747636911 + 2*j + 6973568802 := by
      change 20747636911 + 2*(j+3486784401) = _
      omega
    have h₂ : entry j 2 = 20747636911 + 2*j + 13947137604 := by
      change 20747636911 + 2*(j+6973568802) = _
      omega
    rw [h₁,h₂]
    rfl
  rw [eq]
  exact ((row_large (entry_good (i:=0) hj (by decide))).mul_left
    (row_large (entry_good (i:=1) hj (by decide)))).mul_left
    (row_large (entry_good (i:=2) hj (by decide)))

theorem edge_mod_five {j : ℕ} (hj : j ∈ A) : j % 5 = 3 ∨ j % 5 = 4 := by
  have h (i : ℕ) (hi : i < 3) : entry j i % 5 ≠ 0 := by
    intro e
    have ho : 5 < (entry j i).minFac :=
      lt_trans (by decide : 5 < 4357) (min_large (entry_good hj hi))
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 5)
      (Nat.dvd_of_mod_eq_zero e) (dvd_refl _) (Nat.coprime_of_lt_minFac (by decide) ho)
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  change (20747636911 + 2*j) % 5 ≠ 0 at h₀
  change (20747636911 + 2*(j+3486784401)) % 5 ≠ 0 at h₁
  change (20747636911 + 2*(j+6973568802)) % 5 ≠ 0 at h₂
  have hh : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
  rcases hh with e | e | e | e
  · exfalso
    apply h₂
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod j, e]
  · exfalso
    apply h₁
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod j, e]
  · exfalso
    apply h₀
    rw [Nat.add_mod, Nat.mul_mod, e]
  · exact e

theorem max_bound {j : ℕ} (hj : j ∈ A) : j ≤ 3400249652 := by
  have h := (entry_good (i:=2) hj (by decide)).2.1
  change 2*(20747636911 + 2*(j+6973568802)) < 82990547640 at h
  omega

end LP01
