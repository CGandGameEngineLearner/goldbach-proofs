import Mathlib
import Conjectures.TriangleLogSaving.Gw05.WBlock
import Conjectures.TriangleLogSaving.Gw05.Cross

namespace GW5
open Finset

private theorem wFirst : 8000049 ∈ S ∪ T := by
  have hK : 8000049 ∈ K := mem_union.mpr (Or.inl Xlo)
  have hS : 8000049 ∈ S := mem_union.mpr (Or.inl hK)
  exact mem_union.mpr (Or.inl hS)

private theorem wSecond : 8016709 ∈ S ∪ T := by
  have hb : 8016709 ∈ shift X b := mem_image.mpr ⟨8000049, Xlo, rfl⟩
  have hT : 8016709 ∈ T := mem_union.mpr (Or.inr hb)
  exact mem_union.mpr (Or.inr hT)

private theorem wSkip {W : Finset ℕ} (hne : W.Nonempty) (hd : Disjoint W (S ∪ T))
    {x : ℕ} (hx : x ∈ S ∪ T) (hl : x ≤ W.min' hne) : x + 1 ≤ W.min' hne := by
  have hne' : x ≠ W.min' hne := by
    intro he
    rw [he] at hx
    exact Finset.disjoint_left.mp hd (W.min'_mem hne) hx
  omega

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wCert00 :
    clear 0 62000 1 49 = true ∧
    clear 50 62000 2 2469 = true ∧
    clear 2519 130000 2 10010 = true ∧
    clear 12529 130000 2 4180 = true ∧
    clear 16710 62000 2 4729 = true ∧
    clear 21439 130000 3 46720 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wRun00 {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068) (hd : Disjoint W (S ∪ T))
    (hl : 8000000 ≤ W.min' hne) : 8068159 ≤ W.min' hne := by
  obtain ⟨c0, c2, c3, c4, c6, c7⟩ := wCert00
  have t0 := clear_block hp hs hne he 0 62000 1 49 (by decide) (by decide) c0 hl
  have t1 := wSkip hne hd wFirst t0
  have t2 := clear_block hp hs hne he 50 62000 2 2469 (by decide) (by decide) c2 t1
  have t3 := clear_block hp hs hne he 2519 130000 2 10010 (by decide) (by decide) c3 t2
  have t4 := clear_block hp hs hne he 12529 130000 2 4180 (by decide) (by decide) c4 t3
  have t5 := wSkip hne hd wSecond t4
  have t6 := clear_block hp hs hne he 16710 62000 2 4729 (by decide) (by decide) c6 t5
  exact clear_block hp hs hne he 21439 130000 3 46720 (by decide) (by decide) c7 t6

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wCert01 :
    clear 68159 130000 3 39920 = true ∧
    clear 108079 130000 4 43890 = true ∧
    clear 151969 130000 4 60840 = true ∧
    clear 212809 130000 2 37870 = true ∧
    clear 250679 130000 3 23490 = true ∧
    clear 274169 130000 3 44660 = true ∧
    clear 318829 130000 3 30520 = true ∧
    clear 349349 130000 4 58140 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wRun01 {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068)
    (hl : 8068159 ≤ W.min' hne) : 8407489 ≤ W.min' hne := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := wCert01
  have t0 := clear_block hp hs hne he 68159 130000 3 39920 (by decide) (by decide) c0 hl
  have t1 := clear_block hp hs hne he 108079 130000 4 43890 (by decide) (by decide) c1 t0
  have t2 := clear_block hp hs hne he 151969 130000 4 60840 (by decide) (by decide) c2 t1
  have t3 := clear_block hp hs hne he 212809 130000 2 37870 (by decide) (by decide) c3 t2
  have t4 := clear_block hp hs hne he 250679 130000 3 23490 (by decide) (by decide) c4 t3
  have t5 := clear_block hp hs hne he 274169 130000 3 44660 (by decide) (by decide) c5 t4
  have t6 := clear_block hp hs hne he 318829 130000 3 30520 (by decide) (by decide) c6 t5
  exact clear_block hp hs hne he 349349 130000 4 58140 (by decide) (by decide) c7 t6

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wCert02 :
    clear 407489 130000 2 35540 = true ∧
    clear 443029 130000 3 43560 = true ∧
    clear 486589 130000 3 59280 = true ∧
    clear 545869 130000 3 55710 = true ∧
    clear 601579 130000 2 37030 = true ∧
    clear 638609 130000 3 55980 = true ∧
    clear 694589 130000 3 49520 = true ∧
    clear 744109 130000 3 41940 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wRun02 {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068)
    (hl : 8407489 ≤ W.min' hne) : 8786049 ≤ W.min' hne := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := wCert02
  have t0 := clear_block hp hs hne he 407489 130000 2 35540 (by decide) (by decide) c0 hl
  have t1 := clear_block hp hs hne he 443029 130000 3 43560 (by decide) (by decide) c1 t0
  have t2 := clear_block hp hs hne he 486589 130000 3 59280 (by decide) (by decide) c2 t1
  have t3 := clear_block hp hs hne he 545869 130000 3 55710 (by decide) (by decide) c3 t2
  have t4 := clear_block hp hs hne he 601579 130000 2 37030 (by decide) (by decide) c4 t3
  have t5 := clear_block hp hs hne he 638609 130000 3 55980 (by decide) (by decide) c5 t4
  have t6 := clear_block hp hs hne he 694589 130000 3 49520 (by decide) (by decide) c6 t5
  exact clear_block hp hs hne he 744109 130000 3 41940 (by decide) (by decide) c7 t6

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wCert03 :
    clear 786049 130000 3 39120 = true ∧
    clear 825169 130000 2 29260 = true ∧
    clear 854429 130000 4 35850 = true ∧
    clear 890279 130000 2 31460 = true ∧
    clear 921739 130000 3 40200 = true ∧
    clear 961939 130000 3 49780 = true ∧
    clear 1011719 130000 3 38220 = true ∧
    clear 1049939 130000 3 35600 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wRun03 {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068)
    (hl : 8786049 ≤ W.min' hne) : 9085539 ≤ W.min' hne := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := wCert03
  have t0 := clear_block hp hs hne he 786049 130000 3 39120 (by decide) (by decide) c0 hl
  have t1 := clear_block hp hs hne he 825169 130000 2 29260 (by decide) (by decide) c1 t0
  have t2 := clear_block hp hs hne he 854429 130000 4 35850 (by decide) (by decide) c2 t1
  have t3 := clear_block hp hs hne he 890279 130000 2 31460 (by decide) (by decide) c3 t2
  have t4 := clear_block hp hs hne he 921739 130000 3 40200 (by decide) (by decide) c4 t3
  have t5 := clear_block hp hs hne he 961939 130000 3 49780 (by decide) (by decide) c5 t4
  have t6 := clear_block hp hs hne he 1011719 130000 3 38220 (by decide) (by decide) c6 t5
  exact clear_block hp hs hne he 1049939 130000 3 35600 (by decide) (by decide) c7 t6

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wCert04 :
    clear 1085539 130000 3 38170 = true ∧
    clear 1123709 130000 3 40250 = true ∧
    clear 1163959 130000 3 50830 = true ∧
    clear 1214789 130000 3 34970 = true ∧
    clear 1249759 130000 3 44130 = true ∧
    clear 1293889 130000 3 44650 = true ∧
    clear 1338539 130000 3 33650 = true ∧
    clear 1372189 130000 3 36090 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wRun04 {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068)
    (hl : 9085539 ≤ W.min' hne) : 9408279 ≤ W.min' hne := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := wCert04
  have t0 := clear_block hp hs hne he 1085539 130000 3 38170 (by decide) (by decide) c0 hl
  have t1 := clear_block hp hs hne he 1123709 130000 3 40250 (by decide) (by decide) c1 t0
  have t2 := clear_block hp hs hne he 1163959 130000 3 50830 (by decide) (by decide) c2 t1
  have t3 := clear_block hp hs hne he 1214789 130000 3 34970 (by decide) (by decide) c3 t2
  have t4 := clear_block hp hs hne he 1249759 130000 3 44130 (by decide) (by decide) c4 t3
  have t5 := clear_block hp hs hne he 1293889 130000 3 44650 (by decide) (by decide) c5 t4
  have t6 := clear_block hp hs hne he 1338539 130000 3 33650 (by decide) (by decide) c6 t5
  exact clear_block hp hs hne he 1372189 130000 3 36090 (by decide) (by decide) c7 t6

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wCert05 :
    clear 1408279 130000 2 23200 = true ∧
    clear 1431479 130000 4 30690 = true ∧
    clear 1462169 130000 2 9350 = true ∧
    clear 1471519 220000 4 133590 = true ∧
    clear 1605109 130000 3 29320 = true ∧
    clear 1634429 220000 4 134030 = true ∧
    clear 1768459 130000 4 49450 = true ∧
    clear 1817909 130000 3 32120 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wRun05 {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068)
    (hl : 9408279 ≤ W.min' hne) : 9850029 ≤ W.min' hne := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := wCert05
  have t0 := clear_block hp hs hne he 1408279 130000 2 23200 (by decide) (by decide) c0 hl
  have t1 := clear_block hp hs hne he 1431479 130000 4 30690 (by decide) (by decide) c1 t0
  have t2 := clear_block hp hs hne he 1462169 130000 2 9350 (by decide) (by decide) c2 t1
  have t3 := clear_block hp hs hne he 1471519 220000 4 133590 (by decide) (by decide) c3 t2
  have t4 := clear_block hp hs hne he 1605109 130000 3 29320 (by decide) (by decide) c4 t3
  have t5 := clear_block hp hs hne he 1634429 220000 4 134030 (by decide) (by decide) c5 t4
  have t6 := clear_block hp hs hne he 1768459 130000 4 49450 (by decide) (by decide) c6 t5
  exact clear_block hp hs hne he 1817909 130000 3 32120 (by decide) (by decide) c7 t6

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wCert06 :
    clear 1850029 130000 2 20730 = true ∧
    clear 1870759 130000 3 42130 = true ∧
    clear 1912889 130000 3 38790 = true ∧
    clear 1951679 130000 2 32820 = true ∧
    clear 1984499 130000 2 40110 = true ∧
    clear 2024609 130000 3 34250 = true ∧
    clear 2058859 130000 2 35700 = true ∧
    clear 2094559 130000 3 49660 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wRun06 {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068)
    (hl : 9850029 ≤ W.min' hne) : 10144219 ≤ W.min' hne := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := wCert06
  have t0 := clear_block hp hs hne he 1850029 130000 2 20730 (by decide) (by decide) c0 hl
  have t1 := clear_block hp hs hne he 1870759 130000 3 42130 (by decide) (by decide) c1 t0
  have t2 := clear_block hp hs hne he 1912889 130000 3 38790 (by decide) (by decide) c2 t1
  have t3 := clear_block hp hs hne he 1951679 130000 2 32820 (by decide) (by decide) c3 t2
  have t4 := clear_block hp hs hne he 1984499 130000 2 40110 (by decide) (by decide) c4 t3
  have t5 := clear_block hp hs hne he 2024609 130000 3 34250 (by decide) (by decide) c5 t4
  have t6 := clear_block hp hs hne he 2058859 130000 2 35700 (by decide) (by decide) c6 t5
  exact clear_block hp hs hne he 2094559 130000 3 49660 (by decide) (by decide) c7 t6

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wCert07 :
    clear 2144219 130000 2 39450 = true ∧
    clear 2183669 130000 2 34580 = true ∧
    clear 2218249 130000 2 32890 = true ∧
    clear 2251139 130000 3 47850 = true ∧
    clear 2298989 130000 2 25080 = true ∧
    clear 2324069 130000 2 35490 = true ∧
    clear 2359559 130000 3 24300 = true ∧
    clear 2383859 130000 3 41480 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wRun07 {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068)
    (hl : 10144219 ≤ W.min' hne) : 10425339 ≤ W.min' hne := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := wCert07
  have t0 := clear_block hp hs hne he 2144219 130000 2 39450 (by decide) (by decide) c0 hl
  have t1 := clear_block hp hs hne he 2183669 130000 2 34580 (by decide) (by decide) c1 t0
  have t2 := clear_block hp hs hne he 2218249 130000 2 32890 (by decide) (by decide) c2 t1
  have t3 := clear_block hp hs hne he 2251139 130000 3 47850 (by decide) (by decide) c3 t2
  have t4 := clear_block hp hs hne he 2298989 130000 2 25080 (by decide) (by decide) c4 t3
  have t5 := clear_block hp hs hne he 2324069 130000 2 35490 (by decide) (by decide) c5 t4
  have t6 := clear_block hp hs hne he 2359559 130000 3 24300 (by decide) (by decide) c6 t5
  exact clear_block hp hs hne he 2383859 130000 3 41480 (by decide) (by decide) c7 t6

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wCert08 :
    clear 2425339 130000 3 50370 = true ∧
    clear 2475709 130000 3 48750 = true ∧
    clear 2524459 130000 3 48540 = true ∧
    clear 2572999 130000 3 45840 = true ∧
    clear 2618839 130000 3 47400 = true ∧
    clear 2666239 130000 3 40810 = true ∧
    clear 2707049 130000 4 37950 = true ∧
    clear 2744999 130000 3 33870 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wRun08 {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068)
    (hl : 10425339 ≤ W.min' hne) : 10778869 ≤ W.min' hne := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := wCert08
  have t0 := clear_block hp hs hne he 2425339 130000 3 50370 (by decide) (by decide) c0 hl
  have t1 := clear_block hp hs hne he 2475709 130000 3 48750 (by decide) (by decide) c1 t0
  have t2 := clear_block hp hs hne he 2524459 130000 3 48540 (by decide) (by decide) c2 t1
  have t3 := clear_block hp hs hne he 2572999 130000 3 45840 (by decide) (by decide) c3 t2
  have t4 := clear_block hp hs hne he 2618839 130000 3 47400 (by decide) (by decide) c4 t3
  have t5 := clear_block hp hs hne he 2666239 130000 3 40810 (by decide) (by decide) c5 t4
  have t6 := clear_block hp hs hne he 2707049 130000 4 37950 (by decide) (by decide) c6 t5
  exact clear_block hp hs hne he 2744999 130000 3 33870 (by decide) (by decide) c7 t6

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wCert09 :
    clear 2778869 130000 4 44660 = true ∧
    clear 2823529 130000 4 45220 = true ∧
    clear 2868749 130000 3 33110 = true ∧
    clear 2901859 130000 3 39310 = true ∧
    clear 2941169 220000 4 129030 = true ∧
    clear 3070199 130000 3 48020 = true ∧
    clear 3118219 130000 3 31360 = true ∧
    clear 3149579 130000 3 47180 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wRun09 {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068)
    (hl : 10778869 ≤ W.min' hne) : 11196759 ≤ W.min' hne := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := wCert09
  have t0 := clear_block hp hs hne he 2778869 130000 4 44660 (by decide) (by decide) c0 hl
  have t1 := clear_block hp hs hne he 2823529 130000 4 45220 (by decide) (by decide) c1 t0
  have t2 := clear_block hp hs hne he 2868749 130000 3 33110 (by decide) (by decide) c2 t1
  have t3 := clear_block hp hs hne he 2901859 130000 3 39310 (by decide) (by decide) c3 t2
  have t4 := clear_block hp hs hne he 2941169 220000 4 129030 (by decide) (by decide) c4 t3
  have t5 := clear_block hp hs hne he 3070199 130000 3 48020 (by decide) (by decide) c5 t4
  have t6 := clear_block hp hs hne he 3118219 130000 3 31360 (by decide) (by decide) c6 t5
  exact clear_block hp hs hne he 3149579 130000 3 47180 (by decide) (by decide) c7 t6

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wCert10 :
    clear 3196759 130000 5 44710 = true ∧
    clear 3241469 130000 3 48900 = true ∧
    clear 3290369 130000 2 30080 = true ∧
    clear 3320449 130000 3 34320 = true ∧
    clear 3354769 130000 3 38560 = true ∧
    clear 3393329 130000 3 38280 = true ∧
    clear 3431609 130000 4 53040 = true ∧
    clear 3484649 130000 2 35670 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wRun10 {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068)
    (hl : 11196759 ≤ W.min' hne) : 11520319 ≤ W.min' hne := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := wCert10
  have t0 := clear_block hp hs hne he 3196759 130000 5 44710 (by decide) (by decide) c0 hl
  have t1 := clear_block hp hs hne he 3241469 130000 3 48900 (by decide) (by decide) c1 t0
  have t2 := clear_block hp hs hne he 3290369 130000 2 30080 (by decide) (by decide) c2 t1
  have t3 := clear_block hp hs hne he 3320449 130000 3 34320 (by decide) (by decide) c3 t2
  have t4 := clear_block hp hs hne he 3354769 130000 3 38560 (by decide) (by decide) c4 t3
  have t5 := clear_block hp hs hne he 3393329 130000 3 38280 (by decide) (by decide) c5 t4
  have t6 := clear_block hp hs hne he 3431609 130000 4 53040 (by decide) (by decide) c6 t5
  exact clear_block hp hs hne he 3484649 130000 2 35670 (by decide) (by decide) c7 t6

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wCert11 :
    clear 3520319 130000 2 14960 = true ∧
    clear 3535279 130000 4 46920 = true ∧
    clear 3582199 130000 3 47310 = true ∧
    clear 3629509 130000 3 49290 = true ∧
    clear 3678799 130000 2 27150 = true ∧
    clear 3705949 130000 3 39270 = true ∧
    clear 3745219 130000 3 45700 = true ∧
    clear 3790919 130000 4 54530 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wRun11 {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068)
    (hl : 11520319 ≤ W.min' hne) : 11845449 ≤ W.min' hne := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := wCert11
  have t0 := clear_block hp hs hne he 3520319 130000 2 14960 (by decide) (by decide) c0 hl
  have t1 := clear_block hp hs hne he 3535279 130000 4 46920 (by decide) (by decide) c1 t0
  have t2 := clear_block hp hs hne he 3582199 130000 3 47310 (by decide) (by decide) c2 t1
  have t3 := clear_block hp hs hne he 3629509 130000 3 49290 (by decide) (by decide) c3 t2
  have t4 := clear_block hp hs hne he 3678799 130000 2 27150 (by decide) (by decide) c4 t3
  have t5 := clear_block hp hs hne he 3705949 130000 3 39270 (by decide) (by decide) c5 t4
  have t6 := clear_block hp hs hne he 3745219 130000 3 45700 (by decide) (by decide) c6 t5
  exact clear_block hp hs hne he 3790919 130000 4 54530 (by decide) (by decide) c7 t6

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wCert12 :
    clear 3845449 130000 3 54480 = true ∧
    clear 3899929 130000 3 52140 = true ∧
    clear 3952069 130000 3 130001 = true := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem wRun12 {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068)
    (hl : 11845449 ≤ W.min' hne) : 12082070 ≤ W.min' hne := by
  obtain ⟨c0, c1, c2⟩ := wCert12
  have t0 := clear_block hp hs hne he 3845449 130000 3 54480 (by decide) (by decide) c0 hl
  have t1 := clear_block hp hs hne he 3899929 130000 3 52140 (by decide) (by decide) c1 t0
  exact clear_block hp hs hne he 3952069 130000 3 130001 (by decide) (by decide) c2 t1

theorem noW : ∀ W : Finset ℕ, W ⊆ U → W.Nonempty → Disjoint W (S ∪ T) →
    ∃ d ∈ Finset.Icc 1 n, R (S ∪ W) d ≠ R (T ∪ W) d := by
  intro W hs hne hd
  by_contra hn
  have heq : ∀ d ∈ Finset.Icc 1 n, R (S ∪ W) d = R (T ∪ W) d := by
    intro d hd'
    by_contra hneq
    exact hn ⟨d, hd', hneq⟩
  obtain ⟨hp, he⟩ := cross hs hne hd heq
  have hl : 8000000 ≤ W.min' hne := by
    have hi : W.min' hne ∈ I := (mem_filter.mp (hs (W.min'_mem hne))).1
    have hl' : n ≤ 4 * W.min' hne := (mem_filter.mp hi).2.1
    unfold n at hl'
    omega
  have h00 := wRun00 hp hs hne he hd hl
  have h01 := wRun01 hp hs hne he h00
  have h02 := wRun02 hp hs hne he h01
  have h03 := wRun03 hp hs hne he h02
  have h04 := wRun04 hp hs hne he h03
  have h05 := wRun05 hp hs hne he h04
  have h06 := wRun06 hp hs hne he h05
  have h07 := wRun07 hp hs hne he h06
  have h08 := wRun08 hp hs hne he h07
  have h09 := wRun09 hp hs hne he h08
  have h10 := wRun10 hp hs hne he h09
  have h11 := wRun11 hp hs hne he h10
  have h12 := wRun12 hp hs hne he h11
  have hle := W.min'_le _ (W.max'_mem hne)
  omega

end GW5
