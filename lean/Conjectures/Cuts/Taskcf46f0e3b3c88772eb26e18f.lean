import Mathlib
namespace FiniteLogWindow
private def Covered (l u : ℕ) := ∀ x : ℕ, l ≤ x → x < u →
  ∃ p : ℕ, p.Prime ∧ Odd p ∧ x < 2*p ∧ 2*p ≤ x+9000
private theorem segment (l p : ℕ) (hp : p.Prime) (ho : Odd p) (h : 2*p ≤ l+9000) : Covered l (2*p) := by
  intro x hl hu
  exact ⟨p,hp,ho,hu,by omega⟩
private theorem merge {l m u : ℕ} (h1 : Covered l m) (h2 : Covered m u) : Covered l u := by
  intro x hl hu
  by_cases h : x < m
  · exact h1 x hl h
  · exact h2 x (by omega) hu
private theorem b16384 : Covered 16384 25378 := segment 16384 12689 (by norm_num) (by decide) (by decide)
private theorem b25378 : Covered 25378 34378 := segment 25378 17189 (by norm_num) (by decide) (by decide)
private theorem b34378 : Covered 34378 43366 := segment 34378 21683 (by norm_num) (by decide) (by decide)
private theorem b43366 : Covered 43366 52366 := segment 43366 26183 (by norm_num) (by decide) (by decide)
private theorem b52366 : Covered 52366 61354 := segment 52366 30677 (by norm_num) (by decide) (by decide)
private theorem b61354 : Covered 61354 70342 := segment 61354 35171 (by norm_num) (by decide) (by decide)
private theorem b70342 : Covered 70342 79342 := segment 70342 39671 (by norm_num) (by decide) (by decide)
private theorem b79342 : Covered 79342 88342 := segment 79342 44171 (by norm_num) (by decide) (by decide)
private theorem b88342 : Covered 88342 97322 := segment 88342 48661 (by norm_num) (by decide) (by decide)
private theorem b97322 : Covered 97322 106322 := segment 97322 53161 (by norm_num) (by decide) (by decide)
private theorem b106322 : Covered 106322 115306 := segment 106322 57653 (by norm_num) (by decide) (by decide)
private theorem b115306 : Covered 115306 124286 := segment 115306 62143 (by norm_num) (by decide) (by decide)
private theorem b124286 : Covered 124286 133286 := segment 124286 66643 (by norm_num) (by decide) (by decide)
private theorem b133286 : Covered 133286 142286 := segment 133286 71143 (by norm_num) (by decide) (by decide)
private theorem b142286 : Covered 142286 151282 := segment 142286 75641 (by norm_num) (by decide) (by decide)
private theorem b151282 : Covered 151282 160282 := segment 151282 80141 (by norm_num) (by decide) (by decide)
private theorem b160282 : Covered 160282 169262 := segment 160282 84631 (by norm_num) (by decide) (by decide)
private theorem b169262 : Covered 169262 178246 := segment 169262 89123 (by norm_num) (by decide) (by decide)
private theorem b178246 : Covered 178246 187214 := segment 178246 93607 (by norm_num) (by decide) (by decide)
private theorem b187214 : Covered 187214 196202 := segment 187214 98101 (by norm_num) (by decide) (by decide)
private theorem b196202 : Covered 196202 205186 := segment 196202 102593 (by norm_num) (by decide) (by decide)
private theorem b205186 : Covered 205186 214178 := segment 205186 107089 (by norm_num) (by decide) (by decide)
private theorem b214178 : Covered 214178 223162 := segment 214178 111581 (by norm_num) (by decide) (by decide)
private theorem b223162 : Covered 223162 232094 := segment 223162 116047 (by norm_num) (by decide) (by decide)
private theorem b232094 : Covered 232094 241078 := segment 232094 120539 (by norm_num) (by decide) (by decide)
private theorem b241078 : Covered 241078 250058 := segment 241078 125029 (by norm_num) (by decide) (by decide)
private theorem b250058 : Covered 250058 259058 := segment 250058 129529 (by norm_num) (by decide) (by decide)
private theorem b259058 : Covered 259058 267998 := segment 259058 133999 (by norm_num) (by decide) (by decide)
private theorem b267998 : Covered 267998 276994 := segment 267998 138497 (by norm_num) (by decide) (by decide)
private theorem b276994 : Covered 276994 285986 := segment 276994 142993 (by norm_num) (by decide) (by decide)
private theorem b285986 : Covered 285986 294974 := segment 285986 147487 (by norm_num) (by decide) (by decide)
private theorem b294974 : Covered 294974 303938 := segment 294974 151969 (by norm_num) (by decide) (by decide)
private theorem b303938 : Covered 303938 312934 := segment 303938 156467 (by norm_num) (by decide) (by decide)
private theorem b312934 : Covered 312934 321934 := segment 312934 160967 (by norm_num) (by decide) (by decide)
private theorem b321934 : Covered 321934 330926 := segment 321934 165463 (by norm_num) (by decide) (by decide)
private theorem b330926 : Covered 330926 339914 := segment 330926 169957 (by norm_num) (by decide) (by decide)
private theorem b339914 : Covered 339914 348914 := segment 339914 174457 (by norm_num) (by decide) (by decide)
private theorem b348914 : Covered 348914 357902 := segment 348914 178951 (by norm_num) (by decide) (by decide)
private theorem b357902 : Covered 357902 366902 := segment 357902 183451 (by norm_num) (by decide) (by decide)
private theorem b366902 : Covered 366902 375902 := segment 366902 187951 (by norm_num) (by decide) (by decide)
private theorem b375902 : Covered 375902 384862 := segment 375902 192431 (by norm_num) (by decide) (by decide)
private theorem b384862 : Covered 384862 393854 := segment 384862 196927 (by norm_num) (by decide) (by decide)
private theorem b393854 : Covered 393854 402826 := segment 393854 201413 (by norm_num) (by decide) (by decide)
private theorem b402826 : Covered 402826 411826 := segment 402826 205913 (by norm_num) (by decide) (by decide)
private theorem b411826 : Covered 411826 420814 := segment 411826 210407 (by norm_num) (by decide) (by decide)
private theorem b420814 : Covered 420814 429782 := segment 420814 214891 (by norm_num) (by decide) (by decide)
private theorem b429782 : Covered 429782 438778 := segment 429782 219389 (by norm_num) (by decide) (by decide)
private theorem b438778 : Covered 438778 447698 := segment 438778 223849 (by norm_num) (by decide) (by decide)
private theorem b447698 : Covered 447698 456682 := segment 447698 228341 (by norm_num) (by decide) (by decide)
private theorem b456682 : Covered 456682 465646 := segment 456682 232823 (by norm_num) (by decide) (by decide)
private theorem b465646 : Covered 465646 474638 := segment 465646 237319 (by norm_num) (by decide) (by decide)
private theorem b474638 : Covered 474638 483634 := segment 474638 241817 (by norm_num) (by decide) (by decide)
private theorem b483634 : Covered 483634 492634 := segment 483634 246317 (by norm_num) (by decide) (by decide)
private theorem b492634 : Covered 492634 501626 := segment 492634 250813 (by norm_num) (by decide) (by decide)
private theorem b501626 : Covered 501626 510626 := segment 501626 255313 (by norm_num) (by decide) (by decide)
private theorem b510626 : Covered 510626 519626 := segment 510626 259813 (by norm_num) (by decide) (by decide)
private theorem b519626 : Covered 519626 528602 := segment 519626 264301 (by norm_num) (by decide) (by decide)
private theorem b528602 : Covered 528602 537578 := segment 528602 268789 (by norm_num) (by decide) (by decide)
private theorem b537578 : Covered 537578 546578 := segment 537578 273289 (by norm_num) (by decide) (by decide)
private theorem b546578 : Covered 546578 555578 := segment 546578 277789 (by norm_num) (by decide) (by decide)
private theorem b555578 : Covered 555578 564574 := segment 555578 282287 (by norm_num) (by decide) (by decide)
private theorem b564574 : Covered 564574 573554 := segment 564574 286777 (by norm_num) (by decide) (by decide)
private theorem b573554 : Covered 573554 582542 := segment 573554 291271 (by norm_num) (by decide) (by decide)
private theorem b582542 : Covered 582542 591538 := segment 582542 295769 (by norm_num) (by decide) (by decide)
private theorem b591538 : Covered 591538 600494 := segment 591538 300247 (by norm_num) (by decide) (by decide)
private theorem b600494 : Covered 600494 609478 := segment 600494 304739 (by norm_num) (by decide) (by decide)
private theorem b609478 : Covered 609478 618446 := segment 609478 309223 (by norm_num) (by decide) (by decide)
private theorem b618446 : Covered 618446 627442 := segment 618446 313721 (by norm_num) (by decide) (by decide)
private theorem b627442 : Covered 627442 636422 := segment 627442 318211 (by norm_num) (by decide) (by decide)
private theorem b636422 : Covered 636422 645418 := segment 636422 322709 (by norm_num) (by decide) (by decide)
private theorem b645418 : Covered 645418 654418 := segment 645418 327209 (by norm_num) (by decide) (by decide)
private theorem b654418 : Covered 654418 663394 := segment 654418 331697 (by norm_num) (by decide) (by decide)
private theorem b663394 : Covered 663394 672362 := segment 663394 336181 (by norm_num) (by decide) (by decide)
private theorem b672362 : Covered 672362 681322 := segment 672362 340661 (by norm_num) (by decide) (by decide)
private theorem b681322 : Covered 681322 690286 := segment 681322 345143 (by norm_num) (by decide) (by decide)
private theorem b690286 : Covered 690286 699274 := segment 690286 349637 (by norm_num) (by decide) (by decide)
private theorem b699274 : Covered 699274 708242 := segment 699274 354121 (by norm_num) (by decide) (by decide)
private theorem b708242 : Covered 708242 717226 := segment 708242 358613 (by norm_num) (by decide) (by decide)
private theorem b717226 : Covered 717226 726134 := segment 717226 363067 (by norm_num) (by decide) (by decide)
private theorem b726134 : Covered 726134 735122 := segment 726134 367561 (by norm_num) (by decide) (by decide)
private theorem b735122 : Covered 735122 744122 := segment 735122 372061 (by norm_num) (by decide) (by decide)
private theorem b744122 : Covered 744122 753094 := segment 744122 376547 (by norm_num) (by decide) (by decide)
private theorem b753094 : Covered 753094 762094 := segment 753094 381047 (by norm_num) (by decide) (by decide)
private theorem b762094 : Covered 762094 771074 := segment 762094 385537 (by norm_num) (by decide) (by decide)
private theorem b771074 : Covered 771074 780002 := segment 771074 390001 (by norm_num) (by decide) (by decide)
private theorem b780002 : Covered 780002 789002 := segment 780002 394501 (by norm_num) (by decide) (by decide)
private theorem b789002 : Covered 789002 797978 := segment 789002 398989 (by norm_num) (by decide) (by decide)
private theorem b797978 : Covered 797978 806966 := segment 797978 403483 (by norm_num) (by decide) (by decide)
private theorem b806966 : Covered 806966 815954 := segment 806966 407977 (by norm_num) (by decide) (by decide)
private theorem b815954 : Covered 815954 824926 := segment 815954 412463 (by norm_num) (by decide) (by decide)
private theorem b824926 : Covered 824926 833926 := segment 824926 416963 (by norm_num) (by decide) (by decide)
private theorem b833926 : Covered 833926 842918 := segment 833926 421459 (by norm_num) (by decide) (by decide)
private theorem b842918 : Covered 842918 851918 := segment 842918 425959 (by norm_num) (by decide) (by decide)
private theorem b851918 : Covered 851918 860906 := segment 851918 430453 (by norm_num) (by decide) (by decide)
private theorem b860906 : Covered 860906 869894 := segment 860906 434947 (by norm_num) (by decide) (by decide)
private theorem b869894 : Covered 869894 878882 := segment 869894 439441 (by norm_num) (by decide) (by decide)
private theorem b878882 : Covered 878882 887882 := segment 878882 443941 (by norm_num) (by decide) (by decide)
private theorem b887882 : Covered 887882 896842 := segment 887882 448421 (by norm_num) (by decide) (by decide)
private theorem b896842 : Covered 896842 905746 := segment 896842 452873 (by norm_num) (by decide) (by decide)
private theorem b905746 : Covered 905746 914734 := segment 905746 457367 (by norm_num) (by decide) (by decide)
private theorem b914734 : Covered 914734 923722 := segment 914734 461861 (by norm_num) (by decide) (by decide)
private theorem b923722 : Covered 923722 932714 := segment 923722 466357 (by norm_num) (by decide) (by decide)
private theorem b932714 : Covered 932714 941674 := segment 932714 470837 (by norm_num) (by decide) (by decide)
private theorem b941674 : Covered 941674 950666 := segment 941674 475333 (by norm_num) (by decide) (by decide)
private theorem b950666 : Covered 950666 959666 := segment 950666 479833 (by norm_num) (by decide) (by decide)
private theorem b959666 : Covered 959666 968654 := segment 959666 484327 (by norm_num) (by decide) (by decide)
private theorem b968654 : Covered 968654 977654 := segment 968654 488827 (by norm_num) (by decide) (by decide)
private theorem b977654 : Covered 977654 986626 := segment 977654 493313 (by norm_num) (by decide) (by decide)
private theorem b986626 : Covered 986626 995626 := segment 986626 497813 (by norm_num) (by decide) (by decide)
private theorem b995626 : Covered 995626 1004602 := segment 995626 502301 (by norm_num) (by decide) (by decide)
private theorem m16384_34378 : Covered 16384 34378 := @merge 16384 25378 34378 b16384 b25378
private theorem m34378_52366 : Covered 34378 52366 := @merge 34378 43366 52366 b34378 b43366
private theorem m52366_70342 : Covered 52366 70342 := @merge 52366 61354 70342 b52366 b61354
private theorem m70342_88342 : Covered 70342 88342 := @merge 70342 79342 88342 b70342 b79342
private theorem m88342_106322 : Covered 88342 106322 := @merge 88342 97322 106322 b88342 b97322
private theorem m106322_124286 : Covered 106322 124286 := @merge 106322 115306 124286 b106322 b115306
private theorem m124286_142286 : Covered 124286 142286 := @merge 124286 133286 142286 b124286 b133286
private theorem m142286_160282 : Covered 142286 160282 := @merge 142286 151282 160282 b142286 b151282
private theorem m160282_178246 : Covered 160282 178246 := @merge 160282 169262 178246 b160282 b169262
private theorem m178246_196202 : Covered 178246 196202 := @merge 178246 187214 196202 b178246 b187214
private theorem m196202_214178 : Covered 196202 214178 := @merge 196202 205186 214178 b196202 b205186
private theorem m214178_232094 : Covered 214178 232094 := @merge 214178 223162 232094 b214178 b223162
private theorem m232094_250058 : Covered 232094 250058 := @merge 232094 241078 250058 b232094 b241078
private theorem m250058_267998 : Covered 250058 267998 := @merge 250058 259058 267998 b250058 b259058
private theorem m267998_285986 : Covered 267998 285986 := @merge 267998 276994 285986 b267998 b276994
private theorem m285986_303938 : Covered 285986 303938 := @merge 285986 294974 303938 b285986 b294974
private theorem m303938_321934 : Covered 303938 321934 := @merge 303938 312934 321934 b303938 b312934
private theorem m321934_339914 : Covered 321934 339914 := @merge 321934 330926 339914 b321934 b330926
private theorem m339914_357902 : Covered 339914 357902 := @merge 339914 348914 357902 b339914 b348914
private theorem m357902_375902 : Covered 357902 375902 := @merge 357902 366902 375902 b357902 b366902
private theorem m375902_393854 : Covered 375902 393854 := @merge 375902 384862 393854 b375902 b384862
private theorem m393854_411826 : Covered 393854 411826 := @merge 393854 402826 411826 b393854 b402826
private theorem m411826_429782 : Covered 411826 429782 := @merge 411826 420814 429782 b411826 b420814
private theorem m429782_447698 : Covered 429782 447698 := @merge 429782 438778 447698 b429782 b438778
private theorem m447698_465646 : Covered 447698 465646 := @merge 447698 456682 465646 b447698 b456682
private theorem m465646_483634 : Covered 465646 483634 := @merge 465646 474638 483634 b465646 b474638
private theorem m483634_501626 : Covered 483634 501626 := @merge 483634 492634 501626 b483634 b492634
private theorem m501626_519626 : Covered 501626 519626 := @merge 501626 510626 519626 b501626 b510626
private theorem m519626_537578 : Covered 519626 537578 := @merge 519626 528602 537578 b519626 b528602
private theorem m537578_555578 : Covered 537578 555578 := @merge 537578 546578 555578 b537578 b546578
private theorem m555578_573554 : Covered 555578 573554 := @merge 555578 564574 573554 b555578 b564574
private theorem m573554_591538 : Covered 573554 591538 := @merge 573554 582542 591538 b573554 b582542
private theorem m591538_609478 : Covered 591538 609478 := @merge 591538 600494 609478 b591538 b600494
private theorem m609478_627442 : Covered 609478 627442 := @merge 609478 618446 627442 b609478 b618446
private theorem m627442_645418 : Covered 627442 645418 := @merge 627442 636422 645418 b627442 b636422
private theorem m645418_663394 : Covered 645418 663394 := @merge 645418 654418 663394 b645418 b654418
private theorem m663394_681322 : Covered 663394 681322 := @merge 663394 672362 681322 b663394 b672362
private theorem m681322_699274 : Covered 681322 699274 := @merge 681322 690286 699274 b681322 b690286
private theorem m699274_717226 : Covered 699274 717226 := @merge 699274 708242 717226 b699274 b708242
private theorem m717226_735122 : Covered 717226 735122 := @merge 717226 726134 735122 b717226 b726134
private theorem m735122_753094 : Covered 735122 753094 := @merge 735122 744122 753094 b735122 b744122
private theorem m753094_771074 : Covered 753094 771074 := @merge 753094 762094 771074 b753094 b762094
private theorem m771074_789002 : Covered 771074 789002 := @merge 771074 780002 789002 b771074 b780002
private theorem m789002_806966 : Covered 789002 806966 := @merge 789002 797978 806966 b789002 b797978
private theorem m806966_824926 : Covered 806966 824926 := @merge 806966 815954 824926 b806966 b815954
private theorem m824926_842918 : Covered 824926 842918 := @merge 824926 833926 842918 b824926 b833926
private theorem m842918_860906 : Covered 842918 860906 := @merge 842918 851918 860906 b842918 b851918
private theorem m860906_878882 : Covered 860906 878882 := @merge 860906 869894 878882 b860906 b869894
private theorem m878882_896842 : Covered 878882 896842 := @merge 878882 887882 896842 b878882 b887882
private theorem m896842_914734 : Covered 896842 914734 := @merge 896842 905746 914734 b896842 b905746
private theorem m914734_932714 : Covered 914734 932714 := @merge 914734 923722 932714 b914734 b923722
private theorem m932714_950666 : Covered 932714 950666 := @merge 932714 941674 950666 b932714 b941674
private theorem m950666_968654 : Covered 950666 968654 := @merge 950666 959666 968654 b950666 b959666
private theorem m968654_986626 : Covered 968654 986626 := @merge 968654 977654 986626 b968654 b977654
private theorem m986626_1004602 : Covered 986626 1004602 := @merge 986626 995626 1004602 b986626 b995626
private theorem m16384_52366 : Covered 16384 52366 := @merge 16384 34378 52366 m16384_34378 m34378_52366
private theorem m52366_88342 : Covered 52366 88342 := @merge 52366 70342 88342 m52366_70342 m70342_88342
private theorem m88342_124286 : Covered 88342 124286 := @merge 88342 106322 124286 m88342_106322 m106322_124286
private theorem m124286_160282 : Covered 124286 160282 := @merge 124286 142286 160282 m124286_142286 m142286_160282
private theorem m160282_196202 : Covered 160282 196202 := @merge 160282 178246 196202 m160282_178246 m178246_196202
private theorem m196202_232094 : Covered 196202 232094 := @merge 196202 214178 232094 m196202_214178 m214178_232094
private theorem m232094_267998 : Covered 232094 267998 := @merge 232094 250058 267998 m232094_250058 m250058_267998
private theorem m267998_303938 : Covered 267998 303938 := @merge 267998 285986 303938 m267998_285986 m285986_303938
private theorem m303938_339914 : Covered 303938 339914 := @merge 303938 321934 339914 m303938_321934 m321934_339914
private theorem m339914_375902 : Covered 339914 375902 := @merge 339914 357902 375902 m339914_357902 m357902_375902
private theorem m375902_411826 : Covered 375902 411826 := @merge 375902 393854 411826 m375902_393854 m393854_411826
private theorem m411826_447698 : Covered 411826 447698 := @merge 411826 429782 447698 m411826_429782 m429782_447698
private theorem m447698_483634 : Covered 447698 483634 := @merge 447698 465646 483634 m447698_465646 m465646_483634
private theorem m483634_519626 : Covered 483634 519626 := @merge 483634 501626 519626 m483634_501626 m501626_519626
private theorem m519626_555578 : Covered 519626 555578 := @merge 519626 537578 555578 m519626_537578 m537578_555578
private theorem m555578_591538 : Covered 555578 591538 := @merge 555578 573554 591538 m555578_573554 m573554_591538
private theorem m591538_627442 : Covered 591538 627442 := @merge 591538 609478 627442 m591538_609478 m609478_627442
private theorem m627442_663394 : Covered 627442 663394 := @merge 627442 645418 663394 m627442_645418 m645418_663394
private theorem m663394_699274 : Covered 663394 699274 := @merge 663394 681322 699274 m663394_681322 m681322_699274
private theorem m699274_735122 : Covered 699274 735122 := @merge 699274 717226 735122 m699274_717226 m717226_735122
private theorem m735122_771074 : Covered 735122 771074 := @merge 735122 753094 771074 m735122_753094 m753094_771074
private theorem m771074_806966 : Covered 771074 806966 := @merge 771074 789002 806966 m771074_789002 m789002_806966
private theorem m806966_842918 : Covered 806966 842918 := @merge 806966 824926 842918 m806966_824926 m824926_842918
private theorem m842918_878882 : Covered 842918 878882 := @merge 842918 860906 878882 m842918_860906 m860906_878882
private theorem m878882_914734 : Covered 878882 914734 := @merge 878882 896842 914734 m878882_896842 m896842_914734
private theorem m914734_950666 : Covered 914734 950666 := @merge 914734 932714 950666 m914734_932714 m932714_950666
private theorem m950666_986626 : Covered 950666 986626 := @merge 950666 968654 986626 m950666_968654 m968654_986626
private theorem m16384_88342 : Covered 16384 88342 := @merge 16384 52366 88342 m16384_52366 m52366_88342
private theorem m88342_160282 : Covered 88342 160282 := @merge 88342 124286 160282 m88342_124286 m124286_160282
private theorem m160282_232094 : Covered 160282 232094 := @merge 160282 196202 232094 m160282_196202 m196202_232094
private theorem m232094_303938 : Covered 232094 303938 := @merge 232094 267998 303938 m232094_267998 m267998_303938
private theorem m303938_375902 : Covered 303938 375902 := @merge 303938 339914 375902 m303938_339914 m339914_375902
private theorem m375902_447698 : Covered 375902 447698 := @merge 375902 411826 447698 m375902_411826 m411826_447698
private theorem m447698_519626 : Covered 447698 519626 := @merge 447698 483634 519626 m447698_483634 m483634_519626
private theorem m519626_591538 : Covered 519626 591538 := @merge 519626 555578 591538 m519626_555578 m555578_591538
private theorem m591538_663394 : Covered 591538 663394 := @merge 591538 627442 663394 m591538_627442 m627442_663394
private theorem m663394_735122 : Covered 663394 735122 := @merge 663394 699274 735122 m663394_699274 m699274_735122
private theorem m735122_806966 : Covered 735122 806966 := @merge 735122 771074 806966 m735122_771074 m771074_806966
private theorem m806966_878882 : Covered 806966 878882 := @merge 806966 842918 878882 m806966_842918 m842918_878882
private theorem m878882_950666 : Covered 878882 950666 := @merge 878882 914734 950666 m878882_914734 m914734_950666
private theorem m950666_1004602 : Covered 950666 1004602 := @merge 950666 986626 1004602 m950666_986626 m986626_1004602
private theorem m16384_160282 : Covered 16384 160282 := @merge 16384 88342 160282 m16384_88342 m88342_160282
private theorem m160282_303938 : Covered 160282 303938 := @merge 160282 232094 303938 m160282_232094 m232094_303938
private theorem m303938_447698 : Covered 303938 447698 := @merge 303938 375902 447698 m303938_375902 m375902_447698
private theorem m447698_591538 : Covered 447698 591538 := @merge 447698 519626 591538 m447698_519626 m519626_591538
private theorem m591538_735122 : Covered 591538 735122 := @merge 591538 663394 735122 m591538_663394 m663394_735122
private theorem m735122_878882 : Covered 735122 878882 := @merge 735122 806966 878882 m735122_806966 m806966_878882
private theorem m878882_1004602 : Covered 878882 1004602 := @merge 878882 950666 1004602 m878882_950666 m950666_1004602
private theorem m16384_303938 : Covered 16384 303938 := @merge 16384 160282 303938 m16384_160282 m160282_303938
private theorem m303938_591538 : Covered 303938 591538 := @merge 303938 447698 591538 m303938_447698 m447698_591538
private theorem m591538_878882 : Covered 591538 878882 := @merge 591538 735122 878882 m591538_735122 m735122_878882
private theorem m16384_591538 : Covered 16384 591538 := @merge 16384 303938 591538 m16384_303938 m303938_591538
private theorem m591538_1004602 : Covered 591538 1004602 := @merge 591538 878882 1004602 m591538_878882 m878882_1004602
private theorem m16384_1004602 : Covered 16384 1004602 := @merge 16384 591538 1004602 m16384_591538 m591538_1004602
end FiniteLogWindow
open FiniteLogWindow in
theorem Conjectures.Cuts.Taskcf46f0e3b3c88772eb26e18f : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (16384 : ℕ) ≤ x2 → x2 ≤ (1000000 : ℕ) → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x5 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Odd x6 ∧ Nat.Prime (x5 - x6) ∧ Odd (x5 - x6)}.card}.card := by
  refine ⟨1/10000000000000,by norm_num,?_⟩
  intro x hx hu
  have hx0 : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have hupper : (x:ℝ) ≤ 1000000 := by exact_mod_cast hu
  have hlog : 9 ≤ Real.log (x:ℝ) := by
    have hm : (2:ℝ)^14 ≤ x := by norm_num; exact_mod_cast hx
    have hl := Real.log_le_log (by positivity) hm
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith [Real.log_two_gt_d9]
  have hlogU := Real.log_le_sub_one_of_pos hx0
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (x:ℝ)) (by linarith : Real.log (x:ℝ) ≤ 1000000) 2
  have hf : ⌊(1 / 10000000000000 : ℝ) * Real.log (x:ℝ)^2⌋₊ = 0 := by

    apply Nat.lt_one_iff.mp
    apply (Nat.floor_lt (by positivity)).mpr
    linarith
  rw [hf,Nat.add_zero]
  obtain ⟨p,hp,ho,hl,hr⟩ := m16384_1004602 x hx (by omega)
  apply Finset.card_pos.mpr
  refine ⟨2*p,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl,?_⟩,?_⟩⟩
  · apply Nat.le_floor
    have hh : ((2*p:ℕ):ℝ) ≤ (x:ℝ)+9000 := by exact_mod_cast hr
    nlinarith [sq_nonneg (Real.log (x:ℝ)-9)]
  · apply Finset.card_pos.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp,ho,
      by simpa only [show 2*p-p=p by omega] using hp, by simpa only [show 2*p-p=p by omega] using ho⟩⟩
