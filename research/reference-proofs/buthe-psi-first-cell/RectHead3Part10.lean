module
public import RectOps
namespace ButheNumeric.Rect.RectHead3Part10
private theorem s0_1 : Sum (candidate 3) 327681 192 28772 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 3) 327873 192 27840 := checked (by decide +kernel)
private theorem s2_3 : Sum (candidate 3) 328065 192 32140 := checked (by decide +kernel)
private theorem s1_3 : Sum (candidate 3) 327873 384 59980 := join (a:=327873) (n:=192) (m:=192) (z:=27840) (w:=32140) s1_2 s2_3
private theorem s0_3 : Sum (candidate 3) 327681 576 88752 := join (a:=327681) (n:=192) (m:=384) (z:=28772) (w:=59980) s0_1 s1_3
private theorem s3_4 : Sum (candidate 3) 328257 192 36523 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 3) 328449 192 34623 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 3) 328257 384 71146 := join (a:=328257) (n:=192) (m:=192) (z:=36523) (w:=34623) s3_4 s4_5
private theorem s5_6 : Sum (candidate 3) 328641 192 33582 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 3) 328833 192 33098 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 3) 328641 384 66680 := join (a:=328641) (n:=192) (m:=192) (z:=33582) (w:=33098) s5_6 s6_7
private theorem s3_7 : Sum (candidate 3) 328257 768 137826 := join (a:=328257) (n:=384) (m:=384) (z:=71146) (w:=66680) s3_5 s5_7
private theorem s0_7 : Sum (candidate 3) 327681 1344 226578 := join (a:=327681) (n:=576) (m:=768) (z:=88752) (w:=137826) s0_3 s3_7
private theorem s7_8 : Sum (candidate 3) 329025 192 31204 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 3) 329217 192 33547 := checked (by decide +kernel)
private theorem s7_9 : Sum (candidate 3) 329025 384 64751 := join (a:=329025) (n:=192) (m:=192) (z:=31204) (w:=33547) s7_8 s8_9
private theorem s9_10 : Sum (candidate 3) 329409 192 37149 := checked (by decide +kernel)
private theorem s10_11 : Sum (candidate 3) 329601 192 34707 := checked (by decide +kernel)
private theorem s9_11 : Sum (candidate 3) 329409 384 71856 := join (a:=329409) (n:=192) (m:=192) (z:=37149) (w:=34707) s9_10 s10_11
private theorem s7_11 : Sum (candidate 3) 329025 768 136607 := join (a:=329025) (n:=384) (m:=384) (z:=64751) (w:=71856) s7_9 s9_11
private theorem s11_12 : Sum (candidate 3) 329793 192 34631 := checked (by decide +kernel)
private theorem s12_13 : Sum (candidate 3) 329985 192 26124 := checked (by decide +kernel)
private theorem s11_13 : Sum (candidate 3) 329793 384 60755 := join (a:=329793) (n:=192) (m:=192) (z:=34631) (w:=26124) s11_12 s12_13
private theorem s13_14 : Sum (candidate 3) 330177 192 25188 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 3) 330369 192 24463 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 3) 330177 384 49651 := join (a:=330177) (n:=192) (m:=192) (z:=25188) (w:=24463) s13_14 s14_15
private theorem s11_15 : Sum (candidate 3) 329793 768 110406 := join (a:=329793) (n:=384) (m:=384) (z:=60755) (w:=49651) s11_13 s13_15
private theorem s7_15 : Sum (candidate 3) 329025 1536 247013 := join (a:=329025) (n:=768) (m:=768) (z:=136607) (w:=110406) s7_11 s11_15
private theorem s0_15 : Sum (candidate 3) 327681 2880 473591 := join (a:=327681) (n:=1344) (m:=1536) (z:=226578) (w:=247013) s0_7 s7_15
private theorem s15_16 : Sum (candidate 3) 330561 192 27077 := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 3) 330753 192 27626 := checked (by decide +kernel)
private theorem s15_17 : Sum (candidate 3) 330561 384 54703 := join (a:=330561) (n:=192) (m:=192) (z:=27077) (w:=27626) s15_16 s16_17
private theorem s17_18 : Sum (candidate 3) 330945 192 27472 := checked (by decide +kernel)
private theorem s18_19 : Sum (candidate 3) 331137 192 28972 := checked (by decide +kernel)
private theorem s17_19 : Sum (candidate 3) 330945 384 56444 := join (a:=330945) (n:=192) (m:=192) (z:=27472) (w:=28972) s17_18 s18_19
private theorem s15_19 : Sum (candidate 3) 330561 768 111147 := join (a:=330561) (n:=384) (m:=384) (z:=54703) (w:=56444) s15_17 s17_19
private theorem s19_20 : Sum (candidate 3) 331329 192 32715 := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 3) 331521 192 33443 := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 3) 331329 384 66158 := join (a:=331329) (n:=192) (m:=192) (z:=32715) (w:=33443) s19_20 s20_21
private theorem s21_22 : Sum (candidate 3) 331713 192 35555 := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 3) 331905 192 34498 := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 3) 331713 384 70053 := join (a:=331713) (n:=192) (m:=192) (z:=35555) (w:=34498) s21_22 s22_23
private theorem s19_23 : Sum (candidate 3) 331329 768 136211 := join (a:=331329) (n:=384) (m:=384) (z:=66158) (w:=70053) s19_21 s21_23
private theorem s15_23 : Sum (candidate 3) 330561 1536 247358 := join (a:=330561) (n:=768) (m:=768) (z:=111147) (w:=136211) s15_19 s19_23
private theorem s23_24 : Sum (candidate 3) 332097 192 38767 := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 3) 332289 192 40023 := checked (by decide +kernel)
private theorem s23_25 : Sum (candidate 3) 332097 384 78790 := join (a:=332097) (n:=192) (m:=192) (z:=38767) (w:=40023) s23_24 s24_25
private theorem s25_26 : Sum (candidate 3) 332481 192 43655 := checked (by decide +kernel)
private theorem s26_27 : Sum (candidate 3) 332673 192 42856 := checked (by decide +kernel)
private theorem s25_27 : Sum (candidate 3) 332481 384 86511 := join (a:=332481) (n:=192) (m:=192) (z:=43655) (w:=42856) s25_26 s26_27
private theorem s23_27 : Sum (candidate 3) 332097 768 165301 := join (a:=332097) (n:=384) (m:=384) (z:=78790) (w:=86511) s23_25 s25_27
private theorem s27_28 : Sum (candidate 3) 332865 192 39931 := checked (by decide +kernel)
private theorem s28_29 : Sum (candidate 3) 333057 192 40528 := checked (by decide +kernel)
private theorem s27_29 : Sum (candidate 3) 332865 384 80459 := join (a:=332865) (n:=192) (m:=192) (z:=39931) (w:=40528) s27_28 s28_29
private theorem s29_30 : Sum (candidate 3) 333249 192 42014 := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 3) 333441 85 19444 := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 3) 333249 277 61458 := join (a:=333249) (n:=192) (m:=85) (z:=42014) (w:=19444) s29_30 s30_31
private theorem s27_31 : Sum (candidate 3) 332865 661 141917 := join (a:=332865) (n:=384) (m:=277) (z:=80459) (w:=61458) s27_29 s29_31
private theorem s23_31 : Sum (candidate 3) 332097 1429 307218 := join (a:=332097) (n:=768) (m:=661) (z:=165301) (w:=141917) s23_27 s27_31
private theorem s15_31 : Sum (candidate 3) 330561 2965 554576 := join (a:=330561) (n:=1536) (m:=1429) (z:=247358) (w:=307218) s15_23 s23_31
private theorem s0_31 : Sum (candidate 3) 327681 5845 1028167 := join (a:=327681) (n:=2880) (m:=2965) (z:=473591) (w:=554576) s0_15 s15_31
public theorem bound : Sum (candidate 3) 327681 5845 1028167 := s0_31
end ButheNumeric.Rect.RectHead3Part10
