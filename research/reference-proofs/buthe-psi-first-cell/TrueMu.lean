import MuPilot
import MuPart01
import MuPart02
import MuPart03
import MuPart04
import MuPart05
import MuPart06
import MuPart07
import MuPart08
import MuPart09
import MuPart10
import MuPart11
import MuPart12
import MuPart13
import MuPart14
import MuPart15
import MuPart16
import MuPart17
import MuPart18
import MuPart19
import MuPart20
import MuPart21
import MuPart22
import MuPart23
import MuPart24
import MuPart25
import MuPart26
import MuPart27
import MuPart28
import MuPart29
import MuPart30
import MuPart31
import MuPart32
import MuPart33
import MuPart34
import MuPart35
import MuPart36
import MuPart37
import MuPart38
import MuPart39
import MuPart40
import MuPart41
namespace ButheAnchor.Seven
private theorem v0_1 : HasFactors muValue 1 4096 := MuPilot.bound
private theorem v1_2 : HasFactors muValue 4097 24576 := MuPart01.bound
private theorem v0_2 : HasFactors muValue 1 28672 := factors_join (v:=muValue) (lo:=1) (n:=4096) (m:=24576) v0_1 v1_2
private theorem v2_3 : HasFactors muValue 28673 24576 := MuPart02.bound
private theorem v3_4 : HasFactors muValue 53249 24576 := MuPart03.bound
private theorem v4_5 : HasFactors muValue 77825 24576 := MuPart04.bound
private theorem v3_5 : HasFactors muValue 53249 49152 := factors_join (v:=muValue) (lo:=53249) (n:=24576) (m:=24576) v3_4 v4_5
private theorem v2_5 : HasFactors muValue 28673 73728 := factors_join (v:=muValue) (lo:=28673) (n:=24576) (m:=49152) v2_3 v3_5
private theorem v0_5 : HasFactors muValue 1 102400 := factors_join (v:=muValue) (lo:=1) (n:=28672) (m:=73728) v0_2 v2_5
private theorem v5_6 : HasFactors muValue 102401 24576 := MuPart05.bound
private theorem v6_7 : HasFactors muValue 126977 24576 := MuPart06.bound
private theorem v5_7 : HasFactors muValue 102401 49152 := factors_join (v:=muValue) (lo:=102401) (n:=24576) (m:=24576) v5_6 v6_7
private theorem v7_8 : HasFactors muValue 151553 24576 := MuPart07.bound
private theorem v8_9 : HasFactors muValue 176129 24576 := MuPart08.bound
private theorem v9_10 : HasFactors muValue 200705 24576 := MuPart09.bound
private theorem v8_10 : HasFactors muValue 176129 49152 := factors_join (v:=muValue) (lo:=176129) (n:=24576) (m:=24576) v8_9 v9_10
private theorem v7_10 : HasFactors muValue 151553 73728 := factors_join (v:=muValue) (lo:=151553) (n:=24576) (m:=49152) v7_8 v8_10
private theorem v5_10 : HasFactors muValue 102401 122880 := factors_join (v:=muValue) (lo:=102401) (n:=49152) (m:=73728) v5_7 v7_10
private theorem v0_10 : HasFactors muValue 1 225280 := factors_join (v:=muValue) (lo:=1) (n:=102400) (m:=122880) v0_5 v5_10
private theorem v10_11 : HasFactors muValue 225281 24576 := MuPart10.bound
private theorem v11_12 : HasFactors muValue 249857 24576 := MuPart11.bound
private theorem v10_12 : HasFactors muValue 225281 49152 := factors_join (v:=muValue) (lo:=225281) (n:=24576) (m:=24576) v10_11 v11_12
private theorem v12_13 : HasFactors muValue 274433 24576 := MuPart12.bound
private theorem v13_14 : HasFactors muValue 299009 24576 := MuPart13.bound
private theorem v14_15 : HasFactors muValue 323585 24576 := MuPart14.bound
private theorem v13_15 : HasFactors muValue 299009 49152 := factors_join (v:=muValue) (lo:=299009) (n:=24576) (m:=24576) v13_14 v14_15
private theorem v12_15 : HasFactors muValue 274433 73728 := factors_join (v:=muValue) (lo:=274433) (n:=24576) (m:=49152) v12_13 v13_15
private theorem v10_15 : HasFactors muValue 225281 122880 := factors_join (v:=muValue) (lo:=225281) (n:=49152) (m:=73728) v10_12 v12_15
private theorem v15_16 : HasFactors muValue 348161 24576 := MuPart15.bound
private theorem v16_17 : HasFactors muValue 372737 24576 := MuPart16.bound
private theorem v17_18 : HasFactors muValue 397313 24576 := MuPart17.bound
private theorem v16_18 : HasFactors muValue 372737 49152 := factors_join (v:=muValue) (lo:=372737) (n:=24576) (m:=24576) v16_17 v17_18
private theorem v15_18 : HasFactors muValue 348161 73728 := factors_join (v:=muValue) (lo:=348161) (n:=24576) (m:=49152) v15_16 v16_18
private theorem v18_19 : HasFactors muValue 421889 24576 := MuPart18.bound
private theorem v19_20 : HasFactors muValue 446465 24576 := MuPart19.bound
private theorem v20_21 : HasFactors muValue 471041 24576 := MuPart20.bound
private theorem v19_21 : HasFactors muValue 446465 49152 := factors_join (v:=muValue) (lo:=446465) (n:=24576) (m:=24576) v19_20 v20_21
private theorem v18_21 : HasFactors muValue 421889 73728 := factors_join (v:=muValue) (lo:=421889) (n:=24576) (m:=49152) v18_19 v19_21
private theorem v15_21 : HasFactors muValue 348161 147456 := factors_join (v:=muValue) (lo:=348161) (n:=73728) (m:=73728) v15_18 v18_21
private theorem v10_21 : HasFactors muValue 225281 270336 := factors_join (v:=muValue) (lo:=225281) (n:=122880) (m:=147456) v10_15 v15_21
private theorem v0_21 : HasFactors muValue 1 495616 := factors_join (v:=muValue) (lo:=1) (n:=225280) (m:=270336) v0_10 v10_21
private theorem v21_22 : HasFactors muValue 495617 24576 := MuPart21.bound
private theorem v22_23 : HasFactors muValue 520193 24576 := MuPart22.bound
private theorem v21_23 : HasFactors muValue 495617 49152 := factors_join (v:=muValue) (lo:=495617) (n:=24576) (m:=24576) v21_22 v22_23
private theorem v23_24 : HasFactors muValue 544769 24576 := MuPart23.bound
private theorem v24_25 : HasFactors muValue 569345 24576 := MuPart24.bound
private theorem v25_26 : HasFactors muValue 593921 24576 := MuPart25.bound
private theorem v24_26 : HasFactors muValue 569345 49152 := factors_join (v:=muValue) (lo:=569345) (n:=24576) (m:=24576) v24_25 v25_26
private theorem v23_26 : HasFactors muValue 544769 73728 := factors_join (v:=muValue) (lo:=544769) (n:=24576) (m:=49152) v23_24 v24_26
private theorem v21_26 : HasFactors muValue 495617 122880 := factors_join (v:=muValue) (lo:=495617) (n:=49152) (m:=73728) v21_23 v23_26
private theorem v26_27 : HasFactors muValue 618497 24576 := MuPart26.bound
private theorem v27_28 : HasFactors muValue 643073 24576 := MuPart27.bound
private theorem v26_28 : HasFactors muValue 618497 49152 := factors_join (v:=muValue) (lo:=618497) (n:=24576) (m:=24576) v26_27 v27_28
private theorem v28_29 : HasFactors muValue 667649 24576 := MuPart28.bound
private theorem v29_30 : HasFactors muValue 692225 24576 := MuPart29.bound
private theorem v30_31 : HasFactors muValue 716801 24576 := MuPart30.bound
private theorem v29_31 : HasFactors muValue 692225 49152 := factors_join (v:=muValue) (lo:=692225) (n:=24576) (m:=24576) v29_30 v30_31
private theorem v28_31 : HasFactors muValue 667649 73728 := factors_join (v:=muValue) (lo:=667649) (n:=24576) (m:=49152) v28_29 v29_31
private theorem v26_31 : HasFactors muValue 618497 122880 := factors_join (v:=muValue) (lo:=618497) (n:=49152) (m:=73728) v26_28 v28_31
private theorem v21_31 : HasFactors muValue 495617 245760 := factors_join (v:=muValue) (lo:=495617) (n:=122880) (m:=122880) v21_26 v26_31
private theorem v31_32 : HasFactors muValue 741377 24576 := MuPart31.bound
private theorem v32_33 : HasFactors muValue 765953 24576 := MuPart32.bound
private theorem v31_33 : HasFactors muValue 741377 49152 := factors_join (v:=muValue) (lo:=741377) (n:=24576) (m:=24576) v31_32 v32_33
private theorem v33_34 : HasFactors muValue 790529 24576 := MuPart33.bound
private theorem v34_35 : HasFactors muValue 815105 24576 := MuPart34.bound
private theorem v35_36 : HasFactors muValue 839681 24576 := MuPart35.bound
private theorem v34_36 : HasFactors muValue 815105 49152 := factors_join (v:=muValue) (lo:=815105) (n:=24576) (m:=24576) v34_35 v35_36
private theorem v33_36 : HasFactors muValue 790529 73728 := factors_join (v:=muValue) (lo:=790529) (n:=24576) (m:=49152) v33_34 v34_36
private theorem v31_36 : HasFactors muValue 741377 122880 := factors_join (v:=muValue) (lo:=741377) (n:=49152) (m:=73728) v31_33 v33_36
private theorem v36_37 : HasFactors muValue 864257 24576 := MuPart36.bound
private theorem v37_38 : HasFactors muValue 888833 24576 := MuPart37.bound
private theorem v38_39 : HasFactors muValue 913409 24576 := MuPart38.bound
private theorem v37_39 : HasFactors muValue 888833 49152 := factors_join (v:=muValue) (lo:=888833) (n:=24576) (m:=24576) v37_38 v38_39
private theorem v36_39 : HasFactors muValue 864257 73728 := factors_join (v:=muValue) (lo:=864257) (n:=24576) (m:=49152) v36_37 v37_39
private theorem v39_40 : HasFactors muValue 937985 24576 := MuPart39.bound
private theorem v40_41 : HasFactors muValue 962561 24576 := MuPart40.bound
private theorem v41_42 : HasFactors muValue 987137 12864 := MuPart41.bound
private theorem v40_42 : HasFactors muValue 962561 37440 := factors_join (v:=muValue) (lo:=962561) (n:=24576) (m:=12864) v40_41 v41_42
private theorem v39_42 : HasFactors muValue 937985 62016 := factors_join (v:=muValue) (lo:=937985) (n:=24576) (m:=37440) v39_40 v40_42
private theorem v36_42 : HasFactors muValue 864257 135744 := factors_join (v:=muValue) (lo:=864257) (n:=73728) (m:=62016) v36_39 v39_42
private theorem v31_42 : HasFactors muValue 741377 258624 := factors_join (v:=muValue) (lo:=741377) (n:=122880) (m:=135744) v31_36 v36_42
private theorem v21_42 : HasFactors muValue 495617 504384 := factors_join (v:=muValue) (lo:=495617) (n:=245760) (m:=258624) v21_31 v31_42
private theorem v0_42 : HasFactors muValue 1 1000000 := factors_join (v:=muValue) (lo:=1) (n:=495616) (m:=504384) v0_21 v21_42
open scoped ArithmeticFunction.Moebius
theorem muValue_correct (n : ℕ) (h : 1≤n) (u : n≤1000000) : muValue n=μ n := by
  apply muCheck_sound (bound:=1000000) _ n h u
  exact fun i lo hi => v0_42 i lo (by omega)
end ButheAnchor.Seven
