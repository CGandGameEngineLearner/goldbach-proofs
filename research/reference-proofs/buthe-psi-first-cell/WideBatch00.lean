import WideBlock0000
import WideBlock0001
import WideBlock0002
import WideBlock0003
import WideBlock0004
import WideBlock0005
import WideBlock0006
import WideBlock0007
import WideBlock0008
import WideBlock0009
import WideBlock0010
import WideBlock0011
import WideBlock0012
import WideBlock0013
import WideBlock0014
import WideBlock0015
import WideBlock0016
import WideBlock0017
import WideBlock0018
import WideBlock0019
import WideBlock0020
import WideBlock0021
import WideBlock0022
import WideBlock0023
import WideBlock0024
import WideBlock0025
import WideBlock0026
import WideBlock0027
import WideBlock0028
import WideBlock0029
import WideBlock0030
import WideBlock0031
namespace ButheAnchor.Seven.Extended.WideBatch00
private theorem h0_1 : ScanCert 1414213 2048 (-88) (-20) := WideBlock0000.bound
private theorem h1_2 : ScanCert 1416261 49152 (-20) (-80) := WideBlock0001.bound
private theorem h0_2 : ScanCert 1414213 51200 (-88) (-80) := scan_join (a:=1414213) (n:=2048) (m:=49152) (v:=(-88)) (z:=(-20)) (t:=(-80)) h0_1 h1_2
private theorem h2_3 : ScanCert 1465413 49152 (-80) (-332) := WideBlock0002.bound
private theorem h3_4 : ScanCert 1514565 49152 (-332) (-7) := WideBlock0003.bound
private theorem h2_4 : ScanCert 1465413 98304 (-80) (-7) := scan_join (a:=1465413) (n:=49152) (m:=49152) (v:=(-80)) (z:=(-332)) (t:=(-7)) h2_3 h3_4
private theorem h0_4 : ScanCert 1414213 149504 (-88) (-7) := scan_join (a:=1414213) (n:=51200) (m:=98304) (v:=(-88)) (z:=(-80)) (t:=(-7)) h0_2 h2_4
private theorem h4_5 : ScanCert 1563717 49152 (-7) 199 := WideBlock0004.bound
private theorem h5_6 : ScanCert 1612869 49152 199 180 := WideBlock0005.bound
private theorem h4_6 : ScanCert 1563717 98304 (-7) 180 := scan_join (a:=1563717) (n:=49152) (m:=49152) (v:=(-7)) (z:=199) (t:=180) h4_5 h5_6
private theorem h6_7 : ScanCert 1662021 49152 180 29 := WideBlock0006.bound
private theorem h7_8 : ScanCert 1711173 49152 29 381 := WideBlock0007.bound
private theorem h6_8 : ScanCert 1662021 98304 180 381 := scan_join (a:=1662021) (n:=49152) (m:=49152) (v:=180) (z:=29) (t:=381) h6_7 h7_8
private theorem h4_8 : ScanCert 1563717 196608 (-7) 381 := scan_join (a:=1563717) (n:=98304) (m:=98304) (v:=(-7)) (z:=180) (t:=381) h4_6 h6_8
private theorem h0_8 : ScanCert 1414213 346112 (-88) 381 := scan_join (a:=1414213) (n:=149504) (m:=196608) (v:=(-88)) (z:=(-7)) (t:=381) h0_4 h4_8
private theorem h8_9 : ScanCert 1760325 49152 381 387 := WideBlock0008.bound
private theorem h9_10 : ScanCert 1809477 49152 387 202 := WideBlock0009.bound
private theorem h8_10 : ScanCert 1760325 98304 381 202 := scan_join (a:=1760325) (n:=49152) (m:=49152) (v:=381) (z:=387) (t:=202) h8_9 h9_10
private theorem h10_11 : ScanCert 1858629 49152 202 52 := WideBlock0010.bound
private theorem h11_12 : ScanCert 1907781 49152 52 (-284) := WideBlock0011.bound
private theorem h10_12 : ScanCert 1858629 98304 202 (-284) := scan_join (a:=1858629) (n:=49152) (m:=49152) (v:=202) (z:=52) (t:=(-284)) h10_11 h11_12
private theorem h8_12 : ScanCert 1760325 196608 381 (-284) := scan_join (a:=1760325) (n:=98304) (m:=98304) (v:=381) (z:=202) (t:=(-284)) h8_10 h10_12
private theorem h12_13 : ScanCert 1956933 49152 (-284) (-290) := WideBlock0012.bound
private theorem h13_14 : ScanCert 2006085 49152 (-290) (-319) := WideBlock0013.bound
private theorem h12_14 : ScanCert 1956933 98304 (-284) (-319) := scan_join (a:=1956933) (n:=49152) (m:=49152) (v:=(-284)) (z:=(-290)) (t:=(-319)) h12_13 h13_14
private theorem h14_15 : ScanCert 2055237 49152 (-319) (-438) := WideBlock0014.bound
private theorem h15_16 : ScanCert 2104389 49152 (-438) (-430) := WideBlock0015.bound
private theorem h14_16 : ScanCert 2055237 98304 (-319) (-430) := scan_join (a:=2055237) (n:=49152) (m:=49152) (v:=(-319)) (z:=(-438)) (t:=(-430)) h14_15 h15_16
private theorem h12_16 : ScanCert 1956933 196608 (-284) (-430) := scan_join (a:=1956933) (n:=98304) (m:=98304) (v:=(-284)) (z:=(-319)) (t:=(-430)) h12_14 h14_16
private theorem h8_16 : ScanCert 1760325 393216 381 (-430) := scan_join (a:=1760325) (n:=196608) (m:=196608) (v:=381) (z:=(-284)) (t:=(-430)) h8_12 h12_16
private theorem h0_16 : ScanCert 1414213 739328 (-88) (-430) := scan_join (a:=1414213) (n:=346112) (m:=393216) (v:=(-88)) (z:=381) (t:=(-430)) h0_8 h8_16
private theorem h16_17 : ScanCert 2153541 49152 (-430) (-240) := WideBlock0016.bound
private theorem h17_18 : ScanCert 2202693 49152 (-240) (-217) := WideBlock0017.bound
private theorem h16_18 : ScanCert 2153541 98304 (-430) (-217) := scan_join (a:=2153541) (n:=49152) (m:=49152) (v:=(-430)) (z:=(-240)) (t:=(-217)) h16_17 h17_18
private theorem h18_19 : ScanCert 2251845 49152 (-217) (-218) := WideBlock0018.bound
private theorem h19_20 : ScanCert 2300997 49152 (-218) 135 := WideBlock0019.bound
private theorem h18_20 : ScanCert 2251845 98304 (-217) 135 := scan_join (a:=2251845) (n:=49152) (m:=49152) (v:=(-217)) (z:=(-218)) (t:=135) h18_19 h19_20
private theorem h16_20 : ScanCert 2153541 196608 (-430) 135 := scan_join (a:=2153541) (n:=98304) (m:=98304) (v:=(-430)) (z:=(-217)) (t:=135) h16_18 h18_20
private theorem h20_21 : ScanCert 2350149 49152 135 288 := WideBlock0020.bound
private theorem h21_22 : ScanCert 2399301 49152 288 322 := WideBlock0021.bound
private theorem h20_22 : ScanCert 2350149 98304 135 322 := scan_join (a:=2350149) (n:=49152) (m:=49152) (v:=135) (z:=288) (t:=322) h20_21 h21_22
private theorem h22_23 : ScanCert 2448453 49152 322 326 := WideBlock0022.bound
private theorem h23_24 : ScanCert 2497605 49152 326 391 := WideBlock0023.bound
private theorem h22_24 : ScanCert 2448453 98304 322 391 := scan_join (a:=2448453) (n:=49152) (m:=49152) (v:=322) (z:=326) (t:=391) h22_23 h23_24
private theorem h20_24 : ScanCert 2350149 196608 135 391 := scan_join (a:=2350149) (n:=98304) (m:=98304) (v:=135) (z:=322) (t:=391) h20_22 h22_24
private theorem h16_24 : ScanCert 2153541 393216 (-430) 391 := scan_join (a:=2153541) (n:=196608) (m:=196608) (v:=(-430)) (z:=135) (t:=391) h16_20 h20_24
private theorem h24_25 : ScanCert 2546757 49152 391 178 := WideBlock0024.bound
private theorem h25_26 : ScanCert 2595909 49152 178 205 := WideBlock0025.bound
private theorem h24_26 : ScanCert 2546757 98304 391 205 := scan_join (a:=2546757) (n:=49152) (m:=49152) (v:=391) (z:=178) (t:=205) h24_25 h25_26
private theorem h26_27 : ScanCert 2645061 49152 205 134 := WideBlock0026.bound
private theorem h27_28 : ScanCert 2694213 49152 134 30 := WideBlock0027.bound
private theorem h26_28 : ScanCert 2645061 98304 205 30 := scan_join (a:=2645061) (n:=49152) (m:=49152) (v:=205) (z:=134) (t:=30) h26_27 h27_28
private theorem h24_28 : ScanCert 2546757 196608 391 30 := scan_join (a:=2546757) (n:=98304) (m:=98304) (v:=391) (z:=205) (t:=30) h24_26 h26_28
private theorem h28_29 : ScanCert 2743365 49152 30 130 := WideBlock0028.bound
private theorem h29_30 : ScanCert 2792517 49152 130 (-182) := WideBlock0029.bound
private theorem h28_30 : ScanCert 2743365 98304 30 (-182) := scan_join (a:=2743365) (n:=49152) (m:=49152) (v:=30) (z:=130) (t:=(-182)) h28_29 h29_30
private theorem h30_31 : ScanCert 2841669 49152 (-182) (-61) := WideBlock0030.bound
private theorem h31_32 : ScanCert 2890821 49152 (-61) (-18) := WideBlock0031.bound
private theorem h30_32 : ScanCert 2841669 98304 (-182) (-18) := scan_join (a:=2841669) (n:=49152) (m:=49152) (v:=(-182)) (z:=(-61)) (t:=(-18)) h30_31 h31_32
private theorem h28_32 : ScanCert 2743365 196608 30 (-18) := scan_join (a:=2743365) (n:=98304) (m:=98304) (v:=30) (z:=(-182)) (t:=(-18)) h28_30 h30_32
private theorem h24_32 : ScanCert 2546757 393216 391 (-18) := scan_join (a:=2546757) (n:=196608) (m:=196608) (v:=391) (z:=30) (t:=(-18)) h24_28 h28_32
private theorem h16_32 : ScanCert 2153541 786432 (-430) (-18) := scan_join (a:=2153541) (n:=393216) (m:=393216) (v:=(-430)) (z:=391) (t:=(-18)) h16_24 h24_32
private theorem h0_32 : ScanCert 1414213 1525760 (-88) (-18) := scan_join (a:=1414213) (n:=739328) (m:=786432) (v:=(-88)) (z:=(-430)) (t:=(-18)) h0_16 h16_32
theorem bound : ScanCert 1414213 1525760 (-88) (-18) := h0_32
end ButheAnchor.Seven.Extended.WideBatch00
