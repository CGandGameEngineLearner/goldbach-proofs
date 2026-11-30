module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup027
private theorem s10151x0_1 : Sum (candidate 10151) 1 192 (-1629) := checked (by decide +kernel)
private theorem s10151x1_2 : Sum (candidate 10151) 193 192 2416 := checked (by decide +kernel)
private theorem s10151x2_3 : Sum (candidate 10151) 385 28 (-590) := checked (by decide +kernel)
private theorem s10151x1_3 : Sum (candidate 10151) 193 220 1826 := join (a:=193) (n:=192) (m:=28) (z:=2416) (w:=(-590)) s10151x1_2 s10151x2_3
private theorem s10151x0_3 : Sum (candidate 10151) 1 412 197 := join (a:=1) (n:=192) (m:=220) (z:=(-1629)) (w:=1826) s10151x0_1 s10151x1_3
private theorem p10151x0_1 : Sum (page 10151) 0 32 90725 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10151x1_2 : Sum (page 10151) 32 32 (-73126) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10151x0_2 : Sum (page 10151) 0 64 17599 := join (a:=0) (n:=32) (m:=32) (z:=90725) (w:=(-73126)) p10151x0_1 p10151x1_2
private theorem p10151x2_3 : Sum (page 10151) 64 32 (-93418) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10151x3_4 : Sum (page 10151) 96 32 66246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10151x2_4 : Sum (page 10151) 64 64 (-27172) := join (a:=64) (n:=32) (m:=32) (z:=(-93418)) (w:=66246) p10151x2_3 p10151x3_4
private theorem p10151x0_4 : Sum (page 10151) 0 128 (-9573) := join (a:=0) (n:=64) (m:=64) (z:=17599) (w:=(-27172)) p10151x0_2 p10151x2_4
private theorem p10151x4_5 : Sum (page 10151) 128 32 9850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10151x5_6 : Sum (page 10151) 160 32 3247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10151x4_6 : Sum (page 10151) 128 64 13097 := join (a:=128) (n:=32) (m:=32) (z:=9850) (w:=3247) p10151x4_5 p10151x5_6
private theorem p10151x6_7 : Sum (page 10151) 192 32 (-43138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10151x7_8 : Sum (page 10151) 224 9 24998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10151x6_8 : Sum (page 10151) 192 41 (-18140) := join (a:=192) (n:=32) (m:=9) (z:=(-43138)) (w:=24998) p10151x6_7 p10151x7_8
private theorem p10151x4_8 : Sum (page 10151) 128 105 (-5043) := join (a:=128) (n:=64) (m:=41) (z:=13097) (w:=(-18140)) p10151x4_6 p10151x6_8
private theorem p10151x0_8 : Sum (page 10151) 0 233 (-14616) := join (a:=0) (n:=128) (m:=105) (z:=(-9573)) (w:=(-5043)) p10151x0_4 p10151x4_8
private theorem r10151 : Mixed 10151 10152 := rect_one (certify (K:=412) (blocks:=233) (s:=197) (t:=(-14616)) (by decide +kernel) s10151x0_3 p10151x0_8 (by decide +kernel))
private theorem g10151 : Mixed 10152 10159 := from_sparse (skip_interval (n:=7) (w:=0x80e04018081608) (by decide +kernel))
private theorem s10159x0_1 : Sum (candidate 10159) 1 192 (-1531) := checked (by decide +kernel)
private theorem s10159x1_2 : Sum (candidate 10159) 193 192 2378 := checked (by decide +kernel)
private theorem s10159x2_3 : Sum (candidate 10159) 385 28 (-582) := checked (by decide +kernel)
private theorem s10159x1_3 : Sum (candidate 10159) 193 220 1796 := join (a:=193) (n:=192) (m:=28) (z:=2378) (w:=(-582)) s10159x1_2 s10159x2_3
private theorem s10159x0_3 : Sum (candidate 10159) 1 412 265 := join (a:=1) (n:=192) (m:=220) (z:=(-1531)) (w:=1796) s10159x0_1 s10159x1_3
private theorem p10159x0_1 : Sum (page 10159) 0 32 90654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10159x1_2 : Sum (page 10159) 32 32 (-73098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10159x0_2 : Sum (page 10159) 0 64 17556 := join (a:=0) (n:=32) (m:=32) (z:=90654) (w:=(-73098)) p10159x0_1 p10159x1_2
private theorem p10159x2_3 : Sum (page 10159) 64 32 (-93356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10159x3_4 : Sum (page 10159) 96 32 66279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10159x2_4 : Sum (page 10159) 64 64 (-27077) := join (a:=64) (n:=32) (m:=32) (z:=(-93356)) (w:=66279) p10159x2_3 p10159x3_4
private theorem p10159x0_4 : Sum (page 10159) 0 128 (-9521) := join (a:=0) (n:=64) (m:=64) (z:=17556) (w:=(-27077)) p10159x0_2 p10159x2_4
private theorem p10159x4_5 : Sum (page 10159) 128 32 9871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10159x5_6 : Sum (page 10159) 160 32 3126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10159x4_6 : Sum (page 10159) 128 64 12997 := join (a:=128) (n:=32) (m:=32) (z:=9871) (w:=3126) p10159x4_5 p10159x5_6
private theorem p10159x6_7 : Sum (page 10159) 192 32 (-43086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10159x7_8 : Sum (page 10159) 224 9 24926 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10159x6_8 : Sum (page 10159) 192 41 (-18160) := join (a:=192) (n:=32) (m:=9) (z:=(-43086)) (w:=24926) p10159x6_7 p10159x7_8
private theorem p10159x4_8 : Sum (page 10159) 128 105 (-5163) := join (a:=128) (n:=64) (m:=41) (z:=12997) (w:=(-18160)) p10159x4_6 p10159x6_8
private theorem p10159x0_8 : Sum (page 10159) 0 233 (-14684) := join (a:=0) (n:=128) (m:=105) (z:=(-9521)) (w:=(-5163)) p10159x0_4 p10159x4_8
private theorem r10159 : Mixed 10159 10160 := rect_one (certify (K:=412) (blocks:=233) (s:=265) (t:=(-14684)) (by decide +kernel) s10159x0_3 p10159x0_8 (by decide +kernel))
private theorem g10159 : Mixed 10160 10163 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s10163x0_1 : Sum (candidate 10163) 1 192 (-1538) := checked (by decide +kernel)
private theorem s10163x1_2 : Sum (candidate 10163) 193 192 2287 := checked (by decide +kernel)
private theorem s10163x2_3 : Sum (candidate 10163) 385 28 (-559) := checked (by decide +kernel)
private theorem s10163x1_3 : Sum (candidate 10163) 193 220 1728 := join (a:=193) (n:=192) (m:=28) (z:=2287) (w:=(-559)) s10163x1_2 s10163x2_3
private theorem s10163x0_3 : Sum (candidate 10163) 1 412 190 := join (a:=1) (n:=192) (m:=220) (z:=(-1538)) (w:=1728) s10163x0_1 s10163x1_3
private theorem p10163x0_1 : Sum (page 10163) 0 32 90616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10163x1_2 : Sum (page 10163) 32 32 (-72999) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10163x0_2 : Sum (page 10163) 0 64 17617 := join (a:=0) (n:=32) (m:=32) (z:=90616) (w:=(-72999)) p10163x0_1 p10163x1_2
private theorem p10163x2_3 : Sum (page 10163) 64 32 (-93249) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10163x3_4 : Sum (page 10163) 96 32 66169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10163x2_4 : Sum (page 10163) 64 64 (-27080) := join (a:=64) (n:=32) (m:=32) (z:=(-93249)) (w:=66169) p10163x2_3 p10163x3_4
private theorem p10163x0_4 : Sum (page 10163) 0 128 (-9463) := join (a:=0) (n:=64) (m:=64) (z:=17617) (w:=(-27080)) p10163x0_2 p10163x2_4
private theorem p10163x4_5 : Sum (page 10163) 128 32 9798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10163x5_6 : Sum (page 10163) 160 32 3198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10163x4_6 : Sum (page 10163) 128 64 12996 := join (a:=128) (n:=32) (m:=32) (z:=9798) (w:=3198) p10163x4_5 p10163x5_6
private theorem p10163x6_7 : Sum (page 10163) 192 32 (-43086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10163x7_8 : Sum (page 10163) 224 9 24944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10163x6_8 : Sum (page 10163) 192 41 (-18142) := join (a:=192) (n:=32) (m:=9) (z:=(-43086)) (w:=24944) p10163x6_7 p10163x7_8
private theorem p10163x4_8 : Sum (page 10163) 128 105 (-5146) := join (a:=128) (n:=64) (m:=41) (z:=12996) (w:=(-18142)) p10163x4_6 p10163x6_8
private theorem p10163x0_8 : Sum (page 10163) 0 233 (-14609) := join (a:=0) (n:=128) (m:=105) (z:=(-9463)) (w:=(-5146)) p10163x0_4 p10163x4_8
private theorem r10163 : Mixed 10163 10164 := rect_one (certify (K:=412) (blocks:=233) (s:=190) (t:=(-14609)) (by decide +kernel) s10163x0_3 p10163x0_8 (by decide +kernel))
private theorem g10163 : Mixed 10164 10169 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s10169x0_1 : Sum (candidate 10169) 1 192 (-1806) := checked (by decide +kernel)
private theorem s10169x1_2 : Sum (candidate 10169) 193 192 2570 := checked (by decide +kernel)
private theorem s10169x2_3 : Sum (candidate 10169) 385 28 (-562) := checked (by decide +kernel)
private theorem s10169x1_3 : Sum (candidate 10169) 193 220 2008 := join (a:=193) (n:=192) (m:=28) (z:=2570) (w:=(-562)) s10169x1_2 s10169x2_3
private theorem s10169x0_3 : Sum (candidate 10169) 1 412 202 := join (a:=1) (n:=192) (m:=220) (z:=(-1806)) (w:=2008) s10169x0_1 s10169x1_3
private theorem p10169x0_1 : Sum (page 10169) 0 32 90628 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10169x1_2 : Sum (page 10169) 32 32 (-73022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10169x0_2 : Sum (page 10169) 0 64 17606 := join (a:=0) (n:=32) (m:=32) (z:=90628) (w:=(-73022)) p10169x0_1 p10169x1_2
private theorem p10169x2_3 : Sum (page 10169) 64 32 (-93256) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10169x3_4 : Sum (page 10169) 96 32 66127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10169x2_4 : Sum (page 10169) 64 64 (-27129) := join (a:=64) (n:=32) (m:=32) (z:=(-93256)) (w:=66127) p10169x2_3 p10169x3_4
private theorem p10169x0_4 : Sum (page 10169) 0 128 (-9523) := join (a:=0) (n:=64) (m:=64) (z:=17606) (w:=(-27129)) p10169x0_2 p10169x2_4
private theorem p10169x4_5 : Sum (page 10169) 128 32 9791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10169x5_6 : Sum (page 10169) 160 32 3206 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10169x4_6 : Sum (page 10169) 128 64 12997 := join (a:=128) (n:=32) (m:=32) (z:=9791) (w:=3206) p10169x4_5 p10169x5_6
private theorem p10169x6_7 : Sum (page 10169) 192 32 (-43021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10169x7_8 : Sum (page 10169) 224 9 24926 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10169x6_8 : Sum (page 10169) 192 41 (-18095) := join (a:=192) (n:=32) (m:=9) (z:=(-43021)) (w:=24926) p10169x6_7 p10169x7_8
private theorem p10169x4_8 : Sum (page 10169) 128 105 (-5098) := join (a:=128) (n:=64) (m:=41) (z:=12997) (w:=(-18095)) p10169x4_6 p10169x6_8
private theorem p10169x0_8 : Sum (page 10169) 0 233 (-14621) := join (a:=0) (n:=128) (m:=105) (z:=(-9523)) (w:=(-5098)) p10169x0_4 p10169x4_8
private theorem r10169 : Mixed 10169 10170 := rect_one (certify (K:=412) (blocks:=233) (s:=202) (t:=(-14621)) (by decide +kernel) s10169x0_3 p10169x0_8 (by decide +kernel))
private theorem g10169 : Mixed 10170 10177 := from_sparse (skip_interval (n:=7) (w:=0x1003202018100e02) (by decide +kernel))
private theorem s10177x0_1 : Sum (candidate 10177) 1 192 (-1722) := checked (by decide +kernel)
private theorem s10177x1_2 : Sum (candidate 10177) 193 192 2579 := checked (by decide +kernel)
private theorem s10177x2_3 : Sum (candidate 10177) 385 27 (-529) := checked (by decide +kernel)
private theorem s10177x1_3 : Sum (candidate 10177) 193 219 2050 := join (a:=193) (n:=192) (m:=27) (z:=2579) (w:=(-529)) s10177x1_2 s10177x2_3
private theorem s10177x0_3 : Sum (candidate 10177) 1 411 328 := join (a:=1) (n:=192) (m:=219) (z:=(-1722)) (w:=2050) s10177x0_1 s10177x1_3
private theorem p10177x0_1 : Sum (page 10177) 0 32 90523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10177x1_2 : Sum (page 10177) 32 32 (-72911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10177x0_2 : Sum (page 10177) 0 64 17612 := join (a:=0) (n:=32) (m:=32) (z:=90523) (w:=(-72911)) p10177x0_1 p10177x1_2
private theorem p10177x2_3 : Sum (page 10177) 64 32 (-93184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10177x3_4 : Sum (page 10177) 96 32 66047 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10177x2_4 : Sum (page 10177) 64 64 (-27137) := join (a:=64) (n:=32) (m:=32) (z:=(-93184)) (w:=66047) p10177x2_3 p10177x3_4
private theorem p10177x0_4 : Sum (page 10177) 0 128 (-9525) := join (a:=0) (n:=64) (m:=64) (z:=17612) (w:=(-27137)) p10177x0_2 p10177x2_4
private theorem p10177x4_5 : Sum (page 10177) 128 32 9832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10177x5_6 : Sum (page 10177) 160 32 3098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10177x4_6 : Sum (page 10177) 128 64 12930 := join (a:=128) (n:=32) (m:=32) (z:=9832) (w:=3098) p10177x4_5 p10177x5_6
private theorem p10177x6_7 : Sum (page 10177) 192 32 (-43039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10177x7_8 : Sum (page 10177) 224 9 24922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10177x6_8 : Sum (page 10177) 192 41 (-18117) := join (a:=192) (n:=32) (m:=9) (z:=(-43039)) (w:=24922) p10177x6_7 p10177x7_8
private theorem p10177x4_8 : Sum (page 10177) 128 105 (-5187) := join (a:=128) (n:=64) (m:=41) (z:=12930) (w:=(-18117)) p10177x4_6 p10177x6_8
private theorem p10177x0_8 : Sum (page 10177) 0 233 (-14712) := join (a:=0) (n:=128) (m:=105) (z:=(-9525)) (w:=(-5187)) p10177x0_4 p10177x4_8
private theorem r10177 : Mixed 10177 10178 := rect_one (certify (K:=411) (blocks:=233) (s:=328) (t:=(-14712)) (by decide +kernel) s10177x0_3 p10177x0_8 (by decide +kernel))
private theorem g10177 : Mixed 10178 10181 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s10181x0_1 : Sum (candidate 10181) 1 192 (-1485) := checked (by decide +kernel)
private theorem s10181x1_2 : Sum (candidate 10181) 193 192 2344 := checked (by decide +kernel)
private theorem s10181x2_3 : Sum (candidate 10181) 385 27 (-578) := checked (by decide +kernel)
private theorem s10181x1_3 : Sum (candidate 10181) 193 219 1766 := join (a:=193) (n:=192) (m:=27) (z:=2344) (w:=(-578)) s10181x1_2 s10181x2_3
private theorem s10181x0_3 : Sum (candidate 10181) 1 411 281 := join (a:=1) (n:=192) (m:=219) (z:=(-1485)) (w:=1766) s10181x0_1 s10181x1_3
private theorem p10181x0_1 : Sum (page 10181) 0 32 90473 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10181x1_2 : Sum (page 10181) 32 32 (-72898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10181x0_2 : Sum (page 10181) 0 64 17575 := join (a:=0) (n:=32) (m:=32) (z:=90473) (w:=(-72898)) p10181x0_1 p10181x1_2
private theorem p10181x2_3 : Sum (page 10181) 64 32 (-93160) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10181x3_4 : Sum (page 10181) 96 32 66078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10181x2_4 : Sum (page 10181) 64 64 (-27082) := join (a:=64) (n:=32) (m:=32) (z:=(-93160)) (w:=66078) p10181x2_3 p10181x3_4
private theorem p10181x0_4 : Sum (page 10181) 0 128 (-9507) := join (a:=0) (n:=64) (m:=64) (z:=17575) (w:=(-27082)) p10181x0_2 p10181x2_4
private theorem p10181x4_5 : Sum (page 10181) 128 32 9830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10181x5_6 : Sum (page 10181) 160 32 3132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10181x4_6 : Sum (page 10181) 128 64 12962 := join (a:=128) (n:=32) (m:=32) (z:=9830) (w:=3132) p10181x4_5 p10181x5_6
private theorem p10181x6_7 : Sum (page 10181) 192 32 (-43005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10181x7_8 : Sum (page 10181) 224 9 24885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10181x6_8 : Sum (page 10181) 192 41 (-18120) := join (a:=192) (n:=32) (m:=9) (z:=(-43005)) (w:=24885) p10181x6_7 p10181x7_8
private theorem p10181x4_8 : Sum (page 10181) 128 105 (-5158) := join (a:=128) (n:=64) (m:=41) (z:=12962) (w:=(-18120)) p10181x4_6 p10181x6_8
private theorem p10181x0_8 : Sum (page 10181) 0 233 (-14665) := join (a:=0) (n:=128) (m:=105) (z:=(-9507)) (w:=(-5158)) p10181x0_4 p10181x4_8
private theorem r10181 : Mixed 10181 10182 := rect_one (certify (K:=411) (blocks:=233) (s:=281) (t:=(-14665)) (by decide +kernel) s10181x0_3 p10181x0_8 (by decide +kernel))
private theorem g10181 : Mixed 10182 10193 := from_sparse (skip_interval (n:=11) (w:=0x4006020b8107a02018202202) (by decide +kernel))
private theorem s10193x0_1 : Sum (candidate 10193) 1 192 (-1592) := checked (by decide +kernel)
private theorem s10193x1_2 : Sum (candidate 10193) 193 192 2218 := checked (by decide +kernel)
private theorem s10193x2_3 : Sum (candidate 10193) 385 27 (-501) := checked (by decide +kernel)
private theorem s10193x1_3 : Sum (candidate 10193) 193 219 1717 := join (a:=193) (n:=192) (m:=27) (z:=2218) (w:=(-501)) s10193x1_2 s10193x2_3
private theorem s10193x0_3 : Sum (candidate 10193) 1 411 125 := join (a:=1) (n:=192) (m:=219) (z:=(-1592)) (w:=1717) s10193x0_1 s10193x1_3
private theorem p10193x0_1 : Sum (page 10193) 0 32 90380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10193x1_2 : Sum (page 10193) 32 32 (-72809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10193x0_2 : Sum (page 10193) 0 64 17571 := join (a:=0) (n:=32) (m:=32) (z:=90380) (w:=(-72809)) p10193x0_1 p10193x1_2
private theorem p10193x2_3 : Sum (page 10193) 64 32 (-92980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10193x3_4 : Sum (page 10193) 96 32 65941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10193x2_4 : Sum (page 10193) 64 64 (-27039) := join (a:=64) (n:=32) (m:=32) (z:=(-92980)) (w:=65941) p10193x2_3 p10193x3_4
private theorem p10193x0_4 : Sum (page 10193) 0 128 (-9468) := join (a:=0) (n:=64) (m:=64) (z:=17571) (w:=(-27039)) p10193x0_2 p10193x2_4
private theorem p10193x4_5 : Sum (page 10193) 128 32 9824 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10193x5_6 : Sum (page 10193) 160 32 3179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10193x4_6 : Sum (page 10193) 128 64 13003 := join (a:=128) (n:=32) (m:=32) (z:=9824) (w:=3179) p10193x4_5 p10193x5_6
private theorem p10193x6_7 : Sum (page 10193) 192 32 (-42910) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10193x7_8 : Sum (page 10193) 224 9 24866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10193x6_8 : Sum (page 10193) 192 41 (-18044) := join (a:=192) (n:=32) (m:=9) (z:=(-42910)) (w:=24866) p10193x6_7 p10193x7_8
private theorem p10193x4_8 : Sum (page 10193) 128 105 (-5041) := join (a:=128) (n:=64) (m:=41) (z:=13003) (w:=(-18044)) p10193x4_6 p10193x6_8
private theorem p10193x0_8 : Sum (page 10193) 0 233 (-14509) := join (a:=0) (n:=128) (m:=105) (z:=(-9468)) (w:=(-5041)) p10193x0_4 p10193x4_8
private theorem r10193 : Mixed 10193 10194 := rect_one (certify (K:=411) (blocks:=233) (s:=125) (t:=(-14509)) (by decide +kernel) s10193x0_3 p10193x0_8 (by decide +kernel))
private theorem g10193 : Mixed 10194 10201 := from_sparse (skip_interval (n:=7) (w:=0x200e02048100a02) (by decide +kernel))
private theorem s10201x0_1 : Sum (candidate 10201) 1 192 (-1556) := checked (by decide +kernel)
private theorem s10201x1_2 : Sum (candidate 10201) 193 192 2301 := checked (by decide +kernel)
private theorem s10201x2_3 : Sum (candidate 10201) 385 26 (-439) := checked (by decide +kernel)
private theorem s10201x1_3 : Sum (candidate 10201) 193 218 1862 := join (a:=193) (n:=192) (m:=26) (z:=2301) (w:=(-439)) s10201x1_2 s10201x2_3
private theorem s10201x0_3 : Sum (candidate 10201) 1 410 306 := join (a:=1) (n:=192) (m:=218) (z:=(-1556)) (w:=1862) s10201x0_1 s10201x1_3
private theorem p10201x0_1 : Sum (page 10201) 0 32 90283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10201x1_2 : Sum (page 10201) 32 32 (-72703) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10201x0_2 : Sum (page 10201) 0 64 17580 := join (a:=0) (n:=32) (m:=32) (z:=90283) (w:=(-72703)) p10201x0_1 p10201x1_2
private theorem p10201x2_3 : Sum (page 10201) 64 32 (-93012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10201x3_4 : Sum (page 10201) 96 32 65862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10201x2_4 : Sum (page 10201) 64 64 (-27150) := join (a:=64) (n:=32) (m:=32) (z:=(-93012)) (w:=65862) p10201x2_3 p10201x3_4
private theorem p10201x0_4 : Sum (page 10201) 0 128 (-9570) := join (a:=0) (n:=64) (m:=64) (z:=17580) (w:=(-27150)) p10201x0_2 p10201x2_4
private theorem p10201x4_5 : Sum (page 10201) 128 32 9724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10201x5_6 : Sum (page 10201) 160 32 3218 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10201x4_6 : Sum (page 10201) 128 64 12942 := join (a:=128) (n:=32) (m:=32) (z:=9724) (w:=3218) p10201x4_5 p10201x5_6
private theorem p10201x6_7 : Sum (page 10201) 192 32 (-42893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10201x7_8 : Sum (page 10201) 224 9 24866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10201x6_8 : Sum (page 10201) 192 41 (-18027) := join (a:=192) (n:=32) (m:=9) (z:=(-42893)) (w:=24866) p10201x6_7 p10201x7_8
private theorem p10201x4_8 : Sum (page 10201) 128 105 (-5085) := join (a:=128) (n:=64) (m:=41) (z:=12942) (w:=(-18027)) p10201x4_6 p10201x6_8
private theorem p10201x0_8 : Sum (page 10201) 0 233 (-14655) := join (a:=0) (n:=128) (m:=105) (z:=(-9570)) (w:=(-5085)) p10201x0_4 p10201x4_8
private theorem r10201 : Mixed 10201 10202 := rect_one (certify (K:=410) (blocks:=233) (s:=306) (t:=(-14655)) (by decide +kernel) s10201x0_3 p10201x0_8 (by decide +kernel))
private theorem g10201 : Mixed 10202 10211 := from_sparse (skip_interval (n:=9) (w:=0x2018807602028100602) (by decide +kernel))
private theorem s10211x0_1 : Sum (candidate 10211) 1 192 (-1837) := checked (by decide +kernel)
private theorem s10211x1_2 : Sum (candidate 10211) 193 192 2398 := checked (by decide +kernel)
private theorem s10211x2_3 : Sum (candidate 10211) 385 28 (-500) := checked (by decide +kernel)
private theorem s10211x1_3 : Sum (candidate 10211) 193 220 1898 := join (a:=193) (n:=192) (m:=28) (z:=2398) (w:=(-500)) s10211x1_2 s10211x2_3
private theorem s10211x0_3 : Sum (candidate 10211) 1 412 61 := join (a:=1) (n:=192) (m:=220) (z:=(-1837)) (w:=1898) s10211x0_1 s10211x1_3
private theorem p10211x0_1 : Sum (page 10211) 0 32 90306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10211x1_2 : Sum (page 10211) 32 32 (-72717) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10211x0_2 : Sum (page 10211) 0 64 17589 := join (a:=0) (n:=32) (m:=32) (z:=90306) (w:=(-72717)) p10211x0_1 p10211x1_2
private theorem p10211x2_3 : Sum (page 10211) 64 32 (-92860) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10211x3_4 : Sum (page 10211) 96 32 65887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10211x2_4 : Sum (page 10211) 64 64 (-26973) := join (a:=64) (n:=32) (m:=32) (z:=(-92860)) (w:=65887) p10211x2_3 p10211x3_4
private theorem p10211x0_4 : Sum (page 10211) 0 128 (-9384) := join (a:=0) (n:=64) (m:=64) (z:=17589) (w:=(-26973)) p10211x0_2 p10211x2_4
private theorem p10211x4_5 : Sum (page 10211) 128 32 9792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10211x5_6 : Sum (page 10211) 160 32 3198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10211x4_6 : Sum (page 10211) 128 64 12990 := join (a:=128) (n:=32) (m:=32) (z:=9792) (w:=3198) p10211x4_5 p10211x5_6
private theorem p10211x6_7 : Sum (page 10211) 192 32 (-42898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10211x7_8 : Sum (page 10211) 224 8 26460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10211x6_8 : Sum (page 10211) 192 40 (-16438) := join (a:=192) (n:=32) (m:=8) (z:=(-42898)) (w:=26460) p10211x6_7 p10211x7_8
private theorem p10211x4_8 : Sum (page 10211) 128 104 (-3448) := join (a:=128) (n:=64) (m:=40) (z:=12990) (w:=(-16438)) p10211x4_6 p10211x6_8
private theorem p10211x0_8 : Sum (page 10211) 0 232 (-12832) := join (a:=0) (n:=128) (m:=104) (z:=(-9384)) (w:=(-3448)) p10211x0_4 p10211x4_8
private theorem r10211 : Mixed 10211 10212 := rect_one (certify (K:=412) (blocks:=232) (s:=61) (t:=(-12832)) (by decide +kernel) s10211x0_3 p10211x0_8 (by decide +kernel))
private theorem g10211 : Mixed 10212 10223 := from_sparse (skip_interval (n:=11) (w:=0x80604058082208048080e04) (by decide +kernel))
private theorem s10223x0_1 : Sum (candidate 10223) 1 192 (-1746) := checked (by decide +kernel)
private theorem s10223x1_2 : Sum (candidate 10223) 193 192 2319 := checked (by decide +kernel)
private theorem s10223x2_3 : Sum (candidate 10223) 385 27 (-508) := checked (by decide +kernel)
private theorem s10223x1_3 : Sum (candidate 10223) 193 219 1811 := join (a:=193) (n:=192) (m:=27) (z:=2319) (w:=(-508)) s10223x1_2 s10223x2_3
private theorem s10223x0_3 : Sum (candidate 10223) 1 411 65 := join (a:=1) (n:=192) (m:=219) (z:=(-1746)) (w:=1811) s10223x0_1 s10223x1_3
private theorem p10223x0_1 : Sum (page 10223) 0 32 90116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10223x1_2 : Sum (page 10223) 32 32 (-72619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10223x0_2 : Sum (page 10223) 0 64 17497 := join (a:=0) (n:=32) (m:=32) (z:=90116) (w:=(-72619)) p10223x0_1 p10223x1_2
private theorem p10223x2_3 : Sum (page 10223) 64 32 (-92794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10223x3_4 : Sum (page 10223) 96 32 65798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10223x2_4 : Sum (page 10223) 64 64 (-26996) := join (a:=64) (n:=32) (m:=32) (z:=(-92794)) (w:=65798) p10223x2_3 p10223x3_4
private theorem p10223x0_4 : Sum (page 10223) 0 128 (-9499) := join (a:=0) (n:=64) (m:=64) (z:=17497) (w:=(-26996)) p10223x0_2 p10223x2_4
private theorem p10223x4_5 : Sum (page 10223) 128 32 9783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10223x5_6 : Sum (page 10223) 160 32 3254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10223x4_6 : Sum (page 10223) 128 64 13037 := join (a:=128) (n:=32) (m:=32) (z:=9783) (w:=3254) p10223x4_5 p10223x5_6
private theorem p10223x6_7 : Sum (page 10223) 192 32 (-42805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10223x7_8 : Sum (page 10223) 224 8 26462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10223x6_8 : Sum (page 10223) 192 40 (-16343) := join (a:=192) (n:=32) (m:=8) (z:=(-42805)) (w:=26462) p10223x6_7 p10223x7_8
private theorem p10223x4_8 : Sum (page 10223) 128 104 (-3306) := join (a:=128) (n:=64) (m:=40) (z:=13037) (w:=(-16343)) p10223x4_6 p10223x6_8
private theorem p10223x0_8 : Sum (page 10223) 0 232 (-12805) := join (a:=0) (n:=128) (m:=104) (z:=(-9499)) (w:=(-3306)) p10223x0_4 p10223x4_8
private theorem r10223 : Mixed 10223 10224 := rect_one (certify (K:=411) (blocks:=232) (s:=65) (t:=(-12805)) (by decide +kernel) s10223x0_3 p10223x0_8 (by decide +kernel))
private theorem g10223 : Mixed 10224 10243 := from_sparse (skip_interval (n:=19) (w:=0x86205018083a04028083608068086a04018083210) (by decide +kernel))
private theorem s10243x0_1 : Sum (candidate 10243) 1 192 (-1855) := checked (by decide +kernel)
private theorem s10243x1_2 : Sum (candidate 10243) 193 192 2319 := checked (by decide +kernel)
private theorem s10243x2_3 : Sum (candidate 10243) 385 26 (-435) := checked (by decide +kernel)
private theorem s10243x1_3 : Sum (candidate 10243) 193 218 1884 := join (a:=193) (n:=192) (m:=26) (z:=2319) (w:=(-435)) s10243x1_2 s10243x2_3
private theorem s10243x0_3 : Sum (candidate 10243) 1 410 29 := join (a:=1) (n:=192) (m:=218) (z:=(-1855)) (w:=1884) s10243x0_1 s10243x1_3
private theorem p10243x0_1 : Sum (page 10243) 0 32 89912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10243x1_2 : Sum (page 10243) 32 32 (-72415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10243x0_2 : Sum (page 10243) 0 64 17497 := join (a:=0) (n:=32) (m:=32) (z:=89912) (w:=(-72415)) p10243x0_1 p10243x1_2
private theorem p10243x2_3 : Sum (page 10243) 64 32 (-92567) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10243x3_4 : Sum (page 10243) 96 32 65685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10243x2_4 : Sum (page 10243) 64 64 (-26882) := join (a:=64) (n:=32) (m:=32) (z:=(-92567)) (w:=65685) p10243x2_3 p10243x3_4
private theorem p10243x0_4 : Sum (page 10243) 0 128 (-9385) := join (a:=0) (n:=64) (m:=64) (z:=17497) (w:=(-26882)) p10243x0_2 p10243x2_4
private theorem p10243x4_5 : Sum (page 10243) 128 32 9834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10243x5_6 : Sum (page 10243) 160 32 3230 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10243x4_6 : Sum (page 10243) 128 64 13064 := join (a:=128) (n:=32) (m:=32) (z:=9834) (w:=3230) p10243x4_5 p10243x5_6
private theorem p10243x6_7 : Sum (page 10243) 192 32 (-42804) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10243x7_8 : Sum (page 10243) 224 8 26387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10243x6_8 : Sum (page 10243) 192 40 (-16417) := join (a:=192) (n:=32) (m:=8) (z:=(-42804)) (w:=26387) p10243x6_7 p10243x7_8
private theorem p10243x4_8 : Sum (page 10243) 128 104 (-3353) := join (a:=128) (n:=64) (m:=40) (z:=13064) (w:=(-16417)) p10243x4_6 p10243x6_8
private theorem p10243x0_8 : Sum (page 10243) 0 232 (-12738) := join (a:=0) (n:=128) (m:=104) (z:=(-9385)) (w:=(-3353)) p10243x0_4 p10243x4_8
private theorem r10243 : Mixed 10243 10244 := rect_one (certify (K:=410) (blocks:=232) (s:=29) (t:=(-12738)) (by decide +kernel) s10243x0_3 p10243x0_8 (by decide +kernel))
private theorem g10243 : Mixed 10244 10247 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s10247x0_1 : Sum (candidate 10247) 1 192 (-1887) := checked (by decide +kernel)
private theorem s10247x1_2 : Sum (candidate 10247) 193 192 2542 := checked (by decide +kernel)
private theorem s10247x2_3 : Sum (candidate 10247) 385 26 (-450) := checked (by decide +kernel)
private theorem s10247x1_3 : Sum (candidate 10247) 193 218 2092 := join (a:=193) (n:=192) (m:=26) (z:=2542) (w:=(-450)) s10247x1_2 s10247x2_3
private theorem s10247x0_3 : Sum (candidate 10247) 1 410 205 := join (a:=1) (n:=192) (m:=218) (z:=(-1887)) (w:=2092) s10247x0_1 s10247x1_3
private theorem p10247x0_1 : Sum (page 10247) 0 32 89924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10247x1_2 : Sum (page 10247) 32 32 (-72409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10247x0_2 : Sum (page 10247) 0 64 17515 := join (a:=0) (n:=32) (m:=32) (z:=89924) (w:=(-72409)) p10247x0_1 p10247x1_2
private theorem p10247x2_3 : Sum (page 10247) 64 32 (-92520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10247x3_4 : Sum (page 10247) 96 32 65593 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10247x2_4 : Sum (page 10247) 64 64 (-26927) := join (a:=64) (n:=32) (m:=32) (z:=(-92520)) (w:=65593) p10247x2_3 p10247x3_4
private theorem p10247x0_4 : Sum (page 10247) 0 128 (-9412) := join (a:=0) (n:=64) (m:=64) (z:=17515) (w:=(-26927)) p10247x0_2 p10247x2_4
private theorem p10247x4_5 : Sum (page 10247) 128 32 9662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10247x5_6 : Sum (page 10247) 160 32 3160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10247x4_6 : Sum (page 10247) 128 64 12822 := join (a:=128) (n:=32) (m:=32) (z:=9662) (w:=3160) p10247x4_5 p10247x5_6
private theorem p10247x6_7 : Sum (page 10247) 192 32 (-42726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10247x7_8 : Sum (page 10247) 224 8 26402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10247x6_8 : Sum (page 10247) 192 40 (-16324) := join (a:=192) (n:=32) (m:=8) (z:=(-42726)) (w:=26402) p10247x6_7 p10247x7_8
private theorem p10247x4_8 : Sum (page 10247) 128 104 (-3502) := join (a:=128) (n:=64) (m:=40) (z:=12822) (w:=(-16324)) p10247x4_6 p10247x6_8
private theorem p10247x0_8 : Sum (page 10247) 0 232 (-12914) := join (a:=0) (n:=128) (m:=104) (z:=(-9412)) (w:=(-3502)) p10247x0_4 p10247x4_8
private theorem r10247 : Mixed 10247 10248 := rect_one (certify (K:=410) (blocks:=232) (s:=205) (t:=(-12914)) (by decide +kernel) s10247x0_3 p10247x0_8 (by decide +kernel))
private theorem g10247 : Mixed 10248 10253 := from_sparse (skip_interval (n:=5) (w:=0x4048084a08) (by decide +kernel))
private theorem s10253x0_1 : Sum (candidate 10253) 1 192 (-1784) := checked (by decide +kernel)
private theorem s10253x1_2 : Sum (candidate 10253) 193 192 2445 := checked (by decide +kernel)
private theorem s10253x2_3 : Sum (candidate 10253) 385 26 (-466) := checked (by decide +kernel)
private theorem s10253x1_3 : Sum (candidate 10253) 193 218 1979 := join (a:=193) (n:=192) (m:=26) (z:=2445) (w:=(-466)) s10253x1_2 s10253x2_3
private theorem s10253x0_3 : Sum (candidate 10253) 1 410 195 := join (a:=1) (n:=192) (m:=218) (z:=(-1784)) (w:=1979) s10253x0_1 s10253x1_3
private theorem p10253x0_1 : Sum (page 10253) 0 32 89798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10253x1_2 : Sum (page 10253) 32 32 (-72354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10253x0_2 : Sum (page 10253) 0 64 17444 := join (a:=0) (n:=32) (m:=32) (z:=89798) (w:=(-72354)) p10253x0_1 p10253x1_2
private theorem p10253x2_3 : Sum (page 10253) 64 32 (-92493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10253x3_4 : Sum (page 10253) 96 32 65636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10253x2_4 : Sum (page 10253) 64 64 (-26857) := join (a:=64) (n:=32) (m:=32) (z:=(-92493)) (w:=65636) p10253x2_3 p10253x3_4
private theorem p10253x0_4 : Sum (page 10253) 0 128 (-9413) := join (a:=0) (n:=64) (m:=64) (z:=17444) (w:=(-26857)) p10253x0_2 p10253x2_4
private theorem p10253x4_5 : Sum (page 10253) 128 32 9738 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10253x5_6 : Sum (page 10253) 160 32 3123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10253x4_6 : Sum (page 10253) 128 64 12861 := join (a:=128) (n:=32) (m:=32) (z:=9738) (w:=3123) p10253x4_5 p10253x5_6
private theorem p10253x6_7 : Sum (page 10253) 192 32 (-42675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10253x7_8 : Sum (page 10253) 224 8 26323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10253x6_8 : Sum (page 10253) 192 40 (-16352) := join (a:=192) (n:=32) (m:=8) (z:=(-42675)) (w:=26323) p10253x6_7 p10253x7_8
private theorem p10253x4_8 : Sum (page 10253) 128 104 (-3491) := join (a:=128) (n:=64) (m:=40) (z:=12861) (w:=(-16352)) p10253x4_6 p10253x6_8
private theorem p10253x0_8 : Sum (page 10253) 0 232 (-12904) := join (a:=0) (n:=128) (m:=104) (z:=(-9413)) (w:=(-3491)) p10253x0_4 p10253x4_8
private theorem r10253 : Mixed 10253 10254 := rect_one (certify (K:=410) (blocks:=232) (s:=195) (t:=(-12904)) (by decide +kernel) s10253x0_3 p10253x0_8 (by decide +kernel))
private theorem g10253 : Mixed 10254 10259 := from_sparse (skip_interval (n:=5) (w:=0x2018400a02) (by decide +kernel))
private theorem s10259x0_1 : Sum (candidate 10259) 1 192 (-1626) := checked (by decide +kernel)
private theorem s10259x1_2 : Sum (candidate 10259) 193 192 2235 := checked (by decide +kernel)
private theorem s10259x2_3 : Sum (candidate 10259) 385 26 (-500) := checked (by decide +kernel)
private theorem s10259x1_3 : Sum (candidate 10259) 193 218 1735 := join (a:=193) (n:=192) (m:=26) (z:=2235) (w:=(-500)) s10259x1_2 s10259x2_3
private theorem s10259x0_3 : Sum (candidate 10259) 1 410 109 := join (a:=1) (n:=192) (m:=218) (z:=(-1626)) (w:=1735) s10259x0_1 s10259x1_3
private theorem p10259x0_1 : Sum (page 10259) 0 32 89755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10259x1_2 : Sum (page 10259) 32 32 (-72359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10259x0_2 : Sum (page 10259) 0 64 17396 := join (a:=0) (n:=32) (m:=32) (z:=89755) (w:=(-72359)) p10259x0_1 p10259x1_2
private theorem p10259x2_3 : Sum (page 10259) 64 32 (-92369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10259x3_4 : Sum (page 10259) 96 32 65518 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10259x2_4 : Sum (page 10259) 64 64 (-26851) := join (a:=64) (n:=32) (m:=32) (z:=(-92369)) (w:=65518) p10259x2_3 p10259x3_4
private theorem p10259x0_4 : Sum (page 10259) 0 128 (-9455) := join (a:=0) (n:=64) (m:=64) (z:=17396) (w:=(-26851)) p10259x0_2 p10259x2_4
private theorem p10259x4_5 : Sum (page 10259) 128 32 9776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10259x5_6 : Sum (page 10259) 160 32 3191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10259x4_6 : Sum (page 10259) 128 64 12967 := join (a:=128) (n:=32) (m:=32) (z:=9776) (w:=3191) p10259x4_5 p10259x5_6
private theorem p10259x6_7 : Sum (page 10259) 192 32 (-42671) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10259x7_8 : Sum (page 10259) 224 8 26341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10259x6_8 : Sum (page 10259) 192 40 (-16330) := join (a:=192) (n:=32) (m:=8) (z:=(-42671)) (w:=26341) p10259x6_7 p10259x7_8
private theorem p10259x4_8 : Sum (page 10259) 128 104 (-3363) := join (a:=128) (n:=64) (m:=40) (z:=12967) (w:=(-16330)) p10259x4_6 p10259x6_8
private theorem p10259x0_8 : Sum (page 10259) 0 232 (-12818) := join (a:=0) (n:=128) (m:=104) (z:=(-9455)) (w:=(-3363)) p10259x0_4 p10259x4_8
private theorem r10259 : Mixed 10259 10260 := rect_one (certify (K:=410) (blocks:=232) (s:=109) (t:=(-12818)) (by decide +kernel) s10259x0_3 p10259x0_8 (by decide +kernel))
private theorem g10259 : Mixed 10260 10267 := from_sparse (skip_interval (n:=7) (w:=0x80a08018083e04) (by decide +kernel))
private theorem s10267x0_1 : Sum (candidate 10267) 1 192 (-1965) := checked (by decide +kernel)
private theorem s10267x1_2 : Sum (candidate 10267) 193 192 2584 := checked (by decide +kernel)
private theorem s10267x2_3 : Sum (candidate 10267) 385 25 (-408) := checked (by decide +kernel)
private theorem s10267x1_3 : Sum (candidate 10267) 193 217 2176 := join (a:=193) (n:=192) (m:=25) (z:=2584) (w:=(-408)) s10267x1_2 s10267x2_3
private theorem s10267x0_3 : Sum (candidate 10267) 1 409 211 := join (a:=1) (n:=192) (m:=217) (z:=(-1965)) (w:=2176) s10267x0_1 s10267x1_3
private theorem p10267x0_1 : Sum (page 10267) 0 32 89687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10267x1_2 : Sum (page 10267) 32 32 (-72271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10267x0_2 : Sum (page 10267) 0 64 17416 := join (a:=0) (n:=32) (m:=32) (z:=89687) (w:=(-72271)) p10267x0_1 p10267x1_2
private theorem p10267x2_3 : Sum (page 10267) 64 32 (-92333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10267x3_4 : Sum (page 10267) 96 32 65520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10267x2_4 : Sum (page 10267) 64 64 (-26813) := join (a:=64) (n:=32) (m:=32) (z:=(-92333)) (w:=65520) p10267x2_3 p10267x3_4
private theorem p10267x0_4 : Sum (page 10267) 0 128 (-9397) := join (a:=0) (n:=64) (m:=64) (z:=17416) (w:=(-26813)) p10267x0_2 p10267x2_4
private theorem p10267x4_5 : Sum (page 10267) 128 32 9696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10267x5_6 : Sum (page 10267) 160 32 3125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10267x4_6 : Sum (page 10267) 128 64 12821 := join (a:=128) (n:=32) (m:=32) (z:=9696) (w:=3125) p10267x4_5 p10267x5_6
private theorem p10267x6_7 : Sum (page 10267) 192 32 (-42626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10267x7_8 : Sum (page 10267) 224 8 26313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10267x6_8 : Sum (page 10267) 192 40 (-16313) := join (a:=192) (n:=32) (m:=8) (z:=(-42626)) (w:=26313) p10267x6_7 p10267x7_8
private theorem p10267x4_8 : Sum (page 10267) 128 104 (-3492) := join (a:=128) (n:=64) (m:=40) (z:=12821) (w:=(-16313)) p10267x4_6 p10267x6_8
private theorem p10267x0_8 : Sum (page 10267) 0 232 (-12889) := join (a:=0) (n:=128) (m:=104) (z:=(-9397)) (w:=(-3492)) p10267x0_4 p10267x4_8
private theorem r10267 : Mixed 10267 10268 := rect_one (certify (K:=409) (blocks:=232) (s:=211) (t:=(-12889)) (by decide +kernel) s10267x0_3 p10267x0_8 (by decide +kernel))
private theorem g10267 : Mixed 10268 10271 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s10271x0_1 : Sum (candidate 10271) 1 192 (-1843) := checked (by decide +kernel)
private theorem s10271x1_2 : Sum (candidate 10271) 193 192 2476 := checked (by decide +kernel)
private theorem s10271x2_3 : Sum (candidate 10271) 385 25 (-448) := checked (by decide +kernel)
private theorem s10271x1_3 : Sum (candidate 10271) 193 217 2028 := join (a:=193) (n:=192) (m:=25) (z:=2476) (w:=(-448)) s10271x1_2 s10271x2_3
private theorem s10271x0_3 : Sum (candidate 10271) 1 409 185 := join (a:=1) (n:=192) (m:=217) (z:=(-1843)) (w:=2028) s10271x0_1 s10271x1_3
private theorem p10271x0_1 : Sum (page 10271) 0 32 89663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10271x1_2 : Sum (page 10271) 32 32 (-72217) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10271x0_2 : Sum (page 10271) 0 64 17446 := join (a:=0) (n:=32) (m:=32) (z:=89663) (w:=(-72217)) p10271x0_1 p10271x1_2
private theorem p10271x2_3 : Sum (page 10271) 64 32 (-92267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10271x3_4 : Sum (page 10271) 96 32 65401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10271x2_4 : Sum (page 10271) 64 64 (-26866) := join (a:=64) (n:=32) (m:=32) (z:=(-92267)) (w:=65401) p10271x2_3 p10271x3_4
private theorem p10271x0_4 : Sum (page 10271) 0 128 (-9420) := join (a:=0) (n:=64) (m:=64) (z:=17446) (w:=(-26866)) p10271x0_2 p10271x2_4
private theorem p10271x4_5 : Sum (page 10271) 128 32 9740 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10271x5_6 : Sum (page 10271) 160 32 3097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10271x4_6 : Sum (page 10271) 128 64 12837 := join (a:=128) (n:=32) (m:=32) (z:=9740) (w:=3097) p10271x4_5 p10271x5_6
private theorem p10271x6_7 : Sum (page 10271) 192 32 (-42621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10271x7_8 : Sum (page 10271) 224 8 26341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10271x6_8 : Sum (page 10271) 192 40 (-16280) := join (a:=192) (n:=32) (m:=8) (z:=(-42621)) (w:=26341) p10271x6_7 p10271x7_8
private theorem p10271x4_8 : Sum (page 10271) 128 104 (-3443) := join (a:=128) (n:=64) (m:=40) (z:=12837) (w:=(-16280)) p10271x4_6 p10271x6_8
private theorem p10271x0_8 : Sum (page 10271) 0 232 (-12863) := join (a:=0) (n:=128) (m:=104) (z:=(-9420)) (w:=(-3443)) p10271x0_4 p10271x4_8
private theorem r10271 : Mixed 10271 10272 := rect_one (certify (K:=409) (blocks:=232) (s:=185) (t:=(-12863)) (by decide +kernel) s10271x0_3 p10271x0_8 (by decide +kernel))
private theorem g10271 : Mixed 10272 10273 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s10273x0_1 : Sum (candidate 10273) 1 192 (-1885) := checked (by decide +kernel)
private theorem s10273x1_2 : Sum (candidate 10273) 193 192 2495 := checked (by decide +kernel)
private theorem s10273x2_3 : Sum (candidate 10273) 385 25 (-456) := checked (by decide +kernel)
private theorem s10273x1_3 : Sum (candidate 10273) 193 217 2039 := join (a:=193) (n:=192) (m:=25) (z:=2495) (w:=(-456)) s10273x1_2 s10273x2_3
private theorem s10273x0_3 : Sum (candidate 10273) 1 409 154 := join (a:=1) (n:=192) (m:=217) (z:=(-1885)) (w:=2039) s10273x0_1 s10273x1_3
private theorem p10273x0_1 : Sum (page 10273) 0 32 89733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10273x1_2 : Sum (page 10273) 32 32 (-72283) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10273x0_2 : Sum (page 10273) 0 64 17450 := join (a:=0) (n:=32) (m:=32) (z:=89733) (w:=(-72283)) p10273x0_1 p10273x1_2
private theorem p10273x2_3 : Sum (page 10273) 64 32 (-92310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10273x3_4 : Sum (page 10273) 96 32 65423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10273x2_4 : Sum (page 10273) 64 64 (-26887) := join (a:=64) (n:=32) (m:=32) (z:=(-92310)) (w:=65423) p10273x2_3 p10273x3_4
private theorem p10273x0_4 : Sum (page 10273) 0 128 (-9437) := join (a:=0) (n:=64) (m:=64) (z:=17450) (w:=(-26887)) p10273x0_2 p10273x2_4
private theorem p10273x4_5 : Sum (page 10273) 128 32 9754 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10273x5_6 : Sum (page 10273) 160 32 3129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10273x4_6 : Sum (page 10273) 128 64 12883 := join (a:=128) (n:=32) (m:=32) (z:=9754) (w:=3129) p10273x4_5 p10273x5_6
private theorem p10273x6_7 : Sum (page 10273) 192 32 (-42600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10273x7_8 : Sum (page 10273) 224 8 26322 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10273x6_8 : Sum (page 10273) 192 40 (-16278) := join (a:=192) (n:=32) (m:=8) (z:=(-42600)) (w:=26322) p10273x6_7 p10273x7_8
private theorem p10273x4_8 : Sum (page 10273) 128 104 (-3395) := join (a:=128) (n:=64) (m:=40) (z:=12883) (w:=(-16278)) p10273x4_6 p10273x6_8
private theorem p10273x0_8 : Sum (page 10273) 0 232 (-12832) := join (a:=0) (n:=128) (m:=104) (z:=(-9437)) (w:=(-3395)) p10273x0_4 p10273x4_8
private theorem r10273 : Mixed 10273 10274 := rect_one (certify (K:=409) (blocks:=232) (s:=154) (t:=(-12832)) (by decide +kernel) s10273x0_3 p10273x0_8 (by decide +kernel))
private theorem g10273 : Mixed 10274 10289 := from_sparse (skip_interval (n:=15) (w:=0x40a202028100e02018202602158100602) (by decide +kernel))
private theorem s10289x0_1 : Sum (candidate 10289) 1 192 (-1700) := checked (by decide +kernel)
private theorem s10289x1_2 : Sum (candidate 10289) 193 192 2310 := checked (by decide +kernel)
private theorem s10289x2_3 : Sum (candidate 10289) 385 25 (-461) := checked (by decide +kernel)
private theorem s10289x1_3 : Sum (candidate 10289) 193 217 1849 := join (a:=193) (n:=192) (m:=25) (z:=2310) (w:=(-461)) s10289x1_2 s10289x2_3
private theorem s10289x0_3 : Sum (candidate 10289) 1 409 149 := join (a:=1) (n:=192) (m:=217) (z:=(-1700)) (w:=1849) s10289x0_1 s10289x1_3
private theorem p10289x0_1 : Sum (page 10289) 0 32 89522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10289x1_2 : Sum (page 10289) 32 32 (-72150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10289x0_2 : Sum (page 10289) 0 64 17372 := join (a:=0) (n:=32) (m:=32) (z:=89522) (w:=(-72150)) p10289x0_1 p10289x1_2
private theorem p10289x2_3 : Sum (page 10289) 64 32 (-92119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10289x3_4 : Sum (page 10289) 96 32 65383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10289x2_4 : Sum (page 10289) 64 64 (-26736) := join (a:=64) (n:=32) (m:=32) (z:=(-92119)) (w:=65383) p10289x2_3 p10289x3_4
private theorem p10289x0_4 : Sum (page 10289) 0 128 (-9364) := join (a:=0) (n:=64) (m:=64) (z:=17372) (w:=(-26736)) p10289x0_2 p10289x2_4
private theorem p10289x4_5 : Sum (page 10289) 128 32 9721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10289x5_6 : Sum (page 10289) 160 32 3148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10289x4_6 : Sum (page 10289) 128 64 12869 := join (a:=128) (n:=32) (m:=32) (z:=9721) (w:=3148) p10289x4_5 p10289x5_6
private theorem p10289x6_7 : Sum (page 10289) 192 32 (-42580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10289x7_8 : Sum (page 10289) 224 8 26248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10289x6_8 : Sum (page 10289) 192 40 (-16332) := join (a:=192) (n:=32) (m:=8) (z:=(-42580)) (w:=26248) p10289x6_7 p10289x7_8
private theorem p10289x4_8 : Sum (page 10289) 128 104 (-3463) := join (a:=128) (n:=64) (m:=40) (z:=12869) (w:=(-16332)) p10289x4_6 p10289x6_8
private theorem p10289x0_8 : Sum (page 10289) 0 232 (-12827) := join (a:=0) (n:=128) (m:=104) (z:=(-9364)) (w:=(-3463)) p10289x0_4 p10289x4_8
private theorem r10289 : Mixed 10289 10290 := rect_one (certify (K:=409) (blocks:=232) (s:=149) (t:=(-12827)) (by decide +kernel) s10289x0_3 p10289x0_8 (by decide +kernel))
private theorem g10289 : Mixed 10290 10301 := from_sparse (skip_interval (n:=11) (w:=0x100602038200a02018105202) (by decide +kernel))
private theorem s10301x0_1 : Sum (candidate 10301) 1 192 (-1886) := checked (by decide +kernel)
private theorem s10301x1_2 : Sum (candidate 10301) 193 192 2521 := checked (by decide +kernel)
private theorem s10301x2_3 : Sum (candidate 10301) 385 26 (-540) := checked (by decide +kernel)
private theorem s10301x1_3 : Sum (candidate 10301) 193 218 1981 := join (a:=193) (n:=192) (m:=26) (z:=2521) (w:=(-540)) s10301x1_2 s10301x2_3
private theorem s10301x0_3 : Sum (candidate 10301) 1 410 95 := join (a:=1) (n:=192) (m:=218) (z:=(-1886)) (w:=1981) s10301x0_1 s10301x1_3
private theorem p10301x0_1 : Sum (page 10301) 0 32 89437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10301x1_2 : Sum (page 10301) 32 32 (-72037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10301x0_2 : Sum (page 10301) 0 64 17400 := join (a:=0) (n:=32) (m:=32) (z:=89437) (w:=(-72037)) p10301x0_1 p10301x1_2
private theorem p10301x2_3 : Sum (page 10301) 64 32 (-92071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10301x3_4 : Sum (page 10301) 96 32 65300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10301x2_4 : Sum (page 10301) 64 64 (-26771) := join (a:=64) (n:=32) (m:=32) (z:=(-92071)) (w:=65300) p10301x2_3 p10301x3_4
private theorem p10301x0_4 : Sum (page 10301) 0 128 (-9371) := join (a:=0) (n:=64) (m:=64) (z:=17400) (w:=(-26771)) p10301x0_2 p10301x2_4
private theorem p10301x4_5 : Sum (page 10301) 128 32 9702 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10301x5_6 : Sum (page 10301) 160 32 3096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10301x4_6 : Sum (page 10301) 128 64 12798 := join (a:=128) (n:=32) (m:=32) (z:=9702) (w:=3096) p10301x4_5 p10301x5_6
private theorem p10301x6_7 : Sum (page 10301) 192 32 (-42461) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10301x7_8 : Sum (page 10301) 224 7 22950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10301x6_8 : Sum (page 10301) 192 39 (-19511) := join (a:=192) (n:=32) (m:=7) (z:=(-42461)) (w:=22950) p10301x6_7 p10301x7_8
private theorem p10301x4_8 : Sum (page 10301) 128 103 (-6713) := join (a:=128) (n:=64) (m:=39) (z:=12798) (w:=(-19511)) p10301x4_6 p10301x6_8
private theorem p10301x0_8 : Sum (page 10301) 0 231 (-16084) := join (a:=0) (n:=128) (m:=103) (z:=(-9371)) (w:=(-6713)) p10301x0_4 p10301x4_8
private theorem r10301 : Mixed 10301 10302 := rect_one (certify (K:=410) (blocks:=231) (s:=95) (t:=(-16084)) (by decide +kernel) s10301x0_3 p10301x0_8 (by decide +kernel))
private theorem g10301 : Mixed 10302 10303 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s10303x0_1 : Sum (candidate 10303) 1 192 (-1853) := checked (by decide +kernel)
private theorem s10303x1_2 : Sum (candidate 10303) 193 192 2518 := checked (by decide +kernel)
private theorem s10303x2_3 : Sum (candidate 10303) 385 26 (-553) := checked (by decide +kernel)
private theorem s10303x1_3 : Sum (candidate 10303) 193 218 1965 := join (a:=193) (n:=192) (m:=26) (z:=2518) (w:=(-553)) s10303x1_2 s10303x2_3
private theorem s10303x0_3 : Sum (candidate 10303) 1 410 112 := join (a:=1) (n:=192) (m:=218) (z:=(-1853)) (w:=1965) s10303x0_1 s10303x1_3
private theorem p10303x0_1 : Sum (page 10303) 0 32 89403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10303x1_2 : Sum (page 10303) 32 32 (-72030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10303x0_2 : Sum (page 10303) 0 64 17373 := join (a:=0) (n:=32) (m:=32) (z:=89403) (w:=(-72030)) p10303x0_1 p10303x1_2
private theorem p10303x2_3 : Sum (page 10303) 64 32 (-91994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10303x3_4 : Sum (page 10303) 96 32 65272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10303x2_4 : Sum (page 10303) 64 64 (-26722) := join (a:=64) (n:=32) (m:=32) (z:=(-91994)) (w:=65272) p10303x2_3 p10303x3_4
private theorem p10303x0_4 : Sum (page 10303) 0 128 (-9349) := join (a:=0) (n:=64) (m:=64) (z:=17373) (w:=(-26722)) p10303x0_2 p10303x2_4
private theorem p10303x4_5 : Sum (page 10303) 128 32 9681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10303x5_6 : Sum (page 10303) 160 32 3113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10303x4_6 : Sum (page 10303) 128 64 12794 := join (a:=128) (n:=32) (m:=32) (z:=9681) (w:=3113) p10303x4_5 p10303x5_6
private theorem p10303x6_7 : Sum (page 10303) 192 32 (-42477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10303x7_8 : Sum (page 10303) 224 7 22931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10303x6_8 : Sum (page 10303) 192 39 (-19546) := join (a:=192) (n:=32) (m:=7) (z:=(-42477)) (w:=22931) p10303x6_7 p10303x7_8
private theorem p10303x4_8 : Sum (page 10303) 128 103 (-6752) := join (a:=128) (n:=64) (m:=39) (z:=12794) (w:=(-19546)) p10303x4_6 p10303x6_8
private theorem p10303x0_8 : Sum (page 10303) 0 231 (-16101) := join (a:=0) (n:=128) (m:=103) (z:=(-9349)) (w:=(-6752)) p10303x0_4 p10303x4_8
private theorem r10303 : Mixed 10303 10304 := rect_one (certify (K:=410) (blocks:=231) (s:=112) (t:=(-16101)) (by decide +kernel) s10303x0_3 p10303x0_8 (by decide +kernel))
private theorem g10303 : Mixed 10304 10313 := from_sparse (skip_interval (n:=9) (w:=0x8018087a04058081240) (by decide +kernel))
private theorem s10313x0_1 : Sum (candidate 10313) 1 192 (-1814) := checked (by decide +kernel)
private theorem s10313x1_2 : Sum (candidate 10313) 193 192 2472 := checked (by decide +kernel)
private theorem s10313x2_3 : Sum (candidate 10313) 385 25 (-484) := checked (by decide +kernel)
private theorem s10313x1_3 : Sum (candidate 10313) 193 217 1988 := join (a:=193) (n:=192) (m:=25) (z:=2472) (w:=(-484)) s10313x1_2 s10313x2_3
private theorem s10313x0_3 : Sum (candidate 10313) 1 409 174 := join (a:=1) (n:=192) (m:=217) (z:=(-1814)) (w:=1988) s10313x0_1 s10313x1_3
private theorem p10313x0_1 : Sum (page 10313) 0 32 89334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10313x1_2 : Sum (page 10313) 32 32 (-72028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10313x0_2 : Sum (page 10313) 0 64 17306 := join (a:=0) (n:=32) (m:=32) (z:=89334) (w:=(-72028)) p10313x0_1 p10313x1_2
private theorem p10313x2_3 : Sum (page 10313) 64 32 (-91919) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10313x3_4 : Sum (page 10313) 96 32 65190 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10313x2_4 : Sum (page 10313) 64 64 (-26729) := join (a:=64) (n:=32) (m:=32) (z:=(-91919)) (w:=65190) p10313x2_3 p10313x3_4
private theorem p10313x0_4 : Sum (page 10313) 0 128 (-9423) := join (a:=0) (n:=64) (m:=64) (z:=17306) (w:=(-26729)) p10313x0_2 p10313x2_4
private theorem p10313x4_5 : Sum (page 10313) 128 32 9724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10313x5_6 : Sum (page 10313) 160 32 3156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10313x4_6 : Sum (page 10313) 128 64 12880 := join (a:=128) (n:=32) (m:=32) (z:=9724) (w:=3156) p10313x4_5 p10313x5_6
private theorem p10313x6_7 : Sum (page 10313) 192 32 (-42505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10313x7_8 : Sum (page 10313) 224 7 22924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10313x6_8 : Sum (page 10313) 192 39 (-19581) := join (a:=192) (n:=32) (m:=7) (z:=(-42505)) (w:=22924) p10313x6_7 p10313x7_8
private theorem p10313x4_8 : Sum (page 10313) 128 103 (-6701) := join (a:=128) (n:=64) (m:=39) (z:=12880) (w:=(-19581)) p10313x4_6 p10313x6_8
private theorem p10313x0_8 : Sum (page 10313) 0 231 (-16124) := join (a:=0) (n:=128) (m:=103) (z:=(-9423)) (w:=(-6701)) p10313x0_4 p10313x4_8
private theorem r10313 : Mixed 10313 10314 := rect_one (certify (K:=409) (blocks:=231) (s:=174) (t:=(-16124)) (by decide +kernel) s10313x0_3 p10313x0_8 (by decide +kernel))
private theorem g10313 : Mixed 10314 10321 := from_sparse (skip_interval (n:=7) (w:=0x402202018100a02) (by decide +kernel))
private theorem s10321x0_1 : Sum (candidate 10321) 1 192 (-1923) := checked (by decide +kernel)
private theorem s10321x1_2 : Sum (candidate 10321) 193 192 2453 := checked (by decide +kernel)
private theorem s10321x2_3 : Sum (candidate 10321) 385 25 (-475) := checked (by decide +kernel)
private theorem s10321x1_3 : Sum (candidate 10321) 193 217 1978 := join (a:=193) (n:=192) (m:=25) (z:=2453) (w:=(-475)) s10321x1_2 s10321x2_3
private theorem s10321x0_3 : Sum (candidate 10321) 1 409 55 := join (a:=1) (n:=192) (m:=217) (z:=(-1923)) (w:=1978) s10321x0_1 s10321x1_3
private theorem p10321x0_1 : Sum (page 10321) 0 32 89207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10321x1_2 : Sum (page 10321) 32 32 (-71860) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10321x0_2 : Sum (page 10321) 0 64 17347 := join (a:=0) (n:=32) (m:=32) (z:=89207) (w:=(-71860)) p10321x0_1 p10321x1_2
private theorem p10321x2_3 : Sum (page 10321) 64 32 (-91808) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10321x3_4 : Sum (page 10321) 96 32 65173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10321x2_4 : Sum (page 10321) 64 64 (-26635) := join (a:=64) (n:=32) (m:=32) (z:=(-91808)) (w:=65173) p10321x2_3 p10321x3_4
private theorem p10321x0_4 : Sum (page 10321) 0 128 (-9288) := join (a:=0) (n:=64) (m:=64) (z:=17347) (w:=(-26635)) p10321x0_2 p10321x2_4
private theorem p10321x4_5 : Sum (page 10321) 128 32 9643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10321x5_6 : Sum (page 10321) 160 32 3059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10321x4_6 : Sum (page 10321) 128 64 12702 := join (a:=128) (n:=32) (m:=32) (z:=9643) (w:=3059) p10321x4_5 p10321x5_6
private theorem p10321x6_7 : Sum (page 10321) 192 32 (-42366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10321x7_8 : Sum (page 10321) 224 7 22947 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10321x6_8 : Sum (page 10321) 192 39 (-19419) := join (a:=192) (n:=32) (m:=7) (z:=(-42366)) (w:=22947) p10321x6_7 p10321x7_8
private theorem p10321x4_8 : Sum (page 10321) 128 103 (-6717) := join (a:=128) (n:=64) (m:=39) (z:=12702) (w:=(-19419)) p10321x4_6 p10321x6_8
private theorem p10321x0_8 : Sum (page 10321) 0 231 (-16005) := join (a:=0) (n:=128) (m:=103) (z:=(-9288)) (w:=(-6717)) p10321x0_4 p10321x4_8
private theorem r10321 : Mixed 10321 10322 := rect_one (certify (K:=409) (blocks:=231) (s:=55) (t:=(-16005)) (by decide +kernel) s10321x0_3 p10321x0_8 (by decide +kernel))
private theorem g10321 : Mixed 10322 10331 := from_sparse (skip_interval (n:=9) (w:=0x2018202e020c8101202) (by decide +kernel))
private theorem s10331x0_1 : Sum (candidate 10331) 1 192 (-1760) := checked (by decide +kernel)
private theorem s10331x1_2 : Sum (candidate 10331) 193 192 2389 := checked (by decide +kernel)
private theorem s10331x2_3 : Sum (candidate 10331) 385 25 (-508) := checked (by decide +kernel)
private theorem s10331x1_3 : Sum (candidate 10331) 193 217 1881 := join (a:=193) (n:=192) (m:=25) (z:=2389) (w:=(-508)) s10331x1_2 s10331x2_3
private theorem s10331x0_3 : Sum (candidate 10331) 1 409 121 := join (a:=1) (n:=192) (m:=217) (z:=(-1760)) (w:=1881) s10331x0_1 s10331x1_3
private theorem p10331x0_1 : Sum (page 10331) 0 32 89134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10331x1_2 : Sum (page 10331) 32 32 (-71818) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10331x0_2 : Sum (page 10331) 0 64 17316 := join (a:=0) (n:=32) (m:=32) (z:=89134) (w:=(-71818)) p10331x0_1 p10331x1_2
private theorem p10331x2_3 : Sum (page 10331) 64 32 (-91704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10331x3_4 : Sum (page 10331) 96 32 65110 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10331x2_4 : Sum (page 10331) 64 64 (-26594) := join (a:=64) (n:=32) (m:=32) (z:=(-91704)) (w:=65110) p10331x2_3 p10331x3_4
private theorem p10331x0_4 : Sum (page 10331) 0 128 (-9278) := join (a:=0) (n:=64) (m:=64) (z:=17316) (w:=(-26594)) p10331x0_2 p10331x2_4
private theorem p10331x4_5 : Sum (page 10331) 128 32 9617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10331x5_6 : Sum (page 10331) 160 32 3098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10331x4_6 : Sum (page 10331) 128 64 12715 := join (a:=128) (n:=32) (m:=32) (z:=9617) (w:=3098) p10331x4_5 p10331x5_6
private theorem p10331x6_7 : Sum (page 10331) 192 32 (-42393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10331x7_8 : Sum (page 10331) 224 7 22885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10331x6_8 : Sum (page 10331) 192 39 (-19508) := join (a:=192) (n:=32) (m:=7) (z:=(-42393)) (w:=22885) p10331x6_7 p10331x7_8
private theorem p10331x4_8 : Sum (page 10331) 128 103 (-6793) := join (a:=128) (n:=64) (m:=39) (z:=12715) (w:=(-19508)) p10331x4_6 p10331x6_8
private theorem p10331x0_8 : Sum (page 10331) 0 231 (-16071) := join (a:=0) (n:=128) (m:=103) (z:=(-9278)) (w:=(-6793)) p10331x0_4 p10331x4_8
private theorem r10331 : Mixed 10331 10332 := rect_one (certify (K:=409) (blocks:=231) (s:=121) (t:=(-16071)) (by decide +kernel) s10331x0_3 p10331x0_8 (by decide +kernel))
private theorem g10331 : Mixed 10332 10333 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s10333x0_1 : Sum (candidate 10333) 1 192 (-1694) := checked (by decide +kernel)
private theorem s10333x1_2 : Sum (candidate 10333) 193 192 2402 := checked (by decide +kernel)
private theorem s10333x2_3 : Sum (candidate 10333) 385 25 (-497) := checked (by decide +kernel)
private theorem s10333x1_3 : Sum (candidate 10333) 193 217 1905 := join (a:=193) (n:=192) (m:=25) (z:=2402) (w:=(-497)) s10333x1_2 s10333x2_3
private theorem s10333x0_3 : Sum (candidate 10333) 1 409 211 := join (a:=1) (n:=192) (m:=217) (z:=(-1694)) (w:=1905) s10333x0_1 s10333x1_3
private theorem p10333x0_1 : Sum (page 10333) 0 32 89132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10333x1_2 : Sum (page 10333) 32 32 (-71811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10333x0_2 : Sum (page 10333) 0 64 17321 := join (a:=0) (n:=32) (m:=32) (z:=89132) (w:=(-71811)) p10333x0_1 p10333x1_2
private theorem p10333x2_3 : Sum (page 10333) 64 32 (-91807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10333x3_4 : Sum (page 10333) 96 32 65064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10333x2_4 : Sum (page 10333) 64 64 (-26743) := join (a:=64) (n:=32) (m:=32) (z:=(-91807)) (w:=65064) p10333x2_3 p10333x3_4
private theorem p10333x0_4 : Sum (page 10333) 0 128 (-9422) := join (a:=0) (n:=64) (m:=64) (z:=17321) (w:=(-26743)) p10333x0_2 p10333x2_4
private theorem p10333x4_5 : Sum (page 10333) 128 32 9598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10333x5_6 : Sum (page 10333) 160 32 3147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10333x4_6 : Sum (page 10333) 128 64 12745 := join (a:=128) (n:=32) (m:=32) (z:=9598) (w:=3147) p10333x4_5 p10333x5_6
private theorem p10333x6_7 : Sum (page 10333) 192 32 (-42373) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10333x7_8 : Sum (page 10333) 224 7 22889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10333x6_8 : Sum (page 10333) 192 39 (-19484) := join (a:=192) (n:=32) (m:=7) (z:=(-42373)) (w:=22889) p10333x6_7 p10333x7_8
private theorem p10333x4_8 : Sum (page 10333) 128 103 (-6739) := join (a:=128) (n:=64) (m:=39) (z:=12745) (w:=(-19484)) p10333x4_6 p10333x6_8
private theorem p10333x0_8 : Sum (page 10333) 0 231 (-16161) := join (a:=0) (n:=128) (m:=103) (z:=(-9422)) (w:=(-6739)) p10333x0_4 p10333x4_8
private theorem r10333 : Mixed 10333 10334 := rect_one (certify (K:=409) (blocks:=231) (s:=211) (t:=(-16161)) (by decide +kernel) s10333x0_3 p10333x0_8 (by decide +kernel))
private theorem g10333 : Mixed 10334 10337 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s10337x0_1 : Sum (candidate 10337) 1 192 (-1784) := checked (by decide +kernel)
private theorem s10337x1_2 : Sum (candidate 10337) 193 192 2500 := checked (by decide +kernel)
private theorem s10337x2_3 : Sum (candidate 10337) 385 24 (-475) := checked (by decide +kernel)
private theorem s10337x1_3 : Sum (candidate 10337) 193 216 2025 := join (a:=193) (n:=192) (m:=24) (z:=2500) (w:=(-475)) s10337x1_2 s10337x2_3
private theorem s10337x0_3 : Sum (candidate 10337) 1 408 241 := join (a:=1) (n:=192) (m:=216) (z:=(-1784)) (w:=2025) s10337x0_1 s10337x1_3
private theorem p10337x0_1 : Sum (page 10337) 0 32 89091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10337x1_2 : Sum (page 10337) 32 32 (-71876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10337x0_2 : Sum (page 10337) 0 64 17215 := join (a:=0) (n:=32) (m:=32) (z:=89091) (w:=(-71876)) p10337x0_1 p10337x1_2
private theorem p10337x2_3 : Sum (page 10337) 64 32 (-91702) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10337x3_4 : Sum (page 10337) 96 32 65101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10337x2_4 : Sum (page 10337) 64 64 (-26601) := join (a:=64) (n:=32) (m:=32) (z:=(-91702)) (w:=65101) p10337x2_3 p10337x3_4
private theorem p10337x0_4 : Sum (page 10337) 0 128 (-9386) := join (a:=0) (n:=64) (m:=64) (z:=17215) (w:=(-26601)) p10337x0_2 p10337x2_4
private theorem p10337x4_5 : Sum (page 10337) 128 32 9640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10337x5_6 : Sum (page 10337) 160 32 3139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10337x4_6 : Sum (page 10337) 128 64 12779 := join (a:=128) (n:=32) (m:=32) (z:=9640) (w:=3139) p10337x4_5 p10337x5_6
private theorem p10337x6_7 : Sum (page 10337) 192 32 (-42423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10337x7_8 : Sum (page 10337) 224 7 22878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10337x6_8 : Sum (page 10337) 192 39 (-19545) := join (a:=192) (n:=32) (m:=7) (z:=(-42423)) (w:=22878) p10337x6_7 p10337x7_8
private theorem p10337x4_8 : Sum (page 10337) 128 103 (-6766) := join (a:=128) (n:=64) (m:=39) (z:=12779) (w:=(-19545)) p10337x4_6 p10337x6_8
private theorem p10337x0_8 : Sum (page 10337) 0 231 (-16152) := join (a:=0) (n:=128) (m:=103) (z:=(-9386)) (w:=(-6766)) p10337x0_4 p10337x4_8
private theorem r10337 : Mixed 10337 10338 := rect_one (certify (K:=408) (blocks:=231) (s:=241) (t:=(-16152)) (by decide +kernel) s10337x0_3 p10337x0_8 (by decide +kernel))
private theorem g10337 : Mixed 10338 10343 := from_sparse (skip_interval (n:=5) (w:=0x20d8106202) (by decide +kernel))
private theorem s10343x0_1 : Sum (candidate 10343) 1 192 (-1848) := checked (by decide +kernel)
private theorem s10343x1_2 : Sum (candidate 10343) 193 192 2288 := checked (by decide +kernel)
private theorem s10343x2_3 : Sum (candidate 10343) 385 24 (-436) := checked (by decide +kernel)
private theorem s10343x1_3 : Sum (candidate 10343) 193 216 1852 := join (a:=193) (n:=192) (m:=24) (z:=2288) (w:=(-436)) s10343x1_2 s10343x2_3
private theorem s10343x0_3 : Sum (candidate 10343) 1 408 4 := join (a:=1) (n:=192) (m:=216) (z:=(-1848)) (w:=1852) s10343x0_1 s10343x1_3
private theorem p10343x0_1 : Sum (page 10343) 0 32 89047 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10343x1_2 : Sum (page 10343) 32 32 (-71681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10343x0_2 : Sum (page 10343) 0 64 17366 := join (a:=0) (n:=32) (m:=32) (z:=89047) (w:=(-71681)) p10343x0_1 p10343x1_2
private theorem p10343x2_3 : Sum (page 10343) 64 32 (-91741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10343x3_4 : Sum (page 10343) 96 32 64989 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10343x2_4 : Sum (page 10343) 64 64 (-26752) := join (a:=64) (n:=32) (m:=32) (z:=(-91741)) (w:=64989) p10343x2_3 p10343x3_4
private theorem p10343x0_4 : Sum (page 10343) 0 128 (-9386) := join (a:=0) (n:=64) (m:=64) (z:=17366) (w:=(-26752)) p10343x0_2 p10343x2_4
private theorem p10343x4_5 : Sum (page 10343) 128 32 9720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10343x5_6 : Sum (page 10343) 160 32 3142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10343x4_6 : Sum (page 10343) 128 64 12862 := join (a:=128) (n:=32) (m:=32) (z:=9720) (w:=3142) p10343x4_5 p10343x5_6
private theorem p10343x6_7 : Sum (page 10343) 192 32 (-42285) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10343x7_8 : Sum (page 10343) 224 7 22894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10343x6_8 : Sum (page 10343) 192 39 (-19391) := join (a:=192) (n:=32) (m:=7) (z:=(-42285)) (w:=22894) p10343x6_7 p10343x7_8
private theorem p10343x4_8 : Sum (page 10343) 128 103 (-6529) := join (a:=128) (n:=64) (m:=39) (z:=12862) (w:=(-19391)) p10343x4_6 p10343x6_8
private theorem p10343x0_8 : Sum (page 10343) 0 231 (-15915) := join (a:=0) (n:=128) (m:=103) (z:=(-9386)) (w:=(-6529)) p10343x0_4 p10343x4_8
private theorem r10343 : Mixed 10343 10344 := rect_one (certify (K:=408) (blocks:=231) (s:=4) (t:=(-15915)) (by decide +kernel) s10343x0_3 p10343x0_8 (by decide +kernel))
private theorem g10343 : Mixed 10344 10357 := from_sparse (skip_interval (n:=13) (w:=0x4028080610058089e04018080a08) (by decide +kernel))
private theorem s10357x0_1 : Sum (candidate 10357) 1 192 (-1664) := checked (by decide +kernel)
private theorem s10357x1_2 : Sum (candidate 10357) 193 192 2233 := checked (by decide +kernel)
private theorem s10357x2_3 : Sum (candidate 10357) 385 24 (-512) := checked (by decide +kernel)
private theorem s10357x1_3 : Sum (candidate 10357) 193 216 1721 := join (a:=193) (n:=192) (m:=24) (z:=2233) (w:=(-512)) s10357x1_2 s10357x2_3
private theorem s10357x0_3 : Sum (candidate 10357) 1 408 57 := join (a:=1) (n:=192) (m:=216) (z:=(-1664)) (w:=1721) s10357x0_1 s10357x1_3
private theorem p10357x0_1 : Sum (page 10357) 0 32 88886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10357x1_2 : Sum (page 10357) 32 32 (-71622) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10357x0_2 : Sum (page 10357) 0 64 17264 := join (a:=0) (n:=32) (m:=32) (z:=88886) (w:=(-71622)) p10357x0_1 p10357x1_2
private theorem p10357x2_3 : Sum (page 10357) 64 32 (-91519) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10357x3_4 : Sum (page 10357) 96 32 64949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10357x2_4 : Sum (page 10357) 64 64 (-26570) := join (a:=64) (n:=32) (m:=32) (z:=(-91519)) (w:=64949) p10357x2_3 p10357x3_4
private theorem p10357x0_4 : Sum (page 10357) 0 128 (-9306) := join (a:=0) (n:=64) (m:=64) (z:=17264) (w:=(-26570)) p10357x0_2 p10357x2_4
private theorem p10357x4_5 : Sum (page 10357) 128 32 9699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10357x5_6 : Sum (page 10357) 160 32 3104 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10357x4_6 : Sum (page 10357) 128 64 12803 := join (a:=128) (n:=32) (m:=32) (z:=9699) (w:=3104) p10357x4_5 p10357x5_6
private theorem p10357x6_7 : Sum (page 10357) 192 32 (-42304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10357x7_8 : Sum (page 10357) 224 7 22839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10357x6_8 : Sum (page 10357) 192 39 (-19465) := join (a:=192) (n:=32) (m:=7) (z:=(-42304)) (w:=22839) p10357x6_7 p10357x7_8
private theorem p10357x4_8 : Sum (page 10357) 128 103 (-6662) := join (a:=128) (n:=64) (m:=39) (z:=12803) (w:=(-19465)) p10357x4_6 p10357x6_8
private theorem p10357x0_8 : Sum (page 10357) 0 231 (-15968) := join (a:=0) (n:=128) (m:=103) (z:=(-9306)) (w:=(-6662)) p10357x0_4 p10357x4_8
private theorem r10357 : Mixed 10357 10358 := rect_one (certify (K:=408) (blocks:=231) (s:=57) (t:=(-15968)) (by decide +kernel) s10357x0_3 p10357x0_8 (by decide +kernel))
private theorem g10357 : Mixed 10358 10369 := from_sparse (skip_interval (n:=11) (w:=0x1440e02018105602068201202) (by decide +kernel))
private theorem s10369x0_1 : Sum (candidate 10369) 1 192 (-2137) := checked (by decide +kernel)
private theorem s10369x1_2 : Sum (candidate 10369) 193 192 2530 := checked (by decide +kernel)
private theorem s10369x2_3 : Sum (candidate 10369) 385 23 (-409) := checked (by decide +kernel)
private theorem s10369x1_3 : Sum (candidate 10369) 193 215 2121 := join (a:=193) (n:=192) (m:=23) (z:=2530) (w:=(-409)) s10369x1_2 s10369x2_3
private theorem s10369x0_3 : Sum (candidate 10369) 1 407 (-16) := join (a:=1) (n:=192) (m:=215) (z:=(-2137)) (w:=2121) s10369x0_1 s10369x1_3
private theorem p10369x0_1 : Sum (page 10369) 0 32 88851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10369x1_2 : Sum (page 10369) 32 32 (-71506) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10369x0_2 : Sum (page 10369) 0 64 17345 := join (a:=0) (n:=32) (m:=32) (z:=88851) (w:=(-71506)) p10369x0_1 p10369x1_2
private theorem p10369x2_3 : Sum (page 10369) 64 32 (-91468) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10369x3_4 : Sum (page 10369) 96 32 64817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10369x2_4 : Sum (page 10369) 64 64 (-26651) := join (a:=64) (n:=32) (m:=32) (z:=(-91468)) (w:=64817) p10369x2_3 p10369x3_4
private theorem p10369x0_4 : Sum (page 10369) 0 128 (-9306) := join (a:=0) (n:=64) (m:=64) (z:=17345) (w:=(-26651)) p10369x0_2 p10369x2_4
private theorem p10369x4_5 : Sum (page 10369) 128 32 9642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10369x5_6 : Sum (page 10369) 160 32 3133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10369x4_6 : Sum (page 10369) 128 64 12775 := join (a:=128) (n:=32) (m:=32) (z:=9642) (w:=3133) p10369x4_5 p10369x5_6
private theorem p10369x6_7 : Sum (page 10369) 192 32 (-42177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10369x7_8 : Sum (page 10369) 224 7 22852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10369x6_8 : Sum (page 10369) 192 39 (-19325) := join (a:=192) (n:=32) (m:=7) (z:=(-42177)) (w:=22852) p10369x6_7 p10369x7_8
private theorem p10369x4_8 : Sum (page 10369) 128 103 (-6550) := join (a:=128) (n:=64) (m:=39) (z:=12775) (w:=(-19325)) p10369x4_6 p10369x6_8
private theorem p10369x0_8 : Sum (page 10369) 0 231 (-15856) := join (a:=0) (n:=128) (m:=103) (z:=(-9306)) (w:=(-6550)) p10369x0_4 p10369x4_8
private theorem r10369 : Mixed 10369 10370 := rect_one (certify (K:=407) (blocks:=231) (s:=(-16)) (t:=(-15856)) (by decide +kernel) s10369x0_3 p10369x0_8 (by decide +kernel))
private theorem g10369 : Mixed 10370 10391 := from_sparse (skip_interval (n:=21) (w:=0x2018101a0202840060203810c20204820a602058100602) (by decide +kernel))
private theorem s10391x0_1 : Sum (candidate 10391) 1 192 (-1575) := checked (by decide +kernel)
private theorem s10391x1_2 : Sum (candidate 10391) 193 192 2051 := checked (by decide +kernel)
private theorem s10391x2_3 : Sum (candidate 10391) 385 24 (-539) := checked (by decide +kernel)
private theorem s10391x1_3 : Sum (candidate 10391) 193 216 1512 := join (a:=193) (n:=192) (m:=24) (z:=2051) (w:=(-539)) s10391x1_2 s10391x2_3
private theorem s10391x0_3 : Sum (candidate 10391) 1 408 (-63) := join (a:=1) (n:=192) (m:=216) (z:=(-1575)) (w:=1512) s10391x0_1 s10391x1_3
private theorem p10391x0_1 : Sum (page 10391) 0 32 88658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10391x1_2 : Sum (page 10391) 32 32 (-71384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10391x0_2 : Sum (page 10391) 0 64 17274 := join (a:=0) (n:=32) (m:=32) (z:=88658) (w:=(-71384)) p10391x0_1 p10391x1_2
private theorem p10391x2_3 : Sum (page 10391) 64 32 (-91234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10391x3_4 : Sum (page 10391) 96 32 64684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10391x2_4 : Sum (page 10391) 64 64 (-26550) := join (a:=64) (n:=32) (m:=32) (z:=(-91234)) (w:=64684) p10391x2_3 p10391x3_4
private theorem p10391x0_4 : Sum (page 10391) 0 128 (-9276) := join (a:=0) (n:=64) (m:=64) (z:=17274) (w:=(-26550)) p10391x0_2 p10391x2_4
private theorem p10391x4_5 : Sum (page 10391) 128 32 9590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10391x5_6 : Sum (page 10391) 160 32 3142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10391x4_6 : Sum (page 10391) 128 64 12732 := join (a:=128) (n:=32) (m:=32) (z:=9590) (w:=3142) p10391x4_5 p10391x5_6
private theorem p10391x6_7 : Sum (page 10391) 192 32 (-42098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10391x7_8 : Sum (page 10391) 224 6 12186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10391x6_8 : Sum (page 10391) 192 38 (-29912) := join (a:=192) (n:=32) (m:=6) (z:=(-42098)) (w:=12186) p10391x6_7 p10391x7_8
private theorem p10391x4_8 : Sum (page 10391) 128 102 (-17180) := join (a:=128) (n:=64) (m:=38) (z:=12732) (w:=(-29912)) p10391x4_6 p10391x6_8
private theorem p10391x0_8 : Sum (page 10391) 0 230 (-26456) := join (a:=0) (n:=128) (m:=102) (z:=(-9276)) (w:=(-17180)) p10391x0_4 p10391x4_8
private theorem r10391 : Mixed 10391 10392 := rect_one (certify (K:=408) (blocks:=230) (s:=(-63)) (t:=(-26456)) (by decide +kernel) s10391x0_3 p10391x0_8 (by decide +kernel))
private theorem g10391 : Mixed 10392 10399 := from_sparse (skip_interval (n:=7) (w:=0x84a040d8082608) (by decide +kernel))
private theorem s10399x0_1 : Sum (candidate 10399) 1 192 (-1876) := checked (by decide +kernel)
private theorem s10399x1_2 : Sum (candidate 10399) 193 192 2372 := checked (by decide +kernel)
private theorem s10399x2_3 : Sum (candidate 10399) 385 24 (-529) := checked (by decide +kernel)
private theorem s10399x1_3 : Sum (candidate 10399) 193 216 1843 := join (a:=193) (n:=192) (m:=24) (z:=2372) (w:=(-529)) s10399x1_2 s10399x2_3
private theorem s10399x0_3 : Sum (candidate 10399) 1 408 (-33) := join (a:=1) (n:=192) (m:=216) (z:=(-1876)) (w:=1843) s10399x0_1 s10399x1_3
private theorem p10399x0_1 : Sum (page 10399) 0 32 88652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10399x1_2 : Sum (page 10399) 32 32 (-71393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10399x0_2 : Sum (page 10399) 0 64 17259 := join (a:=0) (n:=32) (m:=32) (z:=88652) (w:=(-71393)) p10399x0_1 p10399x1_2
private theorem p10399x2_3 : Sum (page 10399) 64 32 (-91153) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10399x3_4 : Sum (page 10399) 96 32 64663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10399x2_4 : Sum (page 10399) 64 64 (-26490) := join (a:=64) (n:=32) (m:=32) (z:=(-91153)) (w:=64663) p10399x2_3 p10399x3_4
private theorem p10399x0_4 : Sum (page 10399) 0 128 (-9231) := join (a:=0) (n:=64) (m:=64) (z:=17259) (w:=(-26490)) p10399x0_2 p10399x2_4
private theorem p10399x4_5 : Sum (page 10399) 128 32 9575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10399x5_6 : Sum (page 10399) 160 32 3135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10399x4_6 : Sum (page 10399) 128 64 12710 := join (a:=128) (n:=32) (m:=32) (z:=9575) (w:=3135) p10399x4_5 p10399x5_6
private theorem p10399x6_7 : Sum (page 10399) 192 32 (-42126) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10399x7_8 : Sum (page 10399) 224 6 12161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10399x6_8 : Sum (page 10399) 192 38 (-29965) := join (a:=192) (n:=32) (m:=6) (z:=(-42126)) (w:=12161) p10399x6_7 p10399x7_8
private theorem p10399x4_8 : Sum (page 10399) 128 102 (-17255) := join (a:=128) (n:=64) (m:=38) (z:=12710) (w:=(-29965)) p10399x4_6 p10399x6_8
private theorem p10399x0_8 : Sum (page 10399) 0 230 (-26486) := join (a:=0) (n:=128) (m:=102) (z:=(-9231)) (w:=(-17255)) p10399x0_4 p10399x4_8
private theorem r10399 : Mixed 10399 10400 := rect_one (certify (K:=408) (blocks:=230) (s:=(-33)) (t:=(-26486)) (by decide +kernel) s10399x0_3 p10399x0_8 (by decide +kernel))
private theorem g10399 : Mixed 10400 10427 := from_sparse (skip_interval (n:=27) (w:=0x806080380822040180816100280812040e8080e08018080a04328080620) (by decide +kernel))
private theorem s10427x0_1 : Sum (candidate 10427) 1 192 (-1850) := checked (by decide +kernel)
private theorem s10427x1_2 : Sum (candidate 10427) 193 192 2264 := checked (by decide +kernel)
private theorem s10427x2_3 : Sum (candidate 10427) 385 23 (-513) := checked (by decide +kernel)
private theorem s10427x1_3 : Sum (candidate 10427) 193 215 1751 := join (a:=193) (n:=192) (m:=23) (z:=2264) (w:=(-513)) s10427x1_2 s10427x2_3
private theorem s10427x0_3 : Sum (candidate 10427) 1 407 (-99) := join (a:=1) (n:=192) (m:=215) (z:=(-1850)) (w:=1751) s10427x0_1 s10427x1_3
private theorem p10427x0_1 : Sum (page 10427) 0 32 88402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10427x1_2 : Sum (page 10427) 32 32 (-71223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10427x0_2 : Sum (page 10427) 0 64 17179 := join (a:=0) (n:=32) (m:=32) (z:=88402) (w:=(-71223)) p10427x0_1 p10427x1_2
private theorem p10427x2_3 : Sum (page 10427) 64 32 (-90926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10427x3_4 : Sum (page 10427) 96 32 64542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10427x2_4 : Sum (page 10427) 64 64 (-26384) := join (a:=64) (n:=32) (m:=32) (z:=(-90926)) (w:=64542) p10427x2_3 p10427x3_4
private theorem p10427x0_4 : Sum (page 10427) 0 128 (-9205) := join (a:=0) (n:=64) (m:=64) (z:=17179) (w:=(-26384)) p10427x0_2 p10427x2_4
private theorem p10427x4_5 : Sum (page 10427) 128 32 9574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10427x5_6 : Sum (page 10427) 160 32 3149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10427x4_6 : Sum (page 10427) 128 64 12723 := join (a:=128) (n:=32) (m:=32) (z:=9574) (w:=3149) p10427x4_5 p10427x5_6
private theorem p10427x6_7 : Sum (page 10427) 192 32 (-41979) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10427x7_8 : Sum (page 10427) 224 6 12106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10427x6_8 : Sum (page 10427) 192 38 (-29873) := join (a:=192) (n:=32) (m:=6) (z:=(-41979)) (w:=12106) p10427x6_7 p10427x7_8
private theorem p10427x4_8 : Sum (page 10427) 128 102 (-17150) := join (a:=128) (n:=64) (m:=38) (z:=12723) (w:=(-29873)) p10427x4_6 p10427x6_8
private theorem p10427x0_8 : Sum (page 10427) 0 230 (-26355) := join (a:=0) (n:=128) (m:=102) (z:=(-9205)) (w:=(-17150)) p10427x0_4 p10427x4_8
private theorem r10427 : Mixed 10427 10428 := rect_one (certify (K:=407) (blocks:=230) (s:=(-99)) (t:=(-26355)) (by decide +kernel) s10427x0_3 p10427x0_8 (by decide +kernel))
private theorem g10427 : Mixed 10428 10429 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s10429x0_1 : Sum (candidate 10429) 1 192 (-1749) := checked (by decide +kernel)
private theorem s10429x1_2 : Sum (candidate 10429) 193 192 2307 := checked (by decide +kernel)
private theorem s10429x2_3 : Sum (candidate 10429) 385 23 (-497) := checked (by decide +kernel)
private theorem s10429x1_3 : Sum (candidate 10429) 193 215 1810 := join (a:=193) (n:=192) (m:=23) (z:=2307) (w:=(-497)) s10429x1_2 s10429x2_3
private theorem s10429x0_3 : Sum (candidate 10429) 1 407 61 := join (a:=1) (n:=192) (m:=215) (z:=(-1749)) (w:=1810) s10429x0_1 s10429x1_3
private theorem p10429x0_1 : Sum (page 10429) 0 32 88259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10429x1_2 : Sum (page 10429) 32 32 (-71192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10429x0_2 : Sum (page 10429) 0 64 17067 := join (a:=0) (n:=32) (m:=32) (z:=88259) (w:=(-71192)) p10429x0_1 p10429x1_2
private theorem p10429x2_3 : Sum (page 10429) 64 32 (-90872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10429x3_4 : Sum (page 10429) 96 32 64429 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10429x2_4 : Sum (page 10429) 64 64 (-26443) := join (a:=64) (n:=32) (m:=32) (z:=(-90872)) (w:=64429) p10429x2_3 p10429x3_4
private theorem p10429x0_4 : Sum (page 10429) 0 128 (-9376) := join (a:=0) (n:=64) (m:=64) (z:=17067) (w:=(-26443)) p10429x0_2 p10429x2_4
private theorem p10429x4_5 : Sum (page 10429) 128 32 9584 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10429x5_6 : Sum (page 10429) 160 32 3129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10429x4_6 : Sum (page 10429) 128 64 12713 := join (a:=128) (n:=32) (m:=32) (z:=9584) (w:=3129) p10429x4_5 p10429x5_6
private theorem p10429x6_7 : Sum (page 10429) 192 32 (-41960) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10429x7_8 : Sum (page 10429) 224 6 12108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10429x6_8 : Sum (page 10429) 192 38 (-29852) := join (a:=192) (n:=32) (m:=6) (z:=(-41960)) (w:=12108) p10429x6_7 p10429x7_8
private theorem p10429x4_8 : Sum (page 10429) 128 102 (-17139) := join (a:=128) (n:=64) (m:=38) (z:=12713) (w:=(-29852)) p10429x4_6 p10429x6_8
private theorem p10429x0_8 : Sum (page 10429) 0 230 (-26515) := join (a:=0) (n:=128) (m:=102) (z:=(-9376)) (w:=(-17139)) p10429x0_4 p10429x4_8
private theorem r10429 : Mixed 10429 10430 := rect_one (certify (K:=407) (blocks:=230) (s:=61) (t:=(-26515)) (by decide +kernel) s10429x0_3 p10429x0_8 (by decide +kernel))
private theorem g10429 : Mixed 10430 10433 := from_sparse (skip_interval (n:=3) (w:=0x1001202) (by decide +kernel))
private theorem s10433x0_1 : Sum (candidate 10433) 1 192 (-1766) := checked (by decide +kernel)
private theorem s10433x1_2 : Sum (candidate 10433) 193 192 2327 := checked (by decide +kernel)
private theorem s10433x2_3 : Sum (candidate 10433) 385 22 (-473) := checked (by decide +kernel)
private theorem s10433x1_3 : Sum (candidate 10433) 193 214 1854 := join (a:=193) (n:=192) (m:=22) (z:=2327) (w:=(-473)) s10433x1_2 s10433x2_3
private theorem s10433x0_3 : Sum (candidate 10433) 1 406 88 := join (a:=1) (n:=192) (m:=214) (z:=(-1766)) (w:=1854) s10433x0_1 s10433x1_3
private theorem p10433x0_1 : Sum (page 10433) 0 32 88316 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10433x1_2 : Sum (page 10433) 32 32 (-71173) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10433x0_2 : Sum (page 10433) 0 64 17143 := join (a:=0) (n:=32) (m:=32) (z:=88316) (w:=(-71173)) p10433x0_1 p10433x1_2
private theorem p10433x2_3 : Sum (page 10433) 64 32 (-90898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10433x3_4 : Sum (page 10433) 96 32 64435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10433x2_4 : Sum (page 10433) 64 64 (-26463) := join (a:=64) (n:=32) (m:=32) (z:=(-90898)) (w:=64435) p10433x2_3 p10433x3_4
private theorem p10433x0_4 : Sum (page 10433) 0 128 (-9320) := join (a:=0) (n:=64) (m:=64) (z:=17143) (w:=(-26463)) p10433x0_2 p10433x2_4
private theorem p10433x4_5 : Sum (page 10433) 128 32 9605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10433x5_6 : Sum (page 10433) 160 32 3098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10433x4_6 : Sum (page 10433) 128 64 12703 := join (a:=128) (n:=32) (m:=32) (z:=9605) (w:=3098) p10433x4_5 p10433x5_6
private theorem p10433x6_7 : Sum (page 10433) 192 32 (-41956) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10433x7_8 : Sum (page 10433) 224 6 12096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10433x6_8 : Sum (page 10433) 192 38 (-29860) := join (a:=192) (n:=32) (m:=6) (z:=(-41956)) (w:=12096) p10433x6_7 p10433x7_8
private theorem p10433x4_8 : Sum (page 10433) 128 102 (-17157) := join (a:=128) (n:=64) (m:=38) (z:=12703) (w:=(-29860)) p10433x4_6 p10433x6_8
private theorem p10433x0_8 : Sum (page 10433) 0 230 (-26477) := join (a:=0) (n:=128) (m:=102) (z:=(-9320)) (w:=(-17157)) p10433x0_4 p10433x4_8
private theorem r10433 : Mixed 10433 10434 := rect_one (certify (K:=406) (blocks:=230) (s:=88) (t:=(-26477)) (by decide +kernel) s10433x0_3 p10433x0_8 (by decide +kernel))
private theorem g10433 : Mixed 10434 10453 := from_sparse (skip_interval (n:=19) (w:=0x100e02158403e020281006021a8201602018100a02) (by decide +kernel))
private theorem s10453x0_1 : Sum (candidate 10453) 1 192 (-1794) := checked (by decide +kernel)
private theorem s10453x1_2 : Sum (candidate 10453) 193 192 2230 := checked (by decide +kernel)
private theorem s10453x2_3 : Sum (candidate 10453) 385 22 (-484) := checked (by decide +kernel)
private theorem s10453x1_3 : Sum (candidate 10453) 193 214 1746 := join (a:=193) (n:=192) (m:=22) (z:=2230) (w:=(-484)) s10453x1_2 s10453x2_3
private theorem s10453x0_3 : Sum (candidate 10453) 1 406 (-48) := join (a:=1) (n:=192) (m:=214) (z:=(-1794)) (w:=1746) s10453x0_1 s10453x1_3
private theorem p10453x0_1 : Sum (page 10453) 0 32 88161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10453x1_2 : Sum (page 10453) 32 32 (-71093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10453x0_2 : Sum (page 10453) 0 64 17068 := join (a:=0) (n:=32) (m:=32) (z:=88161) (w:=(-71093)) p10453x0_1 p10453x1_2
private theorem p10453x2_3 : Sum (page 10453) 64 32 (-90743) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10453x3_4 : Sum (page 10453) 96 32 64369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10453x2_4 : Sum (page 10453) 64 64 (-26374) := join (a:=64) (n:=32) (m:=32) (z:=(-90743)) (w:=64369) p10453x2_3 p10453x3_4
private theorem p10453x0_4 : Sum (page 10453) 0 128 (-9306) := join (a:=0) (n:=64) (m:=64) (z:=17068) (w:=(-26374)) p10453x0_2 p10453x2_4
private theorem p10453x4_5 : Sum (page 10453) 128 32 9566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10453x5_6 : Sum (page 10453) 160 32 3149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10453x4_6 : Sum (page 10453) 128 64 12715 := join (a:=128) (n:=32) (m:=32) (z:=9566) (w:=3149) p10453x4_5 p10453x5_6
private theorem p10453x6_7 : Sum (page 10453) 192 32 (-41823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10453x7_8 : Sum (page 10453) 224 6 12073 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10453x6_8 : Sum (page 10453) 192 38 (-29750) := join (a:=192) (n:=32) (m:=6) (z:=(-41823)) (w:=12073) p10453x6_7 p10453x7_8
private theorem p10453x4_8 : Sum (page 10453) 128 102 (-17035) := join (a:=128) (n:=64) (m:=38) (z:=12715) (w:=(-29750)) p10453x4_6 p10453x6_8
private theorem p10453x0_8 : Sum (page 10453) 0 230 (-26341) := join (a:=0) (n:=128) (m:=102) (z:=(-9306)) (w:=(-17035)) p10453x0_4 p10453x4_8
private theorem r10453 : Mixed 10453 10454 := rect_one (certify (K:=406) (blocks:=230) (s:=(-48)) (t:=(-26341)) (by decide +kernel) s10453x0_3 p10453x0_8 (by decide +kernel))
private theorem g10453 : Mixed 10454 10457 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s10457x0_1 : Sum (candidate 10457) 1 192 (-1928) := checked (by decide +kernel)
private theorem s10457x1_2 : Sum (candidate 10457) 193 192 2443 := checked (by decide +kernel)
private theorem s10457x2_3 : Sum (candidate 10457) 385 22 (-494) := checked (by decide +kernel)
private theorem s10457x1_3 : Sum (candidate 10457) 193 214 1949 := join (a:=193) (n:=192) (m:=22) (z:=2443) (w:=(-494)) s10457x1_2 s10457x2_3
private theorem s10457x0_3 : Sum (candidate 10457) 1 406 21 := join (a:=1) (n:=192) (m:=214) (z:=(-1928)) (w:=1949) s10457x0_1 s10457x1_3
private theorem p10457x0_1 : Sum (page 10457) 0 32 88105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10457x1_2 : Sum (page 10457) 32 32 (-71037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10457x0_2 : Sum (page 10457) 0 64 17068 := join (a:=0) (n:=32) (m:=32) (z:=88105) (w:=(-71037)) p10457x0_1 p10457x1_2
private theorem p10457x2_3 : Sum (page 10457) 64 32 (-90688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10457x3_4 : Sum (page 10457) 96 32 64250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10457x2_4 : Sum (page 10457) 64 64 (-26438) := join (a:=64) (n:=32) (m:=32) (z:=(-90688)) (w:=64250) p10457x2_3 p10457x3_4
private theorem p10457x0_4 : Sum (page 10457) 0 128 (-9370) := join (a:=0) (n:=64) (m:=64) (z:=17068) (w:=(-26438)) p10457x0_2 p10457x2_4
private theorem p10457x4_5 : Sum (page 10457) 128 32 9569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10457x5_6 : Sum (page 10457) 160 32 3125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10457x4_6 : Sum (page 10457) 128 64 12694 := join (a:=128) (n:=32) (m:=32) (z:=9569) (w:=3125) p10457x4_5 p10457x5_6
private theorem p10457x6_7 : Sum (page 10457) 192 32 (-41819) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10457x7_8 : Sum (page 10457) 224 6 12085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10457x6_8 : Sum (page 10457) 192 38 (-29734) := join (a:=192) (n:=32) (m:=6) (z:=(-41819)) (w:=12085) p10457x6_7 p10457x7_8
private theorem p10457x4_8 : Sum (page 10457) 128 102 (-17040) := join (a:=128) (n:=64) (m:=38) (z:=12694) (w:=(-29734)) p10457x4_6 p10457x6_8
private theorem p10457x0_8 : Sum (page 10457) 0 230 (-26410) := join (a:=0) (n:=128) (m:=102) (z:=(-9370)) (w:=(-17040)) p10457x0_4 p10457x4_8
private theorem r10457 : Mixed 10457 10458 := rect_one (certify (K:=406) (blocks:=230) (s:=21) (t:=(-26410)) (by decide +kernel) s10457x0_3 p10457x0_8 (by decide +kernel))
private theorem g10457 : Mixed 10458 10459 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s10459x0_1 : Sum (candidate 10459) 1 192 (-1936) := checked (by decide +kernel)
private theorem s10459x1_2 : Sum (candidate 10459) 193 192 2510 := checked (by decide +kernel)
private theorem s10459x2_3 : Sum (candidate 10459) 385 21 (-448) := checked (by decide +kernel)
private theorem s10459x1_3 : Sum (candidate 10459) 193 213 2062 := join (a:=193) (n:=192) (m:=21) (z:=2510) (w:=(-448)) s10459x1_2 s10459x2_3
private theorem s10459x0_3 : Sum (candidate 10459) 1 405 126 := join (a:=1) (n:=192) (m:=213) (z:=(-1936)) (w:=2062) s10459x0_1 s10459x1_3
private theorem p10459x0_1 : Sum (page 10459) 0 32 88028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10459x1_2 : Sum (page 10459) 32 32 (-70952) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10459x0_2 : Sum (page 10459) 0 64 17076 := join (a:=0) (n:=32) (m:=32) (z:=88028) (w:=(-70952)) p10459x0_1 p10459x1_2
private theorem p10459x2_3 : Sum (page 10459) 64 32 (-90671) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10459x3_4 : Sum (page 10459) 96 32 64302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10459x2_4 : Sum (page 10459) 64 64 (-26369) := join (a:=64) (n:=32) (m:=32) (z:=(-90671)) (w:=64302) p10459x2_3 p10459x3_4
private theorem p10459x0_4 : Sum (page 10459) 0 128 (-9293) := join (a:=0) (n:=64) (m:=64) (z:=17076) (w:=(-26369)) p10459x0_2 p10459x2_4
private theorem p10459x4_5 : Sum (page 10459) 128 32 9583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10459x5_6 : Sum (page 10459) 160 32 3082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10459x4_6 : Sum (page 10459) 128 64 12665 := join (a:=128) (n:=32) (m:=32) (z:=9583) (w:=3082) p10459x4_5 p10459x5_6
private theorem p10459x6_7 : Sum (page 10459) 192 32 (-41883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10459x7_8 : Sum (page 10459) 224 6 12061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10459x6_8 : Sum (page 10459) 192 38 (-29822) := join (a:=192) (n:=32) (m:=6) (z:=(-41883)) (w:=12061) p10459x6_7 p10459x7_8
private theorem p10459x4_8 : Sum (page 10459) 128 102 (-17157) := join (a:=128) (n:=64) (m:=38) (z:=12665) (w:=(-29822)) p10459x4_6 p10459x6_8
private theorem p10459x0_8 : Sum (page 10459) 0 230 (-26450) := join (a:=0) (n:=128) (m:=102) (z:=(-9293)) (w:=(-17157)) p10459x0_4 p10459x4_8
private theorem r10459 : Mixed 10459 10460 := rect_one (certify (K:=405) (blocks:=230) (s:=126) (t:=(-26450)) (by decide +kernel) s10459x0_3 p10459x0_8 (by decide +kernel))
private theorem g10459 : Mixed 10460 10463 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s10463x0_1 : Sum (candidate 10463) 1 192 (-1924) := checked (by decide +kernel)
private theorem s10463x1_2 : Sum (candidate 10463) 193 192 2501 := checked (by decide +kernel)
private theorem s10463x2_3 : Sum (candidate 10463) 385 21 (-466) := checked (by decide +kernel)
private theorem s10463x1_3 : Sum (candidate 10463) 193 213 2035 := join (a:=193) (n:=192) (m:=21) (z:=2501) (w:=(-466)) s10463x1_2 s10463x2_3
private theorem s10463x0_3 : Sum (candidate 10463) 1 405 111 := join (a:=1) (n:=192) (m:=213) (z:=(-1924)) (w:=2035) s10463x0_1 s10463x1_3
private theorem p10463x0_1 : Sum (page 10463) 0 32 88064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10463x1_2 : Sum (page 10463) 32 32 (-71002) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10463x0_2 : Sum (page 10463) 0 64 17062 := join (a:=0) (n:=32) (m:=32) (z:=88064) (w:=(-71002)) p10463x0_1 p10463x1_2
private theorem p10463x2_3 : Sum (page 10463) 64 32 (-90607) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10463x3_4 : Sum (page 10463) 96 32 64296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10463x2_4 : Sum (page 10463) 64 64 (-26311) := join (a:=64) (n:=32) (m:=32) (z:=(-90607)) (w:=64296) p10463x2_3 p10463x3_4
private theorem p10463x0_4 : Sum (page 10463) 0 128 (-9249) := join (a:=0) (n:=64) (m:=64) (z:=17062) (w:=(-26311)) p10463x0_2 p10463x2_4
private theorem p10463x4_5 : Sum (page 10463) 128 32 9564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10463x5_6 : Sum (page 10463) 160 32 3055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10463x4_6 : Sum (page 10463) 128 64 12619 := join (a:=128) (n:=32) (m:=32) (z:=9564) (w:=3055) p10463x4_5 p10463x5_6
private theorem p10463x6_7 : Sum (page 10463) 192 32 (-41872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10463x7_8 : Sum (page 10463) 224 6 12067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10463x6_8 : Sum (page 10463) 192 38 (-29805) := join (a:=192) (n:=32) (m:=6) (z:=(-41872)) (w:=12067) p10463x6_7 p10463x7_8
private theorem p10463x4_8 : Sum (page 10463) 128 102 (-17186) := join (a:=128) (n:=64) (m:=38) (z:=12619) (w:=(-29805)) p10463x4_6 p10463x6_8
private theorem p10463x0_8 : Sum (page 10463) 0 230 (-26435) := join (a:=0) (n:=128) (m:=102) (z:=(-9249)) (w:=(-17186)) p10463x0_4 p10463x4_8
private theorem r10463 : Mixed 10463 10464 := rect_one (certify (K:=405) (blocks:=230) (s:=111) (t:=(-26435)) (by decide +kernel) s10463x0_3 p10463x0_8 (by decide +kernel))
private theorem g10463 : Mixed 10464 10477 := from_sparse (skip_interval (n:=13) (w:=0x40c8080608128083a04048080a20) (by decide +kernel))
private theorem s10477x0_1 : Sum (candidate 10477) 1 192 (-1775) := checked (by decide +kernel)
private theorem s10477x1_2 : Sum (candidate 10477) 193 192 2249 := checked (by decide +kernel)
private theorem s10477x2_3 : Sum (candidate 10477) 385 23 (-588) := checked (by decide +kernel)
private theorem s10477x1_3 : Sum (candidate 10477) 193 215 1661 := join (a:=193) (n:=192) (m:=23) (z:=2249) (w:=(-588)) s10477x1_2 s10477x2_3
private theorem s10477x0_3 : Sum (candidate 10477) 1 407 (-114) := join (a:=1) (n:=192) (m:=215) (z:=(-1775)) (w:=1661) s10477x0_1 s10477x1_3
private theorem p10477x0_1 : Sum (page 10477) 0 32 87918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10477x1_2 : Sum (page 10477) 32 32 (-70838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10477x0_2 : Sum (page 10477) 0 64 17080 := join (a:=0) (n:=32) (m:=32) (z:=87918) (w:=(-70838)) p10477x0_1 p10477x1_2
private theorem p10477x2_3 : Sum (page 10477) 64 32 (-90514) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10477x3_4 : Sum (page 10477) 96 32 64209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10477x2_4 : Sum (page 10477) 64 64 (-26305) := join (a:=64) (n:=32) (m:=32) (z:=(-90514)) (w:=64209) p10477x2_3 p10477x3_4
private theorem p10477x0_4 : Sum (page 10477) 0 128 (-9225) := join (a:=0) (n:=64) (m:=64) (z:=17080) (w:=(-26305)) p10477x0_2 p10477x2_4
private theorem p10477x4_5 : Sum (page 10477) 128 32 9492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10477x5_6 : Sum (page 10477) 160 32 3098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10477x4_6 : Sum (page 10477) 128 64 12590 := join (a:=128) (n:=32) (m:=32) (z:=9492) (w:=3098) p10477x4_5 p10477x5_6
private theorem p10477x6_7 : Sum (page 10477) 192 32 (-41770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10477x7_8 : Sum (page 10477) 224 5 12879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10477x6_8 : Sum (page 10477) 192 37 (-28891) := join (a:=192) (n:=32) (m:=5) (z:=(-41770)) (w:=12879) p10477x6_7 p10477x7_8
private theorem p10477x4_8 : Sum (page 10477) 128 101 (-16301) := join (a:=128) (n:=64) (m:=37) (z:=12590) (w:=(-28891)) p10477x4_6 p10477x6_8
private theorem p10477x0_8 : Sum (page 10477) 0 229 (-25526) := join (a:=0) (n:=128) (m:=101) (z:=(-9225)) (w:=(-16301)) p10477x0_4 p10477x4_8
private theorem r10477 : Mixed 10477 10478 := rect_one (certify (K:=407) (blocks:=229) (s:=(-114)) (t:=(-25526)) (by decide +kernel) s10477x0_3 p10477x0_8 (by decide +kernel))
private theorem g10477 : Mixed 10478 10487 := from_sparse (skip_interval (n:=9) (w:=0x2048101602178400602) (by decide +kernel))
private theorem s10487x0_1 : Sum (candidate 10487) 1 192 (-1680) := checked (by decide +kernel)
private theorem s10487x1_2 : Sum (candidate 10487) 193 192 2373 := checked (by decide +kernel)
private theorem s10487x2_3 : Sum (candidate 10487) 385 22 (-595) := checked (by decide +kernel)
private theorem s10487x1_3 : Sum (candidate 10487) 193 214 1778 := join (a:=193) (n:=192) (m:=22) (z:=2373) (w:=(-595)) s10487x1_2 s10487x2_3
private theorem s10487x0_3 : Sum (candidate 10487) 1 406 98 := join (a:=1) (n:=192) (m:=214) (z:=(-1680)) (w:=1778) s10487x0_1 s10487x1_3
private theorem p10487x0_1 : Sum (page 10487) 0 32 87837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10487x1_2 : Sum (page 10487) 32 32 (-70714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10487x0_2 : Sum (page 10487) 0 64 17123 := join (a:=0) (n:=32) (m:=32) (z:=87837) (w:=(-70714)) p10487x0_1 p10487x1_2
private theorem p10487x2_3 : Sum (page 10487) 64 32 (-90445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10487x3_4 : Sum (page 10487) 96 32 64079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10487x2_4 : Sum (page 10487) 64 64 (-26366) := join (a:=64) (n:=32) (m:=32) (z:=(-90445)) (w:=64079) p10487x2_3 p10487x3_4
private theorem p10487x0_4 : Sum (page 10487) 0 128 (-9243) := join (a:=0) (n:=64) (m:=64) (z:=17123) (w:=(-26366)) p10487x0_2 p10487x2_4
private theorem p10487x4_5 : Sum (page 10487) 128 32 9498 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10487x5_6 : Sum (page 10487) 160 32 3041 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10487x4_6 : Sum (page 10487) 128 64 12539 := join (a:=128) (n:=32) (m:=32) (z:=9498) (w:=3041) p10487x4_5 p10487x5_6
private theorem p10487x6_7 : Sum (page 10487) 192 32 (-41807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10487x7_8 : Sum (page 10487) 224 5 12836 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10487x6_8 : Sum (page 10487) 192 37 (-28971) := join (a:=192) (n:=32) (m:=5) (z:=(-41807)) (w:=12836) p10487x6_7 p10487x7_8
private theorem p10487x4_8 : Sum (page 10487) 128 101 (-16432) := join (a:=128) (n:=64) (m:=37) (z:=12539) (w:=(-28971)) p10487x4_6 p10487x6_8
private theorem p10487x0_8 : Sum (page 10487) 0 229 (-25675) := join (a:=0) (n:=128) (m:=101) (z:=(-9243)) (w:=(-16432)) p10487x0_4 p10487x4_8
private theorem r10487 : Mixed 10487 10488 := rect_one (certify (K:=406) (blocks:=229) (s:=98) (t:=(-25675)) (by decide +kernel) s10487x0_3 p10487x0_8 (by decide +kernel))
private theorem g10487 : Mixed 10488 10499 := from_sparse (skip_interval (n:=11) (w:=0x80629028080e04018082208) (by decide +kernel))
private theorem s10499x0_1 : Sum (candidate 10499) 1 192 (-2033) := checked (by decide +kernel)
private theorem s10499x1_2 : Sum (candidate 10499) 193 192 2439 := checked (by decide +kernel)
private theorem s10499x2_3 : Sum (candidate 10499) 385 22 (-634) := checked (by decide +kernel)
private theorem s10499x1_3 : Sum (candidate 10499) 193 214 1805 := join (a:=193) (n:=192) (m:=22) (z:=2439) (w:=(-634)) s10499x1_2 s10499x2_3
private theorem s10499x0_3 : Sum (candidate 10499) 1 406 (-228) := join (a:=1) (n:=192) (m:=214) (z:=(-2033)) (w:=1805) s10499x0_1 s10499x1_3
private theorem p10499x0_1 : Sum (page 10499) 0 32 87714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10499x1_2 : Sum (page 10499) 32 32 (-70674) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10499x0_2 : Sum (page 10499) 0 64 17040 := join (a:=0) (n:=32) (m:=32) (z:=87714) (w:=(-70674)) p10499x0_1 p10499x1_2
private theorem p10499x2_3 : Sum (page 10499) 64 32 (-90259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10499x3_4 : Sum (page 10499) 96 32 64007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10499x2_4 : Sum (page 10499) 64 64 (-26252) := join (a:=64) (n:=32) (m:=32) (z:=(-90259)) (w:=64007) p10499x2_3 p10499x3_4
private theorem p10499x0_4 : Sum (page 10499) 0 128 (-9212) := join (a:=0) (n:=64) (m:=64) (z:=17040) (w:=(-26252)) p10499x0_2 p10499x2_4
private theorem p10499x4_5 : Sum (page 10499) 128 32 9519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10499x5_6 : Sum (page 10499) 160 32 3141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10499x4_6 : Sum (page 10499) 128 64 12660 := join (a:=128) (n:=32) (m:=32) (z:=9519) (w:=3141) p10499x4_5 p10499x5_6
private theorem p10499x6_7 : Sum (page 10499) 192 32 (-41668) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10499x7_8 : Sum (page 10499) 224 5 12871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10499x6_8 : Sum (page 10499) 192 37 (-28797) := join (a:=192) (n:=32) (m:=5) (z:=(-41668)) (w:=12871) p10499x6_7 p10499x7_8
private theorem p10499x4_8 : Sum (page 10499) 128 101 (-16137) := join (a:=128) (n:=64) (m:=37) (z:=12660) (w:=(-28797)) p10499x4_6 p10499x6_8
private theorem p10499x0_8 : Sum (page 10499) 0 229 (-25349) := join (a:=0) (n:=128) (m:=101) (z:=(-9212)) (w:=(-16137)) p10499x0_4 p10499x4_8
private theorem r10499 : Mixed 10499 10500 := rect_one (certify (K:=406) (blocks:=229) (s:=(-228)) (t:=(-25349)) (by decide +kernel) s10499x0_3 p10499x0_8 (by decide +kernel))
private theorem g10499 : Mixed 10500 10501 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s10501x0_1 : Sum (candidate 10501) 1 192 (-2074) := checked (by decide +kernel)
private theorem s10501x1_2 : Sum (candidate 10501) 193 192 2470 := checked (by decide +kernel)
private theorem s10501x2_3 : Sum (candidate 10501) 385 22 (-602) := checked (by decide +kernel)
private theorem s10501x1_3 : Sum (candidate 10501) 193 214 1868 := join (a:=193) (n:=192) (m:=22) (z:=2470) (w:=(-602)) s10501x1_2 s10501x2_3
private theorem s10501x0_3 : Sum (candidate 10501) 1 406 (-206) := join (a:=1) (n:=192) (m:=214) (z:=(-2074)) (w:=1868) s10501x0_1 s10501x1_3
private theorem p10501x0_1 : Sum (page 10501) 0 32 87790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10501x1_2 : Sum (page 10501) 32 32 (-70696) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10501x0_2 : Sum (page 10501) 0 64 17094 := join (a:=0) (n:=32) (m:=32) (z:=87790) (w:=(-70696)) p10501x0_1 p10501x1_2
private theorem p10501x2_3 : Sum (page 10501) 64 32 (-90257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10501x3_4 : Sum (page 10501) 96 32 64000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10501x2_4 : Sum (page 10501) 64 64 (-26257) := join (a:=64) (n:=32) (m:=32) (z:=(-90257)) (w:=64000) p10501x2_3 p10501x3_4
private theorem p10501x0_4 : Sum (page 10501) 0 128 (-9163) := join (a:=0) (n:=64) (m:=64) (z:=17094) (w:=(-26257)) p10501x0_2 p10501x2_4
private theorem p10501x4_5 : Sum (page 10501) 128 32 9484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10501x5_6 : Sum (page 10501) 160 32 3094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10501x4_6 : Sum (page 10501) 128 64 12578 := join (a:=128) (n:=32) (m:=32) (z:=9484) (w:=3094) p10501x4_5 p10501x5_6
private theorem p10501x6_7 : Sum (page 10501) 192 32 (-41639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10501x7_8 : Sum (page 10501) 224 5 12853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10501x6_8 : Sum (page 10501) 192 37 (-28786) := join (a:=192) (n:=32) (m:=5) (z:=(-41639)) (w:=12853) p10501x6_7 p10501x7_8
private theorem p10501x4_8 : Sum (page 10501) 128 101 (-16208) := join (a:=128) (n:=64) (m:=37) (z:=12578) (w:=(-28786)) p10501x4_6 p10501x6_8
private theorem p10501x0_8 : Sum (page 10501) 0 229 (-25371) := join (a:=0) (n:=128) (m:=101) (z:=(-9163)) (w:=(-16208)) p10501x0_4 p10501x4_8
private theorem r10501 : Mixed 10501 10502 := rect_one (certify (K:=406) (blocks:=229) (s:=(-206)) (t:=(-25371)) (by decide +kernel) s10501x0_3 p10501x0_8 (by decide +kernel))
private theorem g10501 : Mixed 10502 10513 := from_sparse (skip_interval (n:=11) (w:=0x402e02018100e02028203602) (by decide +kernel))
private theorem s10513x0_1 : Sum (candidate 10513) 1 192 (-1829) := checked (by decide +kernel)
private theorem s10513x1_2 : Sum (candidate 10513) 193 192 2374 := checked (by decide +kernel)
private theorem s10513x2_3 : Sum (candidate 10513) 385 21 (-592) := checked (by decide +kernel)
private theorem s10513x1_3 : Sum (candidate 10513) 193 213 1782 := join (a:=193) (n:=192) (m:=21) (z:=2374) (w:=(-592)) s10513x1_2 s10513x2_3
private theorem s10513x0_3 : Sum (candidate 10513) 1 405 (-47) := join (a:=1) (n:=192) (m:=213) (z:=(-1829)) (w:=1782) s10513x0_1 s10513x1_3
private theorem p10513x0_1 : Sum (page 10513) 0 32 87617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10513x1_2 : Sum (page 10513) 32 32 (-70638) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10513x0_2 : Sum (page 10513) 0 64 16979 := join (a:=0) (n:=32) (m:=32) (z:=87617) (w:=(-70638)) p10513x0_1 p10513x1_2
private theorem p10513x2_3 : Sum (page 10513) 64 32 (-90186) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10513x3_4 : Sum (page 10513) 96 32 63994 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10513x2_4 : Sum (page 10513) 64 64 (-26192) := join (a:=64) (n:=32) (m:=32) (z:=(-90186)) (w:=63994) p10513x2_3 p10513x3_4
private theorem p10513x0_4 : Sum (page 10513) 0 128 (-9213) := join (a:=0) (n:=64) (m:=64) (z:=16979) (w:=(-26192)) p10513x0_2 p10513x2_4
private theorem p10513x4_5 : Sum (page 10513) 128 32 9523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10513x5_6 : Sum (page 10513) 160 32 3077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10513x4_6 : Sum (page 10513) 128 64 12600 := join (a:=128) (n:=32) (m:=32) (z:=9523) (w:=3077) p10513x4_5 p10513x5_6
private theorem p10513x6_7 : Sum (page 10513) 192 32 (-41666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10513x7_8 : Sum (page 10513) 224 5 12812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10513x6_8 : Sum (page 10513) 192 37 (-28854) := join (a:=192) (n:=32) (m:=5) (z:=(-41666)) (w:=12812) p10513x6_7 p10513x7_8
private theorem p10513x4_8 : Sum (page 10513) 128 101 (-16254) := join (a:=128) (n:=64) (m:=37) (z:=12600) (w:=(-28854)) p10513x4_6 p10513x6_8
private theorem p10513x0_8 : Sum (page 10513) 0 229 (-25467) := join (a:=0) (n:=128) (m:=101) (z:=(-9213)) (w:=(-16254)) p10513x0_4 p10513x4_8
private theorem r10513 : Mixed 10513 10514 := rect_one (certify (K:=405) (blocks:=229) (s:=(-47)) (t:=(-25467)) (by decide +kernel) s10513x0_3 p10513x0_8 (by decide +kernel))
private theorem g10513 : Mixed 10514 10529 := from_sparse (skip_interval (n:=15) (w:=0x8006020c8102202048208602068100602) (by decide +kernel))
private theorem s10529x0_1 : Sum (candidate 10529) 1 192 (-1746) := checked (by decide +kernel)
private theorem s10529x1_2 : Sum (candidate 10529) 193 192 2287 := checked (by decide +kernel)
private theorem s10529x2_3 : Sum (candidate 10529) 385 21 (-644) := checked (by decide +kernel)
private theorem s10529x1_3 : Sum (candidate 10529) 193 213 1643 := join (a:=193) (n:=192) (m:=21) (z:=2287) (w:=(-644)) s10529x1_2 s10529x2_3
private theorem s10529x0_3 : Sum (candidate 10529) 1 405 (-103) := join (a:=1) (n:=192) (m:=213) (z:=(-1746)) (w:=1643) s10529x0_1 s10529x1_3
private theorem p10529x0_1 : Sum (page 10529) 0 32 87463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10529x1_2 : Sum (page 10529) 32 32 (-70524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10529x0_2 : Sum (page 10529) 0 64 16939 := join (a:=0) (n:=32) (m:=32) (z:=87463) (w:=(-70524)) p10529x0_1 p10529x1_2
private theorem p10529x2_3 : Sum (page 10529) 64 32 (-90072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10529x3_4 : Sum (page 10529) 96 32 63886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10529x2_4 : Sum (page 10529) 64 64 (-26186) := join (a:=64) (n:=32) (m:=32) (z:=(-90072)) (w:=63886) p10529x2_3 p10529x3_4
private theorem p10529x0_4 : Sum (page 10529) 0 128 (-9247) := join (a:=0) (n:=64) (m:=64) (z:=16939) (w:=(-26186)) p10529x0_2 p10529x2_4
private theorem p10529x4_5 : Sum (page 10529) 128 32 9520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10529x5_6 : Sum (page 10529) 160 32 3077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10529x4_6 : Sum (page 10529) 128 64 12597 := join (a:=128) (n:=32) (m:=32) (z:=9520) (w:=3077) p10529x4_5 p10529x5_6
private theorem p10529x6_7 : Sum (page 10529) 192 32 (-41577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10529x7_8 : Sum (page 10529) 224 5 12816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10529x6_8 : Sum (page 10529) 192 37 (-28761) := join (a:=192) (n:=32) (m:=5) (z:=(-41577)) (w:=12816) p10529x6_7 p10529x7_8
private theorem p10529x4_8 : Sum (page 10529) 128 101 (-16164) := join (a:=128) (n:=64) (m:=37) (z:=12597) (w:=(-28761)) p10529x4_6 p10529x6_8
private theorem p10529x0_8 : Sum (page 10529) 0 229 (-25411) := join (a:=0) (n:=128) (m:=101) (z:=(-9247)) (w:=(-16164)) p10529x0_4 p10529x4_8
private theorem r10529 : Mixed 10529 10530 := rect_one (certify (K:=405) (blocks:=229) (s:=(-103)) (t:=(-25411)) (by decide +kernel) s10529x0_3 p10529x0_8 (by decide +kernel))
private theorem g10529 : Mixed 10530 10531 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s10531x0_1 : Sum (candidate 10531) 1 192 (-1728) := checked (by decide +kernel)
private theorem s10531x1_2 : Sum (candidate 10531) 193 192 2303 := checked (by decide +kernel)
private theorem s10531x2_3 : Sum (candidate 10531) 385 20 (-583) := checked (by decide +kernel)
private theorem s10531x1_3 : Sum (candidate 10531) 193 212 1720 := join (a:=193) (n:=192) (m:=20) (z:=2303) (w:=(-583)) s10531x1_2 s10531x2_3
private theorem s10531x0_3 : Sum (candidate 10531) 1 404 (-8) := join (a:=1) (n:=192) (m:=212) (z:=(-1728)) (w:=1720) s10531x0_1 s10531x1_3
private theorem p10531x0_1 : Sum (page 10531) 0 32 87483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10531x1_2 : Sum (page 10531) 32 32 (-70474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10531x0_2 : Sum (page 10531) 0 64 17009 := join (a:=0) (n:=32) (m:=32) (z:=87483) (w:=(-70474)) p10531x0_1 p10531x1_2
private theorem p10531x2_3 : Sum (page 10531) 64 32 (-90035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10531x3_4 : Sum (page 10531) 96 32 63883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10531x2_4 : Sum (page 10531) 64 64 (-26152) := join (a:=64) (n:=32) (m:=32) (z:=(-90035)) (w:=63883) p10531x2_3 p10531x3_4
private theorem p10531x0_4 : Sum (page 10531) 0 128 (-9143) := join (a:=0) (n:=64) (m:=64) (z:=17009) (w:=(-26152)) p10531x0_2 p10531x2_4
private theorem p10531x4_5 : Sum (page 10531) 128 32 9461 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10531x5_6 : Sum (page 10531) 160 32 3013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10531x4_6 : Sum (page 10531) 128 64 12474 := join (a:=128) (n:=32) (m:=32) (z:=9461) (w:=3013) p10531x4_5 p10531x5_6
private theorem p10531x6_7 : Sum (page 10531) 192 32 (-41585) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10531x7_8 : Sum (page 10531) 224 5 12811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10531x6_8 : Sum (page 10531) 192 37 (-28774) := join (a:=192) (n:=32) (m:=5) (z:=(-41585)) (w:=12811) p10531x6_7 p10531x7_8
private theorem p10531x4_8 : Sum (page 10531) 128 101 (-16300) := join (a:=128) (n:=64) (m:=37) (z:=12474) (w:=(-28774)) p10531x4_6 p10531x6_8
private theorem p10531x0_8 : Sum (page 10531) 0 229 (-25443) := join (a:=0) (n:=128) (m:=101) (z:=(-9143)) (w:=(-16300)) p10531x0_4 p10531x4_8
private theorem r10531 : Mixed 10531 10532 := rect_one (certify (K:=404) (blocks:=229) (s:=(-8)) (t:=(-25443)) (by decide +kernel) s10531x0_3 p10531x0_8 (by decide +kernel))
private theorem g10531 : Mixed 10532 10559 := from_sparse (skip_interval (n:=27) (w:=0x83604028087a08018080e041a808061006808a604048085208028080604) (by decide +kernel))
private theorem s10559x0_1 : Sum (candidate 10559) 1 192 (-2020) := checked (by decide +kernel)
private theorem s10559x1_2 : Sum (candidate 10559) 193 192 2498 := checked (by decide +kernel)
private theorem s10559x2_3 : Sum (candidate 10559) 385 19 (-573) := checked (by decide +kernel)
private theorem s10559x1_3 : Sum (candidate 10559) 193 211 1925 := join (a:=193) (n:=192) (m:=19) (z:=2498) (w:=(-573)) s10559x1_2 s10559x2_3
private theorem s10559x0_3 : Sum (candidate 10559) 1 403 (-95) := join (a:=1) (n:=192) (m:=211) (z:=(-2020)) (w:=1925) s10559x0_1 s10559x1_3
private theorem p10559x0_1 : Sum (page 10559) 0 32 87246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10559x1_2 : Sum (page 10559) 32 32 (-70299) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10559x0_2 : Sum (page 10559) 0 64 16947 := join (a:=0) (n:=32) (m:=32) (z:=87246) (w:=(-70299)) p10559x0_1 p10559x1_2
private theorem p10559x2_3 : Sum (page 10559) 64 32 (-89785) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10559x3_4 : Sum (page 10559) 96 32 63738 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10559x2_4 : Sum (page 10559) 64 64 (-26047) := join (a:=64) (n:=32) (m:=32) (z:=(-89785)) (w:=63738) p10559x2_3 p10559x3_4
private theorem p10559x0_4 : Sum (page 10559) 0 128 (-9100) := join (a:=0) (n:=64) (m:=64) (z:=16947) (w:=(-26047)) p10559x0_2 p10559x2_4
private theorem p10559x4_5 : Sum (page 10559) 128 32 9466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10559x5_6 : Sum (page 10559) 160 32 3104 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10559x4_6 : Sum (page 10559) 128 64 12570 := join (a:=128) (n:=32) (m:=32) (z:=9466) (w:=3104) p10559x4_5 p10559x5_6
private theorem p10559x6_7 : Sum (page 10559) 192 32 (-41531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10559x7_8 : Sum (page 10559) 224 5 12768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10559x6_8 : Sum (page 10559) 192 37 (-28763) := join (a:=192) (n:=32) (m:=5) (z:=(-41531)) (w:=12768) p10559x6_7 p10559x7_8
private theorem p10559x4_8 : Sum (page 10559) 128 101 (-16193) := join (a:=128) (n:=64) (m:=37) (z:=12570) (w:=(-28763)) p10559x4_6 p10559x6_8
private theorem p10559x0_8 : Sum (page 10559) 0 229 (-25293) := join (a:=0) (n:=128) (m:=101) (z:=(-9100)) (w:=(-16193)) p10559x0_4 p10559x4_8
private theorem r10559 : Mixed 10559 10560 := rect_one (certify (K:=403) (blocks:=229) (s:=(-95)) (t:=(-25293)) (by decide +kernel) s10559x0_3 p10559x0_8 (by decide +kernel))
private theorem g10559 : Mixed 10560 10567 := from_sparse (skip_interval (n:=7) (w:=0x80a04018087640) (by decide +kernel))
private theorem s10567x0_1 : Sum (candidate 10567) 1 192 (-1876) := checked (by decide +kernel)
private theorem s10567x1_2 : Sum (candidate 10567) 193 192 2412 := checked (by decide +kernel)
private theorem s10567x2_3 : Sum (candidate 10567) 385 21 (-713) := checked (by decide +kernel)
private theorem s10567x1_3 : Sum (candidate 10567) 193 213 1699 := join (a:=193) (n:=192) (m:=21) (z:=2412) (w:=(-713)) s10567x1_2 s10567x2_3
private theorem s10567x0_3 : Sum (candidate 10567) 1 405 (-177) := join (a:=1) (n:=192) (m:=213) (z:=(-1876)) (w:=1699) s10567x0_1 s10567x1_3
private theorem p10567x0_1 : Sum (page 10567) 0 32 87200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10567x1_2 : Sum (page 10567) 32 32 (-70272) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10567x0_2 : Sum (page 10567) 0 64 16928 := join (a:=0) (n:=32) (m:=32) (z:=87200) (w:=(-70272)) p10567x0_1 p10567x1_2
private theorem p10567x2_3 : Sum (page 10567) 64 32 (-89707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10567x3_4 : Sum (page 10567) 96 32 63645 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10567x2_4 : Sum (page 10567) 64 64 (-26062) := join (a:=64) (n:=32) (m:=32) (z:=(-89707)) (w:=63645) p10567x2_3 p10567x3_4
private theorem p10567x0_4 : Sum (page 10567) 0 128 (-9134) := join (a:=0) (n:=64) (m:=64) (z:=16928) (w:=(-26062)) p10567x0_2 p10567x2_4
private theorem p10567x4_5 : Sum (page 10567) 128 32 9419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10567x5_6 : Sum (page 10567) 160 32 3052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10567x4_6 : Sum (page 10567) 128 64 12471 := join (a:=128) (n:=32) (m:=32) (z:=9419) (w:=3052) p10567x4_5 p10567x5_6
private theorem p10567x6_7 : Sum (page 10567) 192 32 (-41449) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10567x7_8 : Sum (page 10567) 224 4 9940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10567x6_8 : Sum (page 10567) 192 36 (-31509) := join (a:=192) (n:=32) (m:=4) (z:=(-41449)) (w:=9940) p10567x6_7 p10567x7_8
private theorem p10567x4_8 : Sum (page 10567) 128 100 (-19038) := join (a:=128) (n:=64) (m:=36) (z:=12471) (w:=(-31509)) p10567x4_6 p10567x6_8
private theorem p10567x0_8 : Sum (page 10567) 0 228 (-28172) := join (a:=0) (n:=128) (m:=100) (z:=(-9134)) (w:=(-19038)) p10567x0_4 p10567x4_8
private theorem r10567 : Mixed 10567 10568 := rect_one (certify (K:=405) (blocks:=228) (s:=(-177)) (t:=(-28172)) (by decide +kernel) s10567x0_3 p10567x0_8 (by decide +kernel))
private theorem g10567 : Mixed 10568 10589 := from_sparse (skip_interval (n:=21) (w:=0x4018080a08098080604238080e1004808c204058080608) (by decide +kernel))
private theorem s10589x0_1 : Sum (candidate 10589) 1 192 (-1821) := checked (by decide +kernel)
private theorem s10589x1_2 : Sum (candidate 10589) 193 192 2304 := checked (by decide +kernel)
private theorem s10589x2_3 : Sum (candidate 10589) 385 20 (-711) := checked (by decide +kernel)
private theorem s10589x1_3 : Sum (candidate 10589) 193 212 1593 := join (a:=193) (n:=192) (m:=20) (z:=2304) (w:=(-711)) s10589x1_2 s10589x2_3
private theorem s10589x0_3 : Sum (candidate 10589) 1 404 (-228) := join (a:=1) (n:=192) (m:=212) (z:=(-1821)) (w:=1593) s10589x0_1 s10589x1_3
private theorem p10589x0_1 : Sum (page 10589) 0 32 86977 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10589x1_2 : Sum (page 10589) 32 32 (-70054) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10589x0_2 : Sum (page 10589) 0 64 16923 := join (a:=0) (n:=32) (m:=32) (z:=86977) (w:=(-70054)) p10589x0_1 p10589x1_2
private theorem p10589x2_3 : Sum (page 10589) 64 32 (-89528) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10589x3_4 : Sum (page 10589) 96 32 63522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10589x2_4 : Sum (page 10589) 64 64 (-26006) := join (a:=64) (n:=32) (m:=32) (z:=(-89528)) (w:=63522) p10589x2_3 p10589x3_4
private theorem p10589x0_4 : Sum (page 10589) 0 128 (-9083) := join (a:=0) (n:=64) (m:=64) (z:=16923) (w:=(-26006)) p10589x0_2 p10589x2_4
private theorem p10589x4_5 : Sum (page 10589) 128 32 9422 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10589x5_6 : Sum (page 10589) 160 32 3047 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10589x4_6 : Sum (page 10589) 128 64 12469 := join (a:=128) (n:=32) (m:=32) (z:=9422) (w:=3047) p10589x4_5 p10589x5_6
private theorem p10589x6_7 : Sum (page 10589) 192 32 (-41347) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10589x7_8 : Sum (page 10589) 224 4 9910 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10589x6_8 : Sum (page 10589) 192 36 (-31437) := join (a:=192) (n:=32) (m:=4) (z:=(-41347)) (w:=9910) p10589x6_7 p10589x7_8
private theorem p10589x4_8 : Sum (page 10589) 128 100 (-18968) := join (a:=128) (n:=64) (m:=36) (z:=12469) (w:=(-31437)) p10589x4_6 p10589x6_8
private theorem p10589x0_8 : Sum (page 10589) 0 228 (-28051) := join (a:=0) (n:=128) (m:=100) (z:=(-9083)) (w:=(-18968)) p10589x0_4 p10589x4_8
private theorem r10589 : Mixed 10589 10590 := rect_one (certify (K:=404) (blocks:=228) (s:=(-228)) (t:=(-28051)) (by decide +kernel) s10589x0_3 p10589x0_8 (by decide +kernel))
private theorem g10589 : Mixed 10590 10597 := from_sparse (skip_interval (n:=7) (w:=0x100a02048800e02) (by decide +kernel))
private theorem s10597x0_1 : Sum (candidate 10597) 1 192 (-1964) := checked (by decide +kernel)
private theorem s10597x1_2 : Sum (candidate 10597) 193 192 2466 := checked (by decide +kernel)
private theorem s10597x2_3 : Sum (candidate 10597) 385 20 (-704) := checked (by decide +kernel)
private theorem s10597x1_3 : Sum (candidate 10597) 193 212 1762 := join (a:=193) (n:=192) (m:=20) (z:=2466) (w:=(-704)) s10597x1_2 s10597x2_3
private theorem s10597x0_3 : Sum (candidate 10597) 1 404 (-202) := join (a:=1) (n:=192) (m:=212) (z:=(-1964)) (w:=1762) s10597x0_1 s10597x1_3
private theorem p10597x0_1 : Sum (page 10597) 0 32 86937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10597x1_2 : Sum (page 10597) 32 32 (-70100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10597x0_2 : Sum (page 10597) 0 64 16837 := join (a:=0) (n:=32) (m:=32) (z:=86937) (w:=(-70100)) p10597x0_1 p10597x1_2
private theorem p10597x2_3 : Sum (page 10597) 64 32 (-89465) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10597x3_4 : Sum (page 10597) 96 32 63427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10597x2_4 : Sum (page 10597) 64 64 (-26038) := join (a:=64) (n:=32) (m:=32) (z:=(-89465)) (w:=63427) p10597x2_3 p10597x3_4
private theorem p10597x0_4 : Sum (page 10597) 0 128 (-9201) := join (a:=0) (n:=64) (m:=64) (z:=16837) (w:=(-26038)) p10597x0_2 p10597x2_4
private theorem p10597x4_5 : Sum (page 10597) 128 32 9416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10597x5_6 : Sum (page 10597) 160 32 3095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10597x4_6 : Sum (page 10597) 128 64 12511 := join (a:=128) (n:=32) (m:=32) (z:=9416) (w:=3095) p10597x4_5 p10597x5_6
private theorem p10597x6_7 : Sum (page 10597) 192 32 (-41327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10597x7_8 : Sum (page 10597) 224 4 9940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10597x6_8 : Sum (page 10597) 192 36 (-31387) := join (a:=192) (n:=32) (m:=4) (z:=(-41327)) (w:=9940) p10597x6_7 p10597x7_8
private theorem p10597x4_8 : Sum (page 10597) 128 100 (-18876) := join (a:=128) (n:=64) (m:=36) (z:=12511) (w:=(-31387)) p10597x4_6 p10597x6_8
private theorem p10597x0_8 : Sum (page 10597) 0 228 (-28077) := join (a:=0) (n:=128) (m:=100) (z:=(-9201)) (w:=(-18876)) p10597x0_4 p10597x4_8
private theorem r10597 : Mixed 10597 10598 := rect_one (certify (K:=404) (blocks:=228) (s:=(-202)) (t:=(-28077)) (by decide +kernel) s10597x0_3 p10597x0_8 (by decide +kernel))
private theorem g10597 : Mixed 10598 10601 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem h0_1 : Mixed 10151 10152 := r10151
private theorem h1_2 : Mixed 10152 10159 := g10151
private theorem h2_3 : Mixed 10159 10160 := r10159
private theorem h1_3 : Mixed 10152 10160 := mixed_join (b:=10159) h1_2 h2_3
private theorem h0_3 : Mixed 10151 10160 := mixed_join (b:=10152) h0_1 h1_3
private theorem h3_4 : Mixed 10160 10163 := g10159
private theorem h4_5 : Mixed 10163 10164 := r10163
private theorem h5_6 : Mixed 10164 10169 := g10163
private theorem h4_6 : Mixed 10163 10169 := mixed_join (b:=10164) h4_5 h5_6
private theorem h3_6 : Mixed 10160 10169 := mixed_join (b:=10163) h3_4 h4_6
private theorem h0_6 : Mixed 10151 10169 := mixed_join (b:=10160) h0_3 h3_6
private theorem h6_7 : Mixed 10169 10170 := r10169
private theorem h7_8 : Mixed 10170 10177 := g10169
private theorem h8_9 : Mixed 10177 10178 := r10177
private theorem h7_9 : Mixed 10170 10178 := mixed_join (b:=10177) h7_8 h8_9
private theorem h6_9 : Mixed 10169 10178 := mixed_join (b:=10170) h6_7 h7_9
private theorem h9_10 : Mixed 10178 10181 := g10177
private theorem h10_11 : Mixed 10181 10182 := r10181
private theorem h11_12 : Mixed 10182 10193 := g10181
private theorem h10_12 : Mixed 10181 10193 := mixed_join (b:=10182) h10_11 h11_12
private theorem h9_12 : Mixed 10178 10193 := mixed_join (b:=10181) h9_10 h10_12
private theorem h6_12 : Mixed 10169 10193 := mixed_join (b:=10178) h6_9 h9_12
private theorem h0_12 : Mixed 10151 10193 := mixed_join (b:=10169) h0_6 h6_12
private theorem h12_13 : Mixed 10193 10194 := r10193
private theorem h13_14 : Mixed 10194 10201 := g10193
private theorem h14_15 : Mixed 10201 10202 := r10201
private theorem h13_15 : Mixed 10194 10202 := mixed_join (b:=10201) h13_14 h14_15
private theorem h12_15 : Mixed 10193 10202 := mixed_join (b:=10194) h12_13 h13_15
private theorem h15_16 : Mixed 10202 10211 := g10201
private theorem h16_17 : Mixed 10211 10212 := r10211
private theorem h17_18 : Mixed 10212 10223 := g10211
private theorem h16_18 : Mixed 10211 10223 := mixed_join (b:=10212) h16_17 h17_18
private theorem h15_18 : Mixed 10202 10223 := mixed_join (b:=10211) h15_16 h16_18
private theorem h12_18 : Mixed 10193 10223 := mixed_join (b:=10202) h12_15 h15_18
private theorem h18_19 : Mixed 10223 10224 := r10223
private theorem h19_20 : Mixed 10224 10243 := g10223
private theorem h20_21 : Mixed 10243 10244 := r10243
private theorem h19_21 : Mixed 10224 10244 := mixed_join (b:=10243) h19_20 h20_21
private theorem h18_21 : Mixed 10223 10244 := mixed_join (b:=10224) h18_19 h19_21
private theorem h21_22 : Mixed 10244 10247 := g10243
private theorem h22_23 : Mixed 10247 10248 := r10247
private theorem h23_24 : Mixed 10248 10253 := g10247
private theorem h22_24 : Mixed 10247 10253 := mixed_join (b:=10248) h22_23 h23_24
private theorem h21_24 : Mixed 10244 10253 := mixed_join (b:=10247) h21_22 h22_24
private theorem h18_24 : Mixed 10223 10253 := mixed_join (b:=10244) h18_21 h21_24
private theorem h12_24 : Mixed 10193 10253 := mixed_join (b:=10223) h12_18 h18_24
private theorem h0_24 : Mixed 10151 10253 := mixed_join (b:=10193) h0_12 h12_24
private theorem h24_25 : Mixed 10253 10254 := r10253
private theorem h25_26 : Mixed 10254 10259 := g10253
private theorem h26_27 : Mixed 10259 10260 := r10259
private theorem h25_27 : Mixed 10254 10260 := mixed_join (b:=10259) h25_26 h26_27
private theorem h24_27 : Mixed 10253 10260 := mixed_join (b:=10254) h24_25 h25_27
private theorem h27_28 : Mixed 10260 10267 := g10259
private theorem h28_29 : Mixed 10267 10268 := r10267
private theorem h29_30 : Mixed 10268 10271 := g10267
private theorem h28_30 : Mixed 10267 10271 := mixed_join (b:=10268) h28_29 h29_30
private theorem h27_30 : Mixed 10260 10271 := mixed_join (b:=10267) h27_28 h28_30
private theorem h24_30 : Mixed 10253 10271 := mixed_join (b:=10260) h24_27 h27_30
private theorem h30_31 : Mixed 10271 10272 := r10271
private theorem h31_32 : Mixed 10272 10273 := g10271
private theorem h32_33 : Mixed 10273 10274 := r10273
private theorem h31_33 : Mixed 10272 10274 := mixed_join (b:=10273) h31_32 h32_33
private theorem h30_33 : Mixed 10271 10274 := mixed_join (b:=10272) h30_31 h31_33
private theorem h33_34 : Mixed 10274 10289 := g10273
private theorem h34_35 : Mixed 10289 10290 := r10289
private theorem h35_36 : Mixed 10290 10301 := g10289
private theorem h34_36 : Mixed 10289 10301 := mixed_join (b:=10290) h34_35 h35_36
private theorem h33_36 : Mixed 10274 10301 := mixed_join (b:=10289) h33_34 h34_36
private theorem h30_36 : Mixed 10271 10301 := mixed_join (b:=10274) h30_33 h33_36
private theorem h24_36 : Mixed 10253 10301 := mixed_join (b:=10271) h24_30 h30_36
private theorem h36_37 : Mixed 10301 10302 := r10301
private theorem h37_38 : Mixed 10302 10303 := g10301
private theorem h38_39 : Mixed 10303 10304 := r10303
private theorem h37_39 : Mixed 10302 10304 := mixed_join (b:=10303) h37_38 h38_39
private theorem h36_39 : Mixed 10301 10304 := mixed_join (b:=10302) h36_37 h37_39
private theorem h39_40 : Mixed 10304 10313 := g10303
private theorem h40_41 : Mixed 10313 10314 := r10313
private theorem h41_42 : Mixed 10314 10321 := g10313
private theorem h40_42 : Mixed 10313 10321 := mixed_join (b:=10314) h40_41 h41_42
private theorem h39_42 : Mixed 10304 10321 := mixed_join (b:=10313) h39_40 h40_42
private theorem h36_42 : Mixed 10301 10321 := mixed_join (b:=10304) h36_39 h39_42
private theorem h42_43 : Mixed 10321 10322 := r10321
private theorem h43_44 : Mixed 10322 10331 := g10321
private theorem h44_45 : Mixed 10331 10332 := r10331
private theorem h43_45 : Mixed 10322 10332 := mixed_join (b:=10331) h43_44 h44_45
private theorem h42_45 : Mixed 10321 10332 := mixed_join (b:=10322) h42_43 h43_45
private theorem h45_46 : Mixed 10332 10333 := g10331
private theorem h46_47 : Mixed 10333 10334 := r10333
private theorem h47_48 : Mixed 10334 10337 := g10333
private theorem h46_48 : Mixed 10333 10337 := mixed_join (b:=10334) h46_47 h47_48
private theorem h45_48 : Mixed 10332 10337 := mixed_join (b:=10333) h45_46 h46_48
private theorem h42_48 : Mixed 10321 10337 := mixed_join (b:=10332) h42_45 h45_48
private theorem h36_48 : Mixed 10301 10337 := mixed_join (b:=10321) h36_42 h42_48
private theorem h24_48 : Mixed 10253 10337 := mixed_join (b:=10301) h24_36 h36_48
private theorem h0_48 : Mixed 10151 10337 := mixed_join (b:=10253) h0_24 h24_48
private theorem h48_49 : Mixed 10337 10338 := r10337
private theorem h49_50 : Mixed 10338 10343 := g10337
private theorem h50_51 : Mixed 10343 10344 := r10343
private theorem h49_51 : Mixed 10338 10344 := mixed_join (b:=10343) h49_50 h50_51
private theorem h48_51 : Mixed 10337 10344 := mixed_join (b:=10338) h48_49 h49_51
private theorem h51_52 : Mixed 10344 10357 := g10343
private theorem h52_53 : Mixed 10357 10358 := r10357
private theorem h53_54 : Mixed 10358 10369 := g10357
private theorem h52_54 : Mixed 10357 10369 := mixed_join (b:=10358) h52_53 h53_54
private theorem h51_54 : Mixed 10344 10369 := mixed_join (b:=10357) h51_52 h52_54
private theorem h48_54 : Mixed 10337 10369 := mixed_join (b:=10344) h48_51 h51_54
private theorem h54_55 : Mixed 10369 10370 := r10369
private theorem h55_56 : Mixed 10370 10391 := g10369
private theorem h56_57 : Mixed 10391 10392 := r10391
private theorem h55_57 : Mixed 10370 10392 := mixed_join (b:=10391) h55_56 h56_57
private theorem h54_57 : Mixed 10369 10392 := mixed_join (b:=10370) h54_55 h55_57
private theorem h57_58 : Mixed 10392 10399 := g10391
private theorem h58_59 : Mixed 10399 10400 := r10399
private theorem h59_60 : Mixed 10400 10427 := g10399
private theorem h58_60 : Mixed 10399 10427 := mixed_join (b:=10400) h58_59 h59_60
private theorem h57_60 : Mixed 10392 10427 := mixed_join (b:=10399) h57_58 h58_60
private theorem h54_60 : Mixed 10369 10427 := mixed_join (b:=10392) h54_57 h57_60
private theorem h48_60 : Mixed 10337 10427 := mixed_join (b:=10369) h48_54 h54_60
private theorem h60_61 : Mixed 10427 10428 := r10427
private theorem h61_62 : Mixed 10428 10429 := g10427
private theorem h62_63 : Mixed 10429 10430 := r10429
private theorem h61_63 : Mixed 10428 10430 := mixed_join (b:=10429) h61_62 h62_63
private theorem h60_63 : Mixed 10427 10430 := mixed_join (b:=10428) h60_61 h61_63
private theorem h63_64 : Mixed 10430 10433 := g10429
private theorem h64_65 : Mixed 10433 10434 := r10433
private theorem h65_66 : Mixed 10434 10453 := g10433
private theorem h64_66 : Mixed 10433 10453 := mixed_join (b:=10434) h64_65 h65_66
private theorem h63_66 : Mixed 10430 10453 := mixed_join (b:=10433) h63_64 h64_66
private theorem h60_66 : Mixed 10427 10453 := mixed_join (b:=10430) h60_63 h63_66
private theorem h66_67 : Mixed 10453 10454 := r10453
private theorem h67_68 : Mixed 10454 10457 := g10453
private theorem h68_69 : Mixed 10457 10458 := r10457
private theorem h67_69 : Mixed 10454 10458 := mixed_join (b:=10457) h67_68 h68_69
private theorem h66_69 : Mixed 10453 10458 := mixed_join (b:=10454) h66_67 h67_69
private theorem h69_70 : Mixed 10458 10459 := g10457
private theorem h70_71 : Mixed 10459 10460 := r10459
private theorem h71_72 : Mixed 10460 10463 := g10459
private theorem h70_72 : Mixed 10459 10463 := mixed_join (b:=10460) h70_71 h71_72
private theorem h69_72 : Mixed 10458 10463 := mixed_join (b:=10459) h69_70 h70_72
private theorem h66_72 : Mixed 10453 10463 := mixed_join (b:=10458) h66_69 h69_72
private theorem h60_72 : Mixed 10427 10463 := mixed_join (b:=10453) h60_66 h66_72
private theorem h48_72 : Mixed 10337 10463 := mixed_join (b:=10427) h48_60 h60_72
private theorem h72_73 : Mixed 10463 10464 := r10463
private theorem h73_74 : Mixed 10464 10477 := g10463
private theorem h74_75 : Mixed 10477 10478 := r10477
private theorem h73_75 : Mixed 10464 10478 := mixed_join (b:=10477) h73_74 h74_75
private theorem h72_75 : Mixed 10463 10478 := mixed_join (b:=10464) h72_73 h73_75
private theorem h75_76 : Mixed 10478 10487 := g10477
private theorem h76_77 : Mixed 10487 10488 := r10487
private theorem h77_78 : Mixed 10488 10499 := g10487
private theorem h76_78 : Mixed 10487 10499 := mixed_join (b:=10488) h76_77 h77_78
private theorem h75_78 : Mixed 10478 10499 := mixed_join (b:=10487) h75_76 h76_78
private theorem h72_78 : Mixed 10463 10499 := mixed_join (b:=10478) h72_75 h75_78
private theorem h78_79 : Mixed 10499 10500 := r10499
private theorem h79_80 : Mixed 10500 10501 := g10499
private theorem h80_81 : Mixed 10501 10502 := r10501
private theorem h79_81 : Mixed 10500 10502 := mixed_join (b:=10501) h79_80 h80_81
private theorem h78_81 : Mixed 10499 10502 := mixed_join (b:=10500) h78_79 h79_81
private theorem h81_82 : Mixed 10502 10513 := g10501
private theorem h82_83 : Mixed 10513 10514 := r10513
private theorem h83_84 : Mixed 10514 10529 := g10513
private theorem h82_84 : Mixed 10513 10529 := mixed_join (b:=10514) h82_83 h83_84
private theorem h81_84 : Mixed 10502 10529 := mixed_join (b:=10513) h81_82 h82_84
private theorem h78_84 : Mixed 10499 10529 := mixed_join (b:=10502) h78_81 h81_84
private theorem h72_84 : Mixed 10463 10529 := mixed_join (b:=10499) h72_78 h78_84
private theorem h84_85 : Mixed 10529 10530 := r10529
private theorem h85_86 : Mixed 10530 10531 := g10529
private theorem h86_87 : Mixed 10531 10532 := r10531
private theorem h85_87 : Mixed 10530 10532 := mixed_join (b:=10531) h85_86 h86_87
private theorem h84_87 : Mixed 10529 10532 := mixed_join (b:=10530) h84_85 h85_87
private theorem h87_88 : Mixed 10532 10559 := g10531
private theorem h88_89 : Mixed 10559 10560 := r10559
private theorem h89_90 : Mixed 10560 10567 := g10559
private theorem h88_90 : Mixed 10559 10567 := mixed_join (b:=10560) h88_89 h89_90
private theorem h87_90 : Mixed 10532 10567 := mixed_join (b:=10559) h87_88 h88_90
private theorem h84_90 : Mixed 10529 10567 := mixed_join (b:=10532) h84_87 h87_90
private theorem h90_91 : Mixed 10567 10568 := r10567
private theorem h91_92 : Mixed 10568 10589 := g10567
private theorem h92_93 : Mixed 10589 10590 := r10589
private theorem h91_93 : Mixed 10568 10590 := mixed_join (b:=10589) h91_92 h92_93
private theorem h90_93 : Mixed 10567 10590 := mixed_join (b:=10568) h90_91 h91_93
private theorem h93_94 : Mixed 10590 10597 := g10589
private theorem h94_95 : Mixed 10597 10598 := r10597
private theorem h95_96 : Mixed 10598 10601 := g10597
private theorem h94_96 : Mixed 10597 10601 := mixed_join (b:=10598) h94_95 h95_96
private theorem h93_96 : Mixed 10590 10601 := mixed_join (b:=10597) h93_94 h94_96
private theorem h90_96 : Mixed 10567 10601 := mixed_join (b:=10590) h90_93 h93_96
private theorem h84_96 : Mixed 10529 10601 := mixed_join (b:=10567) h84_90 h90_96
private theorem h72_96 : Mixed 10463 10601 := mixed_join (b:=10529) h72_84 h84_96
private theorem h48_96 : Mixed 10337 10601 := mixed_join (b:=10463) h48_72 h72_96
private theorem h0_96 : Mixed 10151 10601 := mixed_join (b:=10337) h0_48 h48_96
public theorem rows : Mixed 10151 10601 := h0_96
end ButheNumeric.Rect.RectGroup027
