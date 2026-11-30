module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup209
private theorem s103913x0_1 : Sum (candidate 103913) 1 128 (-390) := checked (by decide +kernel)
private theorem p103913x0_1 : Sum (page 103913) 0 32 8835 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103913x1_2 : Sum (page 103913) 32 32 (-7151) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103913x2_3 : Sum (page 103913) 64 9 4467 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103913x1_3 : Sum (page 103913) 32 41 (-2684) := join (a:=32) (n:=32) (m:=9) (z:=(-7151)) (w:=4467) p103913x1_2 p103913x2_3
private theorem p103913x0_3 : Sum (page 103913) 0 73 6151 := join (a:=0) (n:=32) (m:=41) (z:=8835) (w:=(-2684)) p103913x0_1 p103913x1_3
private theorem r103913 : Mixed 103913 103914 := rect_one (certify (K:=128) (blocks:=73) (s:=(-390)) (t:=6151) (by decide +kernel) s103913x0_1 p103913x0_3 (by decide +kernel))
private theorem g103913 : Mixed 103914 103919 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s103919x0_1 : Sum (candidate 103919) 1 128 (-407) := checked (by decide +kernel)
private theorem p103919x0_1 : Sum (page 103919) 0 32 8835 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103919x1_2 : Sum (page 103919) 32 32 (-7136) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103919x2_3 : Sum (page 103919) 64 9 4469 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103919x1_3 : Sum (page 103919) 32 41 (-2667) := join (a:=32) (n:=32) (m:=9) (z:=(-7136)) (w:=4469) p103919x1_2 p103919x2_3
private theorem p103919x0_3 : Sum (page 103919) 0 73 6168 := join (a:=0) (n:=32) (m:=41) (z:=8835) (w:=(-2667)) p103919x0_1 p103919x1_3
private theorem r103919 : Mixed 103919 103920 := rect_one (certify (K:=128) (blocks:=73) (s:=(-407)) (t:=6168) (by decide +kernel) s103919x0_1 p103919x0_3 (by decide +kernel))
private theorem g103919 : Mixed 103920 103951 := from_sparse (skip_interval (n:=31) (w:=0x82604018080a080380812043c8082ecb018084a04158080608338083204288082210) (by decide +kernel))
private theorem s103951x0_1 : Sum (candidate 103951) 1 128 (-437) := checked (by decide +kernel)
private theorem p103951x0_1 : Sum (page 103951) 0 32 8845 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103951x1_2 : Sum (page 103951) 32 32 (-7127) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103951x2_3 : Sum (page 103951) 64 9 4480 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103951x1_3 : Sum (page 103951) 32 41 (-2647) := join (a:=32) (n:=32) (m:=9) (z:=(-7127)) (w:=4480) p103951x1_2 p103951x2_3
private theorem p103951x0_3 : Sum (page 103951) 0 73 6198 := join (a:=0) (n:=32) (m:=41) (z:=8845) (w:=(-2647)) p103951x0_1 p103951x1_3
private theorem r103951 : Mixed 103951 103952 := rect_one (certify (K:=128) (blocks:=73) (s:=(-437)) (t:=6198) (by decide +kernel) s103951x0_1 p103951x0_3 (by decide +kernel))
private theorem g103951 : Mixed 103952 103963 := from_sparse (skip_interval (n:=11) (w:=0x81608048080e04028080610) (by decide +kernel))
private theorem s103963x0_1 : Sum (candidate 103963) 1 128 (-415) := checked (by decide +kernel)
private theorem p103963x0_1 : Sum (page 103963) 0 32 8848 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103963x1_2 : Sum (page 103963) 32 32 (-7146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103963x2_3 : Sum (page 103963) 64 9 4474 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103963x1_3 : Sum (page 103963) 32 41 (-2672) := join (a:=32) (n:=32) (m:=9) (z:=(-7146)) (w:=4474) p103963x1_2 p103963x2_3
private theorem p103963x0_3 : Sum (page 103963) 0 73 6176 := join (a:=0) (n:=32) (m:=41) (z:=8848) (w:=(-2672)) p103963x0_1 p103963x1_3
private theorem r103963 : Mixed 103963 103964 := rect_one (certify (K:=128) (blocks:=73) (s:=(-415)) (t:=6176) (by decide +kernel) s103963x0_1 p103963x0_3 (by decide +kernel))
private theorem g103963 : Mixed 103964 103967 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s103967x0_1 : Sum (candidate 103967) 1 128 (-415) := checked (by decide +kernel)
private theorem p103967x0_1 : Sum (page 103967) 0 32 8854 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103967x1_2 : Sum (page 103967) 32 32 (-7153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103967x2_3 : Sum (page 103967) 64 9 4475 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103967x1_3 : Sum (page 103967) 32 41 (-2678) := join (a:=32) (n:=32) (m:=9) (z:=(-7153)) (w:=4475) p103967x1_2 p103967x2_3
private theorem p103967x0_3 : Sum (page 103967) 0 73 6176 := join (a:=0) (n:=32) (m:=41) (z:=8854) (w:=(-2678)) p103967x0_1 p103967x1_3
private theorem r103967 : Mixed 103967 103968 := rect_one (certify (K:=128) (blocks:=73) (s:=(-415)) (t:=6176) (by decide +kernel) s103967x0_1 p103967x0_3 (by decide +kernel))
private theorem g103967 : Mixed 103968 103969 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s103969x0_1 : Sum (candidate 103969) 1 128 (-418) := checked (by decide +kernel)
private theorem p103969x0_1 : Sum (page 103969) 0 32 8861 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103969x1_2 : Sum (page 103969) 32 32 (-7151) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103969x2_3 : Sum (page 103969) 64 9 4469 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103969x1_3 : Sum (page 103969) 32 41 (-2682) := join (a:=32) (n:=32) (m:=9) (z:=(-7151)) (w:=4469) p103969x1_2 p103969x2_3
private theorem p103969x0_3 : Sum (page 103969) 0 73 6179 := join (a:=0) (n:=32) (m:=41) (z:=8861) (w:=(-2682)) p103969x0_1 p103969x1_3
private theorem r103969 : Mixed 103969 103970 := rect_one (certify (K:=128) (blocks:=73) (s:=(-418)) (t:=6179) (by decide +kernel) s103969x0_1 p103969x0_3 (by decide +kernel))
private theorem g103969 : Mixed 103970 103979 := from_sparse (skip_interval (n:=9) (w:=0x20d8203202568100602) (by decide +kernel))
private theorem s103979x0_1 : Sum (candidate 103979) 1 128 (-434) := checked (by decide +kernel)
private theorem p103979x0_1 : Sum (page 103979) 0 32 8892 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103979x1_2 : Sum (page 103979) 32 32 (-7173) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103979x2_3 : Sum (page 103979) 64 9 4476 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103979x1_3 : Sum (page 103979) 32 41 (-2697) := join (a:=32) (n:=32) (m:=9) (z:=(-7173)) (w:=4476) p103979x1_2 p103979x2_3
private theorem p103979x0_3 : Sum (page 103979) 0 73 6195 := join (a:=0) (n:=32) (m:=41) (z:=8892) (w:=(-2697)) p103979x0_1 p103979x1_3
private theorem r103979 : Mixed 103979 103980 := rect_one (certify (K:=128) (blocks:=73) (s:=(-434)) (t:=6195) (by decide +kernel) s103979x0_1 p103979x0_3 (by decide +kernel))
private theorem g103979 : Mixed 103980 103981 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s103981x0_1 : Sum (candidate 103981) 1 128 (-428) := checked (by decide +kernel)
private theorem p103981x0_1 : Sum (page 103981) 0 32 8892 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103981x1_2 : Sum (page 103981) 32 32 (-7179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103981x2_3 : Sum (page 103981) 64 9 4476 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103981x1_3 : Sum (page 103981) 32 41 (-2703) := join (a:=32) (n:=32) (m:=9) (z:=(-7179)) (w:=4476) p103981x1_2 p103981x2_3
private theorem p103981x0_3 : Sum (page 103981) 0 73 6189 := join (a:=0) (n:=32) (m:=41) (z:=8892) (w:=(-2703)) p103981x0_1 p103981x1_3
private theorem r103981 : Mixed 103981 103982 := rect_one (certify (K:=128) (blocks:=73) (s:=(-428)) (t:=6189) (by decide +kernel) s103981x0_1 p103981x0_3 (by decide +kernel))
private theorem g103981 : Mixed 103982 103991 := from_sparse (skip_interval (n:=9) (w:=0x2018101a02028400602) (by decide +kernel))
private theorem s103991x0_1 : Sum (candidate 103991) 1 128 (-411) := checked (by decide +kernel)
private theorem p103991x0_1 : Sum (page 103991) 0 32 8876 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103991x1_2 : Sum (page 103991) 32 32 (-7171) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103991x2_3 : Sum (page 103991) 64 9 4467 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103991x1_3 : Sum (page 103991) 32 41 (-2704) := join (a:=32) (n:=32) (m:=9) (z:=(-7171)) (w:=4467) p103991x1_2 p103991x2_3
private theorem p103991x0_3 : Sum (page 103991) 0 73 6172 := join (a:=0) (n:=32) (m:=41) (z:=8876) (w:=(-2704)) p103991x0_1 p103991x1_3
private theorem r103991 : Mixed 103991 103992 := rect_one (certify (K:=128) (blocks:=73) (s:=(-411)) (t:=6172) (by decide +kernel) s103991x0_1 p103991x0_3 (by decide +kernel))
private theorem g103991 : Mixed 103992 103993 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s103993x0_1 : Sum (candidate 103993) 1 128 (-397) := checked (by decide +kernel)
private theorem p103993x0_1 : Sum (page 103993) 0 32 8866 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103993x1_2 : Sum (page 103993) 32 32 (-7175) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103993x2_3 : Sum (page 103993) 64 9 4467 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103993x1_3 : Sum (page 103993) 32 41 (-2708) := join (a:=32) (n:=32) (m:=9) (z:=(-7175)) (w:=4467) p103993x1_2 p103993x2_3
private theorem p103993x0_3 : Sum (page 103993) 0 73 6158 := join (a:=0) (n:=32) (m:=41) (z:=8866) (w:=(-2708)) p103993x0_1 p103993x1_3
private theorem r103993 : Mixed 103993 103994 := rect_one (certify (K:=128) (blocks:=73) (s:=(-397)) (t:=6158) (by decide +kernel) s103993x0_1 p103993x0_3 (by decide +kernel))
private theorem g103993 : Mixed 103994 103997 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s103997x0_1 : Sum (candidate 103997) 1 128 (-380) := checked (by decide +kernel)
private theorem p103997x0_1 : Sum (page 103997) 0 32 8875 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103997x1_2 : Sum (page 103997) 32 32 (-7190) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103997x2_3 : Sum (page 103997) 64 9 4456 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103997x1_3 : Sum (page 103997) 32 41 (-2734) := join (a:=32) (n:=32) (m:=9) (z:=(-7190)) (w:=4456) p103997x1_2 p103997x2_3
private theorem p103997x0_3 : Sum (page 103997) 0 73 6141 := join (a:=0) (n:=32) (m:=41) (z:=8875) (w:=(-2734)) p103997x0_1 p103997x1_3
private theorem r103997 : Mixed 103997 103998 := rect_one (certify (K:=128) (blocks:=73) (s:=(-380)) (t:=6141) (by decide +kernel) s103997x0_1 p103997x0_3 (by decide +kernel))
private theorem g103997 : Mixed 103998 104003 := from_sparse (skip_interval (n:=5) (w:=0x2019000e02) (by decide +kernel))
private theorem s104003x0_1 : Sum (candidate 104003) 1 128 (-376) := checked (by decide +kernel)
private theorem p104003x0_1 : Sum (page 104003) 0 32 8866 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104003x1_2 : Sum (page 104003) 32 32 (-7179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104003x2_3 : Sum (page 104003) 64 9 4450 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104003x1_3 : Sum (page 104003) 32 41 (-2729) := join (a:=32) (n:=32) (m:=9) (z:=(-7179)) (w:=4450) p104003x1_2 p104003x2_3
private theorem p104003x0_3 : Sum (page 104003) 0 73 6137 := join (a:=0) (n:=32) (m:=41) (z:=8866) (w:=(-2729)) p104003x0_1 p104003x1_3
private theorem r104003 : Mixed 104003 104004 := rect_one (certify (K:=128) (blocks:=73) (s:=(-376)) (t:=6137) (by decide +kernel) s104003x0_1 p104003x0_3 (by decide +kernel))
private theorem g104003 : Mixed 104004 104009 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s104009x0_1 : Sum (candidate 104009) 1 128 (-360) := checked (by decide +kernel)
private theorem p104009x0_1 : Sum (page 104009) 0 32 8854 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104009x1_2 : Sum (page 104009) 32 32 (-7184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104009x2_3 : Sum (page 104009) 64 9 4451 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104009x1_3 : Sum (page 104009) 32 41 (-2733) := join (a:=32) (n:=32) (m:=9) (z:=(-7184)) (w:=4451) p104009x1_2 p104009x2_3
private theorem p104009x0_3 : Sum (page 104009) 0 73 6121 := join (a:=0) (n:=32) (m:=41) (z:=8854) (w:=(-2733)) p104009x0_1 p104009x1_3
private theorem r104009 : Mixed 104009 104010 := rect_one (certify (K:=128) (blocks:=73) (s:=(-360)) (t:=6121) (by decide +kernel) s104009x0_1 p104009x0_3 (by decide +kernel))
private theorem g104009 : Mixed 104010 104021 := from_sparse (skip_interval (n:=11) (w:=0x100602148400a02048105e02) (by decide +kernel))
private theorem s104021x0_1 : Sum (candidate 104021) 1 128 (-385) := checked (by decide +kernel)
private theorem p104021x0_1 : Sum (page 104021) 0 32 8832 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104021x1_2 : Sum (page 104021) 32 32 (-7148) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104021x2_3 : Sum (page 104021) 64 9 4462 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104021x1_3 : Sum (page 104021) 32 41 (-2686) := join (a:=32) (n:=32) (m:=9) (z:=(-7148)) (w:=4462) p104021x1_2 p104021x2_3
private theorem p104021x0_3 : Sum (page 104021) 0 73 6146 := join (a:=0) (n:=32) (m:=41) (z:=8832) (w:=(-2686)) p104021x0_1 p104021x1_3
private theorem r104021 : Mixed 104021 104022 := rect_one (certify (K:=128) (blocks:=73) (s:=(-385)) (t:=6146) (by decide +kernel) s104021x0_1 p104021x0_3 (by decide +kernel))
private theorem g104021 : Mixed 104022 104033 := from_sparse (skip_interval (n:=11) (w:=0x8036020b8106202018202202) (by decide +kernel))
private theorem s104033x0_1 : Sum (candidate 104033) 1 128 (-382) := checked (by decide +kernel)
private theorem p104033x0_1 : Sum (page 104033) 0 32 8821 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104033x1_2 : Sum (page 104033) 32 32 (-7140) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104033x2_3 : Sum (page 104033) 64 9 4462 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104033x1_3 : Sum (page 104033) 32 41 (-2678) := join (a:=32) (n:=32) (m:=9) (z:=(-7140)) (w:=4462) p104033x1_2 p104033x2_3
private theorem p104033x0_3 : Sum (page 104033) 0 73 6143 := join (a:=0) (n:=32) (m:=41) (z:=8821) (w:=(-2678)) p104033x0_1 p104033x1_3
private theorem r104033 : Mixed 104033 104034 := rect_one (certify (K:=128) (blocks:=73) (s:=(-382)) (t:=6143) (by decide +kernel) s104033x0_1 p104033x0_3 (by decide +kernel))
private theorem g104033 : Mixed 104034 104047 := from_sparse (skip_interval (n:=13) (w:=0x2028100602038201a02018100a02) (by decide +kernel))
private theorem s104047x0_1 : Sum (candidate 104047) 1 128 (-420) := checked (by decide +kernel)
private theorem p104047x0_1 : Sum (page 104047) 0 32 8837 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104047x1_2 : Sum (page 104047) 32 32 (-7119) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104047x2_3 : Sum (page 104047) 64 9 4463 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104047x1_3 : Sum (page 104047) 32 41 (-2656) := join (a:=32) (n:=32) (m:=9) (z:=(-7119)) (w:=4463) p104047x1_2 p104047x2_3
private theorem p104047x0_3 : Sum (page 104047) 0 73 6181 := join (a:=0) (n:=32) (m:=41) (z:=8837) (w:=(-2656)) p104047x0_1 p104047x1_3
private theorem r104047 : Mixed 104047 104048 := rect_one (certify (K:=128) (blocks:=73) (s:=(-420)) (t:=6181) (by decide +kernel) s104047x0_1 p104047x0_3 (by decide +kernel))
private theorem g104047 : Mixed 104048 104053 := from_sparse (skip_interval (n:=5) (w:=0x4218081210) (by decide +kernel))
private theorem s104053x0_1 : Sum (candidate 104053) 1 128 (-421) := checked (by decide +kernel)
private theorem p104053x0_1 : Sum (page 104053) 0 32 8829 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104053x1_2 : Sum (page 104053) 32 32 (-7113) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104053x2_3 : Sum (page 104053) 64 9 4466 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104053x1_3 : Sum (page 104053) 32 41 (-2647) := join (a:=32) (n:=32) (m:=9) (z:=(-7113)) (w:=4466) p104053x1_2 p104053x2_3
private theorem p104053x0_3 : Sum (page 104053) 0 73 6182 := join (a:=0) (n:=32) (m:=41) (z:=8829) (w:=(-2647)) p104053x0_1 p104053x1_3
private theorem r104053 : Mixed 104053 104054 := rect_one (certify (K:=128) (blocks:=73) (s:=(-421)) (t:=6182) (by decide +kernel) s104053x0_1 p104053x0_3 (by decide +kernel))
private theorem g104053 : Mixed 104054 104059 := from_sparse (skip_interval (n:=5) (w:=0x2088200602) (by decide +kernel))
private theorem s104059x0_1 : Sum (candidate 104059) 1 128 (-456) := checked (by decide +kernel)
private theorem p104059x0_1 : Sum (page 104059) 0 32 8862 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104059x1_2 : Sum (page 104059) 32 32 (-7116) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104059x2_3 : Sum (page 104059) 64 9 4471 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104059x1_3 : Sum (page 104059) 32 41 (-2645) := join (a:=32) (n:=32) (m:=9) (z:=(-7116)) (w:=4471) p104059x1_2 p104059x2_3
private theorem p104059x0_3 : Sum (page 104059) 0 73 6217 := join (a:=0) (n:=32) (m:=41) (z:=8862) (w:=(-2645)) p104059x0_1 p104059x1_3
private theorem r104059 : Mixed 104059 104060 := rect_one (certify (K:=128) (blocks:=73) (s:=(-456)) (t:=6217) (by decide +kernel) s104059x0_1 p104059x0_3 (by decide +kernel))
private theorem g104059 : Mixed 104060 104087 := from_sparse (skip_interval (n:=27) (w:=0x8a204038083a10018098e040c8080608058080e04048080a80098080604) (by decide +kernel))
private theorem s104087x0_1 : Sum (candidate 104087) 1 128 (-470) := checked (by decide +kernel)
private theorem p104087x0_1 : Sum (page 104087) 0 32 8841 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104087x1_2 : Sum (page 104087) 32 32 (-7084) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104087x2_3 : Sum (page 104087) 64 9 4474 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104087x1_3 : Sum (page 104087) 32 41 (-2610) := join (a:=32) (n:=32) (m:=9) (z:=(-7084)) (w:=4474) p104087x1_2 p104087x2_3
private theorem p104087x0_3 : Sum (page 104087) 0 73 6231 := join (a:=0) (n:=32) (m:=41) (z:=8841) (w:=(-2610)) p104087x0_1 p104087x1_3
private theorem r104087 : Mixed 104087 104088 := rect_one (certify (K:=128) (blocks:=73) (s:=(-470)) (t:=6231) (by decide +kernel) s104087x0_1 p104087x0_3 (by decide +kernel))
private theorem g104087 : Mixed 104088 104089 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s104089x0_1 : Sum (candidate 104089) 1 128 (-473) := checked (by decide +kernel)
private theorem p104089x0_1 : Sum (page 104089) 0 32 8836 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104089x1_2 : Sum (page 104089) 32 32 (-7069) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104089x2_3 : Sum (page 104089) 64 9 4467 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104089x1_3 : Sum (page 104089) 32 41 (-2602) := join (a:=32) (n:=32) (m:=9) (z:=(-7069)) (w:=4467) p104089x1_2 p104089x2_3
private theorem p104089x0_3 : Sum (page 104089) 0 73 6234 := join (a:=0) (n:=32) (m:=41) (z:=8836) (w:=(-2602)) p104089x0_1 p104089x1_3
private theorem r104089 : Mixed 104089 104090 := rect_one (certify (K:=128) (blocks:=73) (s:=(-473)) (t:=6234) (by decide +kernel) s104089x0_1 p104089x0_3 (by decide +kernel))
private theorem g104089 : Mixed 104090 104107 := from_sparse (skip_interval (n:=17) (w:=0x2028201202098105202018800a02058100602) (by decide +kernel))
private theorem s104107x0_1 : Sum (candidate 104107) 1 128 (-483) := checked (by decide +kernel)
private theorem p104107x0_1 : Sum (page 104107) 0 32 8835 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104107x1_2 : Sum (page 104107) 32 32 (-7056) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104107x2_3 : Sum (page 104107) 64 9 4465 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104107x1_3 : Sum (page 104107) 32 41 (-2591) := join (a:=32) (n:=32) (m:=9) (z:=(-7056)) (w:=4465) p104107x1_2 p104107x2_3
private theorem p104107x0_3 : Sum (page 104107) 0 73 6244 := join (a:=0) (n:=32) (m:=41) (z:=8835) (w:=(-2591)) p104107x0_1 p104107x1_3
private theorem r104107 : Mixed 104107 104108 := rect_one (certify (K:=128) (blocks:=73) (s:=(-483)) (t:=6244) (by decide +kernel) s104107x0_1 p104107x0_3 (by decide +kernel))
private theorem g104107 : Mixed 104108 104113 := from_sparse (skip_interval (n:=5) (w:=0x10038080604) (by decide +kernel))
private theorem s104113x0_1 : Sum (candidate 104113) 1 128 (-467) := checked (by decide +kernel)
private theorem p104113x0_1 : Sum (page 104113) 0 32 8831 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104113x1_2 : Sum (page 104113) 32 32 (-7071) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104113x2_3 : Sum (page 104113) 64 9 4468 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104113x1_3 : Sum (page 104113) 32 41 (-2603) := join (a:=32) (n:=32) (m:=9) (z:=(-7071)) (w:=4468) p104113x1_2 p104113x2_3
private theorem p104113x0_3 : Sum (page 104113) 0 73 6228 := join (a:=0) (n:=32) (m:=41) (z:=8831) (w:=(-2603)) p104113x0_1 p104113x1_3
private theorem r104113 : Mixed 104113 104114 := rect_one (certify (K:=128) (blocks:=73) (s:=(-467)) (t:=6228) (by decide +kernel) s104113x0_1 p104113x0_3 (by decide +kernel))
private theorem g104113 : Mixed 104114 104119 := from_sparse (skip_interval (n:=5) (w:=0x2068100602) (by decide +kernel))
private theorem s104119x0_1 : Sum (candidate 104119) 1 128 (-456) := checked (by decide +kernel)
private theorem p104119x0_1 : Sum (page 104119) 0 32 8831 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104119x1_2 : Sum (page 104119) 32 32 (-7067) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104119x2_3 : Sum (page 104119) 64 9 4453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104119x1_3 : Sum (page 104119) 32 41 (-2614) := join (a:=32) (n:=32) (m:=9) (z:=(-7067)) (w:=4453) p104119x1_2 p104119x2_3
private theorem p104119x0_3 : Sum (page 104119) 0 73 6217 := join (a:=0) (n:=32) (m:=41) (z:=8831) (w:=(-2614)) p104119x0_1 p104119x1_3
private theorem r104119 : Mixed 104119 104120 := rect_one (certify (K:=128) (blocks:=73) (s:=(-456)) (t:=6217) (by decide +kernel) s104119x0_1 p104119x0_3 (by decide +kernel))
private theorem g104119 : Mixed 104120 104123 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s104123x0_1 : Sum (candidate 104123) 1 128 (-444) := checked (by decide +kernel)
private theorem p104123x0_1 : Sum (page 104123) 0 32 8823 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104123x1_2 : Sum (page 104123) 32 32 (-7068) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104123x2_3 : Sum (page 104123) 64 9 4450 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104123x1_3 : Sum (page 104123) 32 41 (-2618) := join (a:=32) (n:=32) (m:=9) (z:=(-7068)) (w:=4450) p104123x1_2 p104123x2_3
private theorem p104123x0_3 : Sum (page 104123) 0 73 6205 := join (a:=0) (n:=32) (m:=41) (z:=8823) (w:=(-2618)) p104123x0_1 p104123x1_3
private theorem r104123 : Mixed 104123 104124 := rect_one (certify (K:=128) (blocks:=73) (s:=(-444)) (t:=6205) (by decide +kernel) s104123x0_1 p104123x0_3 (by decide +kernel))
private theorem g104123 : Mixed 104124 104147 := from_sparse (skip_interval (n:=23) (w:=0x8061006809be040d8081608028080604328083e4001808fa04) (by decide +kernel))
private theorem s104147x0_1 : Sum (candidate 104147) 1 128 (-436) := checked (by decide +kernel)
private theorem p104147x0_1 : Sum (page 104147) 0 32 8835 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104147x1_2 : Sum (page 104147) 32 32 (-7078) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104147x2_3 : Sum (page 104147) 64 9 4440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104147x1_3 : Sum (page 104147) 32 41 (-2638) := join (a:=32) (n:=32) (m:=9) (z:=(-7078)) (w:=4440) p104147x1_2 p104147x2_3
private theorem p104147x0_3 : Sum (page 104147) 0 73 6197 := join (a:=0) (n:=32) (m:=41) (z:=8835) (w:=(-2638)) p104147x0_1 p104147x1_3
private theorem r104147 : Mixed 104147 104148 := rect_one (certify (K:=128) (blocks:=73) (s:=(-436)) (t:=6197) (by decide +kernel) s104147x0_1 p104147x0_3 (by decide +kernel))
private theorem g104147 : Mixed 104148 104149 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s104149x0_1 : Sum (candidate 104149) 1 128 (-443) := checked (by decide +kernel)
private theorem p104149x0_1 : Sum (page 104149) 0 32 8838 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104149x1_2 : Sum (page 104149) 32 32 (-7073) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104149x2_3 : Sum (page 104149) 64 9 4439 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104149x1_3 : Sum (page 104149) 32 41 (-2634) := join (a:=32) (n:=32) (m:=9) (z:=(-7073)) (w:=4439) p104149x1_2 p104149x2_3
private theorem p104149x0_3 : Sum (page 104149) 0 73 6204 := join (a:=0) (n:=32) (m:=41) (z:=8838) (w:=(-2634)) p104149x0_1 p104149x1_3
private theorem r104149 : Mixed 104149 104150 := rect_one (certify (K:=128) (blocks:=73) (s:=(-443)) (t:=6204) (by decide +kernel) s104149x0_1 p104149x0_3 (by decide +kernel))
private theorem g104149 : Mixed 104150 104161 := from_sparse (skip_interval (n:=11) (w:=0x801602048100a02038200602) (by decide +kernel))
private theorem s104161x0_1 : Sum (candidate 104161) 1 128 (-435) := checked (by decide +kernel)
private theorem p104161x0_1 : Sum (page 104161) 0 32 8821 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104161x1_2 : Sum (page 104161) 32 32 (-7066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104161x2_3 : Sum (page 104161) 64 9 4441 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104161x1_3 : Sum (page 104161) 32 41 (-2625) := join (a:=32) (n:=32) (m:=9) (z:=(-7066)) (w:=4441) p104161x1_2 p104161x2_3
private theorem p104161x0_3 : Sum (page 104161) 0 73 6196 := join (a:=0) (n:=32) (m:=41) (z:=8821) (w:=(-2625)) p104161x0_1 p104161x1_3
private theorem r104161 : Mixed 104161 104162 := rect_one (certify (K:=128) (blocks:=73) (s:=(-435)) (t:=6196) (by decide +kernel) s104161x0_1 p104161x0_3 (by decide +kernel))
private theorem g104161 : Mixed 104162 104173 := from_sparse (skip_interval (n:=11) (w:=0x109202018200e02028100602) (by decide +kernel))
private theorem s104173x0_1 : Sum (candidate 104173) 1 128 (-450) := checked (by decide +kernel)
private theorem p104173x0_1 : Sum (page 104173) 0 32 8798 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104173x1_2 : Sum (page 104173) 32 32 (-7017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104173x2_3 : Sum (page 104173) 64 9 4430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104173x1_3 : Sum (page 104173) 32 41 (-2587) := join (a:=32) (n:=32) (m:=9) (z:=(-7017)) (w:=4430) p104173x1_2 p104173x2_3
private theorem p104173x0_3 : Sum (page 104173) 0 73 6211 := join (a:=0) (n:=32) (m:=41) (z:=8798) (w:=(-2587)) p104173x0_1 p104173x1_3
private theorem r104173 : Mixed 104173 104174 := rect_one (certify (K:=128) (blocks:=73) (s:=(-450)) (t:=6211) (by decide +kernel) s104173x0_1 p104173x0_3 (by decide +kernel))
private theorem g104173 : Mixed 104174 104179 := from_sparse (skip_interval (n:=5) (w:=0x2098401202) (by decide +kernel))
private theorem s104179x0_1 : Sum (candidate 104179) 1 128 (-464) := checked (by decide +kernel)
private theorem p104179x0_1 : Sum (page 104179) 0 32 8813 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104179x1_2 : Sum (page 104179) 32 32 (-7022) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104179x2_3 : Sum (page 104179) 64 9 4434 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104179x1_3 : Sum (page 104179) 32 41 (-2588) := join (a:=32) (n:=32) (m:=9) (z:=(-7022)) (w:=4434) p104179x1_2 p104179x2_3
private theorem p104179x0_3 : Sum (page 104179) 0 73 6225 := join (a:=0) (n:=32) (m:=41) (z:=8813) (w:=(-2588)) p104179x0_1 p104179x1_3
private theorem r104179 : Mixed 104179 104180 := rect_one (certify (K:=128) (blocks:=73) (s:=(-464)) (t:=6225) (by decide +kernel) s104179x0_1 p104179x0_3 (by decide +kernel))
private theorem g104179 : Mixed 104180 104183 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s104183x0_1 : Sum (candidate 104183) 1 128 (-454) := checked (by decide +kernel)
private theorem p104183x0_1 : Sum (page 104183) 0 32 8815 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104183x1_2 : Sum (page 104183) 32 32 (-7030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104183x2_3 : Sum (page 104183) 64 9 4430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104183x1_3 : Sum (page 104183) 32 41 (-2600) := join (a:=32) (n:=32) (m:=9) (z:=(-7030)) (w:=4430) p104183x1_2 p104183x2_3
private theorem p104183x0_3 : Sum (page 104183) 0 73 6215 := join (a:=0) (n:=32) (m:=41) (z:=8815) (w:=(-2600)) p104183x0_1 p104183x1_3
private theorem r104183 : Mixed 104183 104184 := rect_one (certify (K:=128) (blocks:=73) (s:=(-454)) (t:=6215) (by decide +kernel) s104183x0_1 p104183x0_3 (by decide +kernel))
private theorem g104183 : Mixed 104184 104207 := from_sparse (skip_interval (n:=23) (w:=0x80604058089e08018083a040280837000f8085604018080a08) (by decide +kernel))
private theorem s104207x0_1 : Sum (candidate 104207) 1 128 (-439) := checked (by decide +kernel)
private theorem p104207x0_1 : Sum (page 104207) 0 32 8819 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104207x1_2 : Sum (page 104207) 32 32 (-7042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104207x2_3 : Sum (page 104207) 64 9 4423 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104207x1_3 : Sum (page 104207) 32 41 (-2619) := join (a:=32) (n:=32) (m:=9) (z:=(-7042)) (w:=4423) p104207x1_2 p104207x2_3
private theorem p104207x0_3 : Sum (page 104207) 0 73 6200 := join (a:=0) (n:=32) (m:=41) (z:=8819) (w:=(-2619)) p104207x0_1 p104207x1_3
private theorem r104207 : Mixed 104207 104208 := rect_one (certify (K:=128) (blocks:=73) (s:=(-439)) (t:=6200) (by decide +kernel) s104207x0_1 p104207x0_3 (by decide +kernel))
private theorem g104207 : Mixed 104208 104231 := from_sparse (skip_interval (n:=23) (w:=0x81204088083220018081a042c8080608028098a04048080e10) (by decide +kernel))
private theorem s104231x0_1 : Sum (candidate 104231) 1 128 (-403) := checked (by decide +kernel)
private theorem p104231x0_1 : Sum (page 104231) 0 32 8825 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104231x1_2 : Sum (page 104231) 32 32 (-7068) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104231x2_3 : Sum (page 104231) 64 9 4407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104231x1_3 : Sum (page 104231) 32 41 (-2661) := join (a:=32) (n:=32) (m:=9) (z:=(-7068)) (w:=4407) p104231x1_2 p104231x2_3
private theorem p104231x0_3 : Sum (page 104231) 0 73 6164 := join (a:=0) (n:=32) (m:=41) (z:=8825) (w:=(-2661)) p104231x0_1 p104231x1_3
private theorem r104231 : Mixed 104231 104232 := rect_one (certify (K:=128) (blocks:=73) (s:=(-403)) (t:=6164) (by decide +kernel) s104231x0_1 p104231x0_3 (by decide +kernel))
private theorem g104231 : Mixed 104232 104233 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s104233x0_1 : Sum (candidate 104233) 1 128 (-397) := checked (by decide +kernel)
private theorem p104233x0_1 : Sum (page 104233) 0 32 8822 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104233x1_2 : Sum (page 104233) 32 32 (-7070) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104233x2_3 : Sum (page 104233) 64 9 4406 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104233x1_3 : Sum (page 104233) 32 41 (-2664) := join (a:=32) (n:=32) (m:=9) (z:=(-7070)) (w:=4406) p104233x1_2 p104233x2_3
private theorem p104233x0_3 : Sum (page 104233) 0 73 6158 := join (a:=0) (n:=32) (m:=41) (z:=8822) (w:=(-2664)) p104233x0_1 p104233x1_3
private theorem r104233 : Mixed 104233 104234 := rect_one (certify (K:=128) (blocks:=73) (s:=(-397)) (t:=6158) (by decide +kernel) s104233x0_1 p104233x0_3 (by decide +kernel))
private theorem g104233 : Mixed 104234 104239 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s104239x0_1 : Sum (candidate 104239) 1 128 (-391) := checked (by decide +kernel)
private theorem p104239x0_1 : Sum (page 104239) 0 32 8829 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104239x1_2 : Sum (page 104239) 32 32 (-7072) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104239x2_3 : Sum (page 104239) 64 9 4395 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104239x1_3 : Sum (page 104239) 32 41 (-2677) := join (a:=32) (n:=32) (m:=9) (z:=(-7072)) (w:=4395) p104239x1_2 p104239x2_3
private theorem p104239x0_3 : Sum (page 104239) 0 73 6152 := join (a:=0) (n:=32) (m:=41) (z:=8829) (w:=(-2677)) p104239x0_1 p104239x1_3
private theorem r104239 : Mixed 104239 104240 := rect_one (certify (K:=128) (blocks:=73) (s:=(-391)) (t:=6152) (by decide +kernel) s104239x0_1 p104239x0_3 (by decide +kernel))
private theorem g104239 : Mixed 104240 104243 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s104243x0_1 : Sum (candidate 104243) 1 128 (-379) := checked (by decide +kernel)
private theorem p104243x0_1 : Sum (page 104243) 0 32 8812 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104243x1_2 : Sum (page 104243) 32 32 (-7067) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104243x2_3 : Sum (page 104243) 64 9 4395 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104243x1_3 : Sum (page 104243) 32 41 (-2672) := join (a:=32) (n:=32) (m:=9) (z:=(-7067)) (w:=4395) p104243x1_2 p104243x2_3
private theorem p104243x0_3 : Sum (page 104243) 0 73 6140 := join (a:=0) (n:=32) (m:=41) (z:=8812) (w:=(-2672)) p104243x0_1 p104243x1_3
private theorem r104243 : Mixed 104243 104244 := rect_one (certify (K:=128) (blocks:=73) (s:=(-379)) (t:=6140) (by decide +kernel) s104243x0_1 p104243x0_3 (by decide +kernel))
private theorem g104243 : Mixed 104244 104281 := from_sparse (skip_interval (n:=37) (w:=0x80380806040c80952100180816043f8081208148082204018091240028080604038087a08478080a04) (by decide +kernel))
private theorem s104281x0_1 : Sum (candidate 104281) 1 128 (-291) := checked (by decide +kernel)
private theorem p104281x0_1 : Sum (page 104281) 0 32 8825 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104281x1_2 : Sum (page 104281) 32 32 (-7165) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104281x2_3 : Sum (page 104281) 64 9 4392 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104281x1_3 : Sum (page 104281) 32 41 (-2773) := join (a:=32) (n:=32) (m:=9) (z:=(-7165)) (w:=4392) p104281x1_2 p104281x2_3
private theorem p104281x0_3 : Sum (page 104281) 0 73 6052 := join (a:=0) (n:=32) (m:=41) (z:=8825) (w:=(-2773)) p104281x0_1 p104281x1_3
private theorem r104281 : Mixed 104281 104282 := rect_one (certify (K:=128) (blocks:=73) (s:=(-291)) (t:=6052) (by decide +kernel) s104281x0_1 p104281x0_3 (by decide +kernel))
private theorem g104281 : Mixed 104282 104287 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s104287x0_1 : Sum (candidate 104287) 1 128 (-287) := checked (by decide +kernel)
private theorem p104287x0_1 : Sum (page 104287) 0 32 8845 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104287x1_2 : Sum (page 104287) 32 32 (-7184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104287x2_3 : Sum (page 104287) 64 9 4387 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104287x1_3 : Sum (page 104287) 32 41 (-2797) := join (a:=32) (n:=32) (m:=9) (z:=(-7184)) (w:=4387) p104287x1_2 p104287x2_3
private theorem p104287x0_3 : Sum (page 104287) 0 73 6048 := join (a:=0) (n:=32) (m:=41) (z:=8845) (w:=(-2797)) p104287x0_1 p104287x1_3
private theorem r104287 : Mixed 104287 104288 := rect_one (certify (K:=128) (blocks:=73) (s:=(-287)) (t:=6048) (by decide +kernel) s104287x0_1 p104287x0_3 (by decide +kernel))
private theorem g104287 : Mixed 104288 104297 := from_sparse (skip_interval (n:=9) (w:=0x8018080e04058080620) (by decide +kernel))
private theorem s104297x0_1 : Sum (candidate 104297) 1 128 (-295) := checked (by decide +kernel)
private theorem p104297x0_1 : Sum (page 104297) 0 32 8847 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104297x1_2 : Sum (page 104297) 32 32 (-7183) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104297x2_3 : Sum (page 104297) 64 9 4392 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104297x1_3 : Sum (page 104297) 32 41 (-2791) := join (a:=32) (n:=32) (m:=9) (z:=(-7183)) (w:=4392) p104297x1_2 p104297x2_3
private theorem p104297x0_3 : Sum (page 104297) 0 73 6056 := join (a:=0) (n:=32) (m:=41) (z:=8847) (w:=(-2791)) p104297x0_1 p104297x1_3
private theorem r104297 : Mixed 104297 104298 := rect_one (certify (K:=128) (blocks:=73) (s:=(-295)) (t:=6056) (by decide +kernel) s104297x0_1 p104297x0_3 (by decide +kernel))
private theorem g104297 : Mixed 104298 104309 := from_sparse (skip_interval (n:=11) (w:=0x100602028404a020d8101a02) (by decide +kernel))
private theorem s104309x0_1 : Sum (candidate 104309) 1 128 (-303) := checked (by decide +kernel)
private theorem p104309x0_1 : Sum (page 104309) 0 32 8844 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104309x1_2 : Sum (page 104309) 32 32 (-7156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104309x2_3 : Sum (page 104309) 64 9 4376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104309x1_3 : Sum (page 104309) 32 41 (-2780) := join (a:=32) (n:=32) (m:=9) (z:=(-7156)) (w:=4376) p104309x1_2 p104309x2_3
private theorem p104309x0_3 : Sum (page 104309) 0 73 6064 := join (a:=0) (n:=32) (m:=41) (z:=8844) (w:=(-2780)) p104309x0_1 p104309x1_3
private theorem r104309 : Mixed 104309 104310 := rect_one (certify (K:=128) (blocks:=73) (s:=(-303)) (t:=6064) (by decide +kernel) s104309x0_1 p104309x0_3 (by decide +kernel))
private theorem g104309 : Mixed 104310 104311 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s104311x0_1 : Sum (candidate 104311) 1 128 (-307) := checked (by decide +kernel)
private theorem p104311x0_1 : Sum (page 104311) 0 32 8855 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104311x1_2 : Sum (page 104311) 32 32 (-7163) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104311x2_3 : Sum (page 104311) 64 9 4376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104311x1_3 : Sum (page 104311) 32 41 (-2787) := join (a:=32) (n:=32) (m:=9) (z:=(-7163)) (w:=4376) p104311x1_2 p104311x2_3
private theorem p104311x0_3 : Sum (page 104311) 0 73 6068 := join (a:=0) (n:=32) (m:=41) (z:=8855) (w:=(-2787)) p104311x0_1 p104311x1_3
private theorem r104311 : Mixed 104311 104312 := rect_one (certify (K:=128) (blocks:=73) (s:=(-307)) (t:=6068) (by decide +kernel) s104311x0_1 p104311x0_3 (by decide +kernel))
private theorem g104311 : Mixed 104312 104323 := from_sparse (skip_interval (n:=11) (w:=0x86280048089204028080608) (by decide +kernel))
private theorem s104323x0_1 : Sum (candidate 104323) 1 128 (-315) := checked (by decide +kernel)
private theorem p104323x0_1 : Sum (page 104323) 0 32 8809 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104323x1_2 : Sum (page 104323) 32 32 (-7116) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104323x2_3 : Sum (page 104323) 64 9 4383 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104323x1_3 : Sum (page 104323) 32 41 (-2733) := join (a:=32) (n:=32) (m:=9) (z:=(-7116)) (w:=4383) p104323x1_2 p104323x2_3
private theorem p104323x0_3 : Sum (page 104323) 0 73 6076 := join (a:=0) (n:=32) (m:=41) (z:=8809) (w:=(-2733)) p104323x0_1 p104323x1_3
private theorem r104323 : Mixed 104323 104324 := rect_one (certify (K:=128) (blocks:=73) (s:=(-315)) (t:=6076) (by decide +kernel) s104323x0_1 p104323x0_3 (by decide +kernel))
private theorem g104323 : Mixed 104324 104327 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s104327x0_1 : Sum (candidate 104327) 1 128 (-295) := checked (by decide +kernel)
private theorem p104327x0_1 : Sum (page 104327) 0 32 8802 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104327x1_2 : Sum (page 104327) 32 32 (-7130) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104327x2_3 : Sum (page 104327) 64 9 4384 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104327x1_3 : Sum (page 104327) 32 41 (-2746) := join (a:=32) (n:=32) (m:=9) (z:=(-7130)) (w:=4384) p104327x1_2 p104327x2_3
private theorem p104327x0_3 : Sum (page 104327) 0 73 6056 := join (a:=0) (n:=32) (m:=41) (z:=8802) (w:=(-2746)) p104327x0_1 p104327x1_3
private theorem r104327 : Mixed 104327 104328 := rect_one (certify (K:=128) (blocks:=73) (s:=(-295)) (t:=6056) (by decide +kernel) s104327x0_1 p104327x0_3 (by decide +kernel))
private theorem g104327 : Mixed 104328 104347 := from_sparse (skip_interval (n:=19) (w:=0x80a08018092e0433808121002808ca040180a4208) (by decide +kernel))
private theorem s104347x0_1 : Sum (candidate 104347) 1 128 (-293) := checked (by decide +kernel)
private theorem p104347x0_1 : Sum (page 104347) 0 32 8820 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104347x1_2 : Sum (page 104347) 32 32 (-7157) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104347x2_3 : Sum (page 104347) 64 9 4391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104347x1_3 : Sum (page 104347) 32 41 (-2766) := join (a:=32) (n:=32) (m:=9) (z:=(-7157)) (w:=4391) p104347x1_2 p104347x2_3
private theorem p104347x0_3 : Sum (page 104347) 0 73 6054 := join (a:=0) (n:=32) (m:=41) (z:=8820) (w:=(-2766)) p104347x0_1 p104347x1_3
private theorem r104347 : Mixed 104347 104348 := rect_one (certify (K:=128) (blocks:=73) (s:=(-293)) (t:=6054) (by decide +kernel) s104347x0_1 p104347x0_3 (by decide +kernel))
private theorem g104347 : Mixed 104348 104369 := from_sparse (skip_interval (n:=21) (w:=0x10018080a040380806082780816040d809e220068080604) (by decide +kernel))
private theorem s104369x0_1 : Sum (candidate 104369) 1 128 (-250) := checked (by decide +kernel)
private theorem p104369x0_1 : Sum (page 104369) 0 32 8806 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104369x1_2 : Sum (page 104369) 32 32 (-7197) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104369x2_3 : Sum (page 104369) 64 9 4402 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104369x1_3 : Sum (page 104369) 32 41 (-2795) := join (a:=32) (n:=32) (m:=9) (z:=(-7197)) (w:=4402) p104369x1_2 p104369x2_3
private theorem p104369x0_3 : Sum (page 104369) 0 73 6011 := join (a:=0) (n:=32) (m:=41) (z:=8806) (w:=(-2795)) p104369x0_1 p104369x1_3
private theorem r104369 : Mixed 104369 104370 := rect_one (certify (K:=128) (blocks:=73) (s:=(-250)) (t:=6011) (by decide +kernel) s104369x0_1 p104369x0_3 (by decide +kernel))
private theorem g104369 : Mixed 104370 104381 := from_sparse (skip_interval (n:=11) (w:=0x100602038214e02048103a02) (by decide +kernel))
private theorem s104381x0_1 : Sum (candidate 104381) 1 128 (-271) := checked (by decide +kernel)
private theorem p104381x0_1 : Sum (page 104381) 0 32 8812 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104381x1_2 : Sum (page 104381) 32 32 (-7187) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104381x2_3 : Sum (page 104381) 64 9 4407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104381x1_3 : Sum (page 104381) 32 41 (-2780) := join (a:=32) (n:=32) (m:=9) (z:=(-7187)) (w:=4407) p104381x1_2 p104381x2_3
private theorem p104381x0_3 : Sum (page 104381) 0 73 6032 := join (a:=0) (n:=32) (m:=41) (z:=8812) (w:=(-2780)) p104381x0_1 p104381x1_3
private theorem r104381 : Mixed 104381 104382 := rect_one (certify (K:=128) (blocks:=73) (s:=(-271)) (t:=6032) (by decide +kernel) s104381x0_1 p104381x0_3 (by decide +kernel))
private theorem g104381 : Mixed 104382 104383 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s104383x0_1 : Sum (candidate 104383) 1 128 (-257) := checked (by decide +kernel)
private theorem p104383x0_1 : Sum (page 104383) 0 32 8809 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104383x1_2 : Sum (page 104383) 32 32 (-7199) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104383x2_3 : Sum (page 104383) 64 9 4408 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104383x1_3 : Sum (page 104383) 32 41 (-2791) := join (a:=32) (n:=32) (m:=9) (z:=(-7199)) (w:=4408) p104383x1_2 p104383x2_3
private theorem p104383x0_3 : Sum (page 104383) 0 73 6018 := join (a:=0) (n:=32) (m:=41) (z:=8809) (w:=(-2791)) p104383x0_1 p104383x1_3
private theorem r104383 : Mixed 104383 104384 := rect_one (certify (K:=128) (blocks:=73) (s:=(-257)) (t:=6018) (by decide +kernel) s104383x0_1 p104383x0_3 (by decide +kernel))
private theorem g104383 : Mixed 104384 104393 := from_sparse (skip_interval (n:=9) (w:=0x8048091604178080640) (by decide +kernel))
private theorem s104393x0_1 : Sum (candidate 104393) 1 128 (-279) := checked (by decide +kernel)
private theorem p104393x0_1 : Sum (page 104393) 0 32 8808 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104393x1_2 : Sum (page 104393) 32 32 (-7183) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104393x2_3 : Sum (page 104393) 64 9 4415 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104393x1_3 : Sum (page 104393) 32 41 (-2768) := join (a:=32) (n:=32) (m:=9) (z:=(-7183)) (w:=4415) p104393x1_2 p104393x2_3
private theorem p104393x0_3 : Sum (page 104393) 0 73 6040 := join (a:=0) (n:=32) (m:=41) (z:=8808) (w:=(-2768)) p104393x0_1 p104393x1_3
private theorem r104393 : Mixed 104393 104394 := rect_one (certify (K:=128) (blocks:=73) (s:=(-279)) (t:=6040) (by decide +kernel) s104393x0_1 p104393x0_3 (by decide +kernel))
private theorem g104393 : Mixed 104394 104399 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s104399x0_1 : Sum (candidate 104399) 1 128 (-275) := checked (by decide +kernel)
private theorem p104399x0_1 : Sum (page 104399) 0 32 8802 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104399x1_2 : Sum (page 104399) 32 32 (-7173) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104399x2_3 : Sum (page 104399) 64 9 4407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104399x1_3 : Sum (page 104399) 32 41 (-2766) := join (a:=32) (n:=32) (m:=9) (z:=(-7173)) (w:=4407) p104399x1_2 p104399x2_3
private theorem p104399x0_3 : Sum (page 104399) 0 73 6036 := join (a:=0) (n:=32) (m:=41) (z:=8802) (w:=(-2766)) p104399x0_1 p104399x1_3
private theorem r104399 : Mixed 104399 104400 := rect_one (certify (K:=128) (blocks:=73) (s:=(-275)) (t:=6036) (by decide +kernel) s104399x0_1 p104399x0_3 (by decide +kernel))
private theorem g104399 : Mixed 104400 104417 := from_sparse (skip_interval (n:=17) (w:=0x2001809820483808a208418080a04018081610) (by decide +kernel))
private theorem h0_1 : Mixed 103913 103914 := r103913
private theorem h1_2 : Mixed 103914 103919 := g103913
private theorem h2_3 : Mixed 103919 103920 := r103919
private theorem h1_3 : Mixed 103914 103920 := mixed_join (b:=103919) h1_2 h2_3
private theorem h0_3 : Mixed 103913 103920 := mixed_join (b:=103914) h0_1 h1_3
private theorem h3_4 : Mixed 103920 103951 := g103919
private theorem h4_5 : Mixed 103951 103952 := r103951
private theorem h5_6 : Mixed 103952 103963 := g103951
private theorem h4_6 : Mixed 103951 103963 := mixed_join (b:=103952) h4_5 h5_6
private theorem h3_6 : Mixed 103920 103963 := mixed_join (b:=103951) h3_4 h4_6
private theorem h0_6 : Mixed 103913 103963 := mixed_join (b:=103920) h0_3 h3_6
private theorem h6_7 : Mixed 103963 103964 := r103963
private theorem h7_8 : Mixed 103964 103967 := g103963
private theorem h8_9 : Mixed 103967 103968 := r103967
private theorem h7_9 : Mixed 103964 103968 := mixed_join (b:=103967) h7_8 h8_9
private theorem h6_9 : Mixed 103963 103968 := mixed_join (b:=103964) h6_7 h7_9
private theorem h9_10 : Mixed 103968 103969 := g103967
private theorem h10_11 : Mixed 103969 103970 := r103969
private theorem h11_12 : Mixed 103970 103979 := g103969
private theorem h10_12 : Mixed 103969 103979 := mixed_join (b:=103970) h10_11 h11_12
private theorem h9_12 : Mixed 103968 103979 := mixed_join (b:=103969) h9_10 h10_12
private theorem h6_12 : Mixed 103963 103979 := mixed_join (b:=103968) h6_9 h9_12
private theorem h0_12 : Mixed 103913 103979 := mixed_join (b:=103963) h0_6 h6_12
private theorem h12_13 : Mixed 103979 103980 := r103979
private theorem h13_14 : Mixed 103980 103981 := g103979
private theorem h14_15 : Mixed 103981 103982 := r103981
private theorem h13_15 : Mixed 103980 103982 := mixed_join (b:=103981) h13_14 h14_15
private theorem h12_15 : Mixed 103979 103982 := mixed_join (b:=103980) h12_13 h13_15
private theorem h15_16 : Mixed 103982 103991 := g103981
private theorem h16_17 : Mixed 103991 103992 := r103991
private theorem h17_18 : Mixed 103992 103993 := g103991
private theorem h16_18 : Mixed 103991 103993 := mixed_join (b:=103992) h16_17 h17_18
private theorem h15_18 : Mixed 103982 103993 := mixed_join (b:=103991) h15_16 h16_18
private theorem h12_18 : Mixed 103979 103993 := mixed_join (b:=103982) h12_15 h15_18
private theorem h18_19 : Mixed 103993 103994 := r103993
private theorem h19_20 : Mixed 103994 103997 := g103993
private theorem h20_21 : Mixed 103997 103998 := r103997
private theorem h19_21 : Mixed 103994 103998 := mixed_join (b:=103997) h19_20 h20_21
private theorem h18_21 : Mixed 103993 103998 := mixed_join (b:=103994) h18_19 h19_21
private theorem h21_22 : Mixed 103998 104003 := g103997
private theorem h22_23 : Mixed 104003 104004 := r104003
private theorem h23_24 : Mixed 104004 104009 := g104003
private theorem h22_24 : Mixed 104003 104009 := mixed_join (b:=104004) h22_23 h23_24
private theorem h21_24 : Mixed 103998 104009 := mixed_join (b:=104003) h21_22 h22_24
private theorem h18_24 : Mixed 103993 104009 := mixed_join (b:=103998) h18_21 h21_24
private theorem h12_24 : Mixed 103979 104009 := mixed_join (b:=103993) h12_18 h18_24
private theorem h0_24 : Mixed 103913 104009 := mixed_join (b:=103979) h0_12 h12_24
private theorem h24_25 : Mixed 104009 104010 := r104009
private theorem h25_26 : Mixed 104010 104021 := g104009
private theorem h26_27 : Mixed 104021 104022 := r104021
private theorem h25_27 : Mixed 104010 104022 := mixed_join (b:=104021) h25_26 h26_27
private theorem h24_27 : Mixed 104009 104022 := mixed_join (b:=104010) h24_25 h25_27
private theorem h27_28 : Mixed 104022 104033 := g104021
private theorem h28_29 : Mixed 104033 104034 := r104033
private theorem h29_30 : Mixed 104034 104047 := g104033
private theorem h28_30 : Mixed 104033 104047 := mixed_join (b:=104034) h28_29 h29_30
private theorem h27_30 : Mixed 104022 104047 := mixed_join (b:=104033) h27_28 h28_30
private theorem h24_30 : Mixed 104009 104047 := mixed_join (b:=104022) h24_27 h27_30
private theorem h30_31 : Mixed 104047 104048 := r104047
private theorem h31_32 : Mixed 104048 104053 := g104047
private theorem h32_33 : Mixed 104053 104054 := r104053
private theorem h31_33 : Mixed 104048 104054 := mixed_join (b:=104053) h31_32 h32_33
private theorem h30_33 : Mixed 104047 104054 := mixed_join (b:=104048) h30_31 h31_33
private theorem h33_34 : Mixed 104054 104059 := g104053
private theorem h34_35 : Mixed 104059 104060 := r104059
private theorem h35_36 : Mixed 104060 104087 := g104059
private theorem h34_36 : Mixed 104059 104087 := mixed_join (b:=104060) h34_35 h35_36
private theorem h33_36 : Mixed 104054 104087 := mixed_join (b:=104059) h33_34 h34_36
private theorem h30_36 : Mixed 104047 104087 := mixed_join (b:=104054) h30_33 h33_36
private theorem h24_36 : Mixed 104009 104087 := mixed_join (b:=104047) h24_30 h30_36
private theorem h36_37 : Mixed 104087 104088 := r104087
private theorem h37_38 : Mixed 104088 104089 := g104087
private theorem h38_39 : Mixed 104089 104090 := r104089
private theorem h37_39 : Mixed 104088 104090 := mixed_join (b:=104089) h37_38 h38_39
private theorem h36_39 : Mixed 104087 104090 := mixed_join (b:=104088) h36_37 h37_39
private theorem h39_40 : Mixed 104090 104107 := g104089
private theorem h40_41 : Mixed 104107 104108 := r104107
private theorem h41_42 : Mixed 104108 104113 := g104107
private theorem h40_42 : Mixed 104107 104113 := mixed_join (b:=104108) h40_41 h41_42
private theorem h39_42 : Mixed 104090 104113 := mixed_join (b:=104107) h39_40 h40_42
private theorem h36_42 : Mixed 104087 104113 := mixed_join (b:=104090) h36_39 h39_42
private theorem h42_43 : Mixed 104113 104114 := r104113
private theorem h43_44 : Mixed 104114 104119 := g104113
private theorem h44_45 : Mixed 104119 104120 := r104119
private theorem h43_45 : Mixed 104114 104120 := mixed_join (b:=104119) h43_44 h44_45
private theorem h42_45 : Mixed 104113 104120 := mixed_join (b:=104114) h42_43 h43_45
private theorem h45_46 : Mixed 104120 104123 := g104119
private theorem h46_47 : Mixed 104123 104124 := r104123
private theorem h47_48 : Mixed 104124 104147 := g104123
private theorem h46_48 : Mixed 104123 104147 := mixed_join (b:=104124) h46_47 h47_48
private theorem h45_48 : Mixed 104120 104147 := mixed_join (b:=104123) h45_46 h46_48
private theorem h42_48 : Mixed 104113 104147 := mixed_join (b:=104120) h42_45 h45_48
private theorem h36_48 : Mixed 104087 104147 := mixed_join (b:=104113) h36_42 h42_48
private theorem h24_48 : Mixed 104009 104147 := mixed_join (b:=104087) h24_36 h36_48
private theorem h0_48 : Mixed 103913 104147 := mixed_join (b:=104009) h0_24 h24_48
private theorem h48_49 : Mixed 104147 104148 := r104147
private theorem h49_50 : Mixed 104148 104149 := g104147
private theorem h50_51 : Mixed 104149 104150 := r104149
private theorem h49_51 : Mixed 104148 104150 := mixed_join (b:=104149) h49_50 h50_51
private theorem h48_51 : Mixed 104147 104150 := mixed_join (b:=104148) h48_49 h49_51
private theorem h51_52 : Mixed 104150 104161 := g104149
private theorem h52_53 : Mixed 104161 104162 := r104161
private theorem h53_54 : Mixed 104162 104173 := g104161
private theorem h52_54 : Mixed 104161 104173 := mixed_join (b:=104162) h52_53 h53_54
private theorem h51_54 : Mixed 104150 104173 := mixed_join (b:=104161) h51_52 h52_54
private theorem h48_54 : Mixed 104147 104173 := mixed_join (b:=104150) h48_51 h51_54
private theorem h54_55 : Mixed 104173 104174 := r104173
private theorem h55_56 : Mixed 104174 104179 := g104173
private theorem h56_57 : Mixed 104179 104180 := r104179
private theorem h55_57 : Mixed 104174 104180 := mixed_join (b:=104179) h55_56 h56_57
private theorem h54_57 : Mixed 104173 104180 := mixed_join (b:=104174) h54_55 h55_57
private theorem h57_58 : Mixed 104180 104183 := g104179
private theorem h58_59 : Mixed 104183 104184 := r104183
private theorem h59_60 : Mixed 104184 104207 := g104183
private theorem h58_60 : Mixed 104183 104207 := mixed_join (b:=104184) h58_59 h59_60
private theorem h57_60 : Mixed 104180 104207 := mixed_join (b:=104183) h57_58 h58_60
private theorem h54_60 : Mixed 104173 104207 := mixed_join (b:=104180) h54_57 h57_60
private theorem h48_60 : Mixed 104147 104207 := mixed_join (b:=104173) h48_54 h54_60
private theorem h60_61 : Mixed 104207 104208 := r104207
private theorem h61_62 : Mixed 104208 104231 := g104207
private theorem h62_63 : Mixed 104231 104232 := r104231
private theorem h61_63 : Mixed 104208 104232 := mixed_join (b:=104231) h61_62 h62_63
private theorem h60_63 : Mixed 104207 104232 := mixed_join (b:=104208) h60_61 h61_63
private theorem h63_64 : Mixed 104232 104233 := g104231
private theorem h64_65 : Mixed 104233 104234 := r104233
private theorem h65_66 : Mixed 104234 104239 := g104233
private theorem h64_66 : Mixed 104233 104239 := mixed_join (b:=104234) h64_65 h65_66
private theorem h63_66 : Mixed 104232 104239 := mixed_join (b:=104233) h63_64 h64_66
private theorem h60_66 : Mixed 104207 104239 := mixed_join (b:=104232) h60_63 h63_66
private theorem h66_67 : Mixed 104239 104240 := r104239
private theorem h67_68 : Mixed 104240 104243 := g104239
private theorem h68_69 : Mixed 104243 104244 := r104243
private theorem h67_69 : Mixed 104240 104244 := mixed_join (b:=104243) h67_68 h68_69
private theorem h66_69 : Mixed 104239 104244 := mixed_join (b:=104240) h66_67 h67_69
private theorem h69_70 : Mixed 104244 104281 := g104243
private theorem h70_71 : Mixed 104281 104282 := r104281
private theorem h71_72 : Mixed 104282 104287 := g104281
private theorem h70_72 : Mixed 104281 104287 := mixed_join (b:=104282) h70_71 h71_72
private theorem h69_72 : Mixed 104244 104287 := mixed_join (b:=104281) h69_70 h70_72
private theorem h66_72 : Mixed 104239 104287 := mixed_join (b:=104244) h66_69 h69_72
private theorem h60_72 : Mixed 104207 104287 := mixed_join (b:=104239) h60_66 h66_72
private theorem h48_72 : Mixed 104147 104287 := mixed_join (b:=104207) h48_60 h60_72
private theorem h72_73 : Mixed 104287 104288 := r104287
private theorem h73_74 : Mixed 104288 104297 := g104287
private theorem h74_75 : Mixed 104297 104298 := r104297
private theorem h73_75 : Mixed 104288 104298 := mixed_join (b:=104297) h73_74 h74_75
private theorem h72_75 : Mixed 104287 104298 := mixed_join (b:=104288) h72_73 h73_75
private theorem h75_76 : Mixed 104298 104309 := g104297
private theorem h76_77 : Mixed 104309 104310 := r104309
private theorem h77_78 : Mixed 104310 104311 := g104309
private theorem h76_78 : Mixed 104309 104311 := mixed_join (b:=104310) h76_77 h77_78
private theorem h75_78 : Mixed 104298 104311 := mixed_join (b:=104309) h75_76 h76_78
private theorem h72_78 : Mixed 104287 104311 := mixed_join (b:=104298) h72_75 h75_78
private theorem h78_79 : Mixed 104311 104312 := r104311
private theorem h79_80 : Mixed 104312 104323 := g104311
private theorem h80_81 : Mixed 104323 104324 := r104323
private theorem h79_81 : Mixed 104312 104324 := mixed_join (b:=104323) h79_80 h80_81
private theorem h78_81 : Mixed 104311 104324 := mixed_join (b:=104312) h78_79 h79_81
private theorem h81_82 : Mixed 104324 104327 := g104323
private theorem h82_83 : Mixed 104327 104328 := r104327
private theorem h83_84 : Mixed 104328 104347 := g104327
private theorem h82_84 : Mixed 104327 104347 := mixed_join (b:=104328) h82_83 h83_84
private theorem h81_84 : Mixed 104324 104347 := mixed_join (b:=104327) h81_82 h82_84
private theorem h78_84 : Mixed 104311 104347 := mixed_join (b:=104324) h78_81 h81_84
private theorem h72_84 : Mixed 104287 104347 := mixed_join (b:=104311) h72_78 h78_84
private theorem h84_85 : Mixed 104347 104348 := r104347
private theorem h85_86 : Mixed 104348 104369 := g104347
private theorem h86_87 : Mixed 104369 104370 := r104369
private theorem h85_87 : Mixed 104348 104370 := mixed_join (b:=104369) h85_86 h86_87
private theorem h84_87 : Mixed 104347 104370 := mixed_join (b:=104348) h84_85 h85_87
private theorem h87_88 : Mixed 104370 104381 := g104369
private theorem h88_89 : Mixed 104381 104382 := r104381
private theorem h89_90 : Mixed 104382 104383 := g104381
private theorem h88_90 : Mixed 104381 104383 := mixed_join (b:=104382) h88_89 h89_90
private theorem h87_90 : Mixed 104370 104383 := mixed_join (b:=104381) h87_88 h88_90
private theorem h84_90 : Mixed 104347 104383 := mixed_join (b:=104370) h84_87 h87_90
private theorem h90_91 : Mixed 104383 104384 := r104383
private theorem h91_92 : Mixed 104384 104393 := g104383
private theorem h92_93 : Mixed 104393 104394 := r104393
private theorem h91_93 : Mixed 104384 104394 := mixed_join (b:=104393) h91_92 h92_93
private theorem h90_93 : Mixed 104383 104394 := mixed_join (b:=104384) h90_91 h91_93
private theorem h93_94 : Mixed 104394 104399 := g104393
private theorem h94_95 : Mixed 104399 104400 := r104399
private theorem h95_96 : Mixed 104400 104417 := g104399
private theorem h94_96 : Mixed 104399 104417 := mixed_join (b:=104400) h94_95 h95_96
private theorem h93_96 : Mixed 104394 104417 := mixed_join (b:=104399) h93_94 h94_96
private theorem h90_96 : Mixed 104383 104417 := mixed_join (b:=104394) h90_93 h93_96
private theorem h84_96 : Mixed 104347 104417 := mixed_join (b:=104383) h84_90 h90_96
private theorem h72_96 : Mixed 104287 104417 := mixed_join (b:=104347) h72_84 h84_96
private theorem h48_96 : Mixed 104147 104417 := mixed_join (b:=104287) h48_72 h72_96
private theorem h0_96 : Mixed 103913 104417 := mixed_join (b:=104147) h0_48 h48_96
public theorem rows : Mixed 103913 104417 := h0_96
end ButheNumeric.Rect.RectGroup209
