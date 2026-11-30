module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup033
private theorem s12821x0_1 : Sum (candidate 12821) 1 192 1050 := checked (by decide +kernel)
private theorem s12821x1_2 : Sum (candidate 12821) 193 175 (-3217) := checked (by decide +kernel)
private theorem s12821x0_2 : Sum (candidate 12821) 1 367 (-2167) := join (a:=1) (n:=192) (m:=175) (z:=1050) (w:=(-3217)) s12821x0_1 s12821x1_2
private theorem p12821x0_1 : Sum (page 12821) 0 32 71850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12821x1_2 : Sum (page 12821) 32 32 (-57906) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12821x2_3 : Sum (page 12821) 64 32 (-73968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12821x1_3 : Sum (page 12821) 32 64 (-131874) := join (a:=32) (n:=32) (m:=32) (z:=(-57906)) (w:=(-73968)) p12821x1_2 p12821x2_3
private theorem p12821x0_3 : Sum (page 12821) 0 96 (-60024) := join (a:=0) (n:=32) (m:=64) (z:=71850) (w:=(-131874)) p12821x0_1 p12821x1_3
private theorem p12821x3_4 : Sum (page 12821) 96 32 52508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12821x4_5 : Sum (page 12821) 128 32 7850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12821x3_5 : Sum (page 12821) 96 64 60358 := join (a:=96) (n:=32) (m:=32) (z:=52508) (w:=7850) p12821x3_4 p12821x4_5
private theorem p12821x5_6 : Sum (page 12821) 160 32 2525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12821x6_7 : Sum (page 12821) 192 15 (-23445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12821x5_7 : Sum (page 12821) 160 47 (-20920) := join (a:=160) (n:=32) (m:=15) (z:=2525) (w:=(-23445)) p12821x5_6 p12821x6_7
private theorem p12821x3_7 : Sum (page 12821) 96 111 39438 := join (a:=96) (n:=64) (m:=47) (z:=60358) (w:=(-20920)) p12821x3_5 p12821x5_7
private theorem p12821x0_7 : Sum (page 12821) 0 207 (-20586) := join (a:=0) (n:=96) (m:=111) (z:=(-60024)) (w:=39438) p12821x0_3 p12821x3_7
private theorem r12821 : Mixed 12821 12822 := rect_one (certify (K:=367) (blocks:=207) (s:=(-2167)) (t:=(-20586)) (by decide +kernel) s12821x0_2 p12821x0_7 (by decide +kernel))
private theorem g12821 : Mixed 12822 12823 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s12823x0_1 : Sum (candidate 12823) 1 192 1006 := checked (by decide +kernel)
private theorem s12823x1_2 : Sum (candidate 12823) 193 175 (-3116) := checked (by decide +kernel)
private theorem s12823x0_2 : Sum (candidate 12823) 1 367 (-2110) := join (a:=1) (n:=192) (m:=175) (z:=1006) (w:=(-3116)) s12823x0_1 s12823x1_2
private theorem p12823x0_1 : Sum (page 12823) 0 32 71827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12823x1_2 : Sum (page 12823) 32 32 (-57893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12823x2_3 : Sum (page 12823) 64 32 (-73870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12823x1_3 : Sum (page 12823) 32 64 (-131763) := join (a:=32) (n:=32) (m:=32) (z:=(-57893)) (w:=(-73870)) p12823x1_2 p12823x2_3
private theorem p12823x0_3 : Sum (page 12823) 0 96 (-59936) := join (a:=0) (n:=32) (m:=64) (z:=71827) (w:=(-131763)) p12823x0_1 p12823x1_3
private theorem p12823x3_4 : Sum (page 12823) 96 32 52429 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12823x4_5 : Sum (page 12823) 128 32 7805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12823x3_5 : Sum (page 12823) 96 64 60234 := join (a:=96) (n:=32) (m:=32) (z:=52429) (w:=7805) p12823x3_4 p12823x4_5
private theorem p12823x5_6 : Sum (page 12823) 160 32 2525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12823x6_7 : Sum (page 12823) 192 15 (-23466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12823x5_7 : Sum (page 12823) 160 47 (-20941) := join (a:=160) (n:=32) (m:=15) (z:=2525) (w:=(-23466)) p12823x5_6 p12823x6_7
private theorem p12823x3_7 : Sum (page 12823) 96 111 39293 := join (a:=96) (n:=64) (m:=47) (z:=60234) (w:=(-20941)) p12823x3_5 p12823x5_7
private theorem p12823x0_7 : Sum (page 12823) 0 207 (-20643) := join (a:=0) (n:=96) (m:=111) (z:=(-59936)) (w:=39293) p12823x0_3 p12823x3_7
private theorem r12823 : Mixed 12823 12824 := rect_one (certify (K:=367) (blocks:=207) (s:=(-2110)) (t:=(-20643)) (by decide +kernel) s12823x0_2 p12823x0_7 (by decide +kernel))
private theorem g12823 : Mixed 12824 12829 := from_sparse (skip_interval (n:=5) (w:=0x4328083608) (by decide +kernel))
private theorem s12829x0_1 : Sum (candidate 12829) 1 192 1004 := checked (by decide +kernel)
private theorem s12829x1_2 : Sum (candidate 12829) 193 175 (-2921) := checked (by decide +kernel)
private theorem s12829x0_2 : Sum (candidate 12829) 1 367 (-1917) := join (a:=1) (n:=192) (m:=175) (z:=1004) (w:=(-2921)) s12829x0_1 s12829x1_2
private theorem p12829x0_1 : Sum (page 12829) 0 32 71767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12829x1_2 : Sum (page 12829) 32 32 (-57864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12829x2_3 : Sum (page 12829) 64 32 (-73917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12829x1_3 : Sum (page 12829) 32 64 (-131781) := join (a:=32) (n:=32) (m:=32) (z:=(-57864)) (w:=(-73917)) p12829x1_2 p12829x2_3
private theorem p12829x0_3 : Sum (page 12829) 0 96 (-60014) := join (a:=0) (n:=32) (m:=64) (z:=71767) (w:=(-131781)) p12829x0_1 p12829x1_3
private theorem p12829x3_4 : Sum (page 12829) 96 32 52345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12829x4_5 : Sum (page 12829) 128 32 7722 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12829x3_5 : Sum (page 12829) 96 64 60067 := join (a:=96) (n:=32) (m:=32) (z:=52345) (w:=7722) p12829x3_4 p12829x4_5
private theorem p12829x5_6 : Sum (page 12829) 160 32 2515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12829x6_7 : Sum (page 12829) 192 15 (-23404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12829x5_7 : Sum (page 12829) 160 47 (-20889) := join (a:=160) (n:=32) (m:=15) (z:=2515) (w:=(-23404)) p12829x5_6 p12829x6_7
private theorem p12829x3_7 : Sum (page 12829) 96 111 39178 := join (a:=96) (n:=64) (m:=47) (z:=60067) (w:=(-20889)) p12829x3_5 p12829x5_7
private theorem p12829x0_7 : Sum (page 12829) 0 207 (-20836) := join (a:=0) (n:=96) (m:=111) (z:=(-60014)) (w:=39178) p12829x0_3 p12829x3_7
private theorem r12829 : Mixed 12829 12830 := rect_one (certify (K:=367) (blocks:=207) (s:=(-1917)) (t:=(-20836)) (by decide +kernel) s12829x0_2 p12829x0_7 (by decide +kernel))
private theorem g12829 : Mixed 12830 12841 := from_sparse (skip_interval (n:=11) (w:=0x204a02018100a02148800602) (by decide +kernel))
private theorem s12841x0_1 : Sum (candidate 12841) 1 192 1081 := checked (by decide +kernel)
private theorem s12841x1_2 : Sum (candidate 12841) 193 175 (-3158) := checked (by decide +kernel)
private theorem s12841x0_2 : Sum (candidate 12841) 1 367 (-2077) := join (a:=1) (n:=192) (m:=175) (z:=1081) (w:=(-3158)) s12841x0_1 s12841x1_2
private theorem p12841x0_1 : Sum (page 12841) 0 32 71727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12841x1_2 : Sum (page 12841) 32 32 (-57778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12841x2_3 : Sum (page 12841) 64 32 (-73867) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12841x1_3 : Sum (page 12841) 32 64 (-131645) := join (a:=32) (n:=32) (m:=32) (z:=(-57778)) (w:=(-73867)) p12841x1_2 p12841x2_3
private theorem p12841x0_3 : Sum (page 12841) 0 96 (-59918) := join (a:=0) (n:=32) (m:=64) (z:=71727) (w:=(-131645)) p12841x0_1 p12841x1_3
private theorem p12841x3_4 : Sum (page 12841) 96 32 52391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12841x4_5 : Sum (page 12841) 128 32 7779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12841x3_5 : Sum (page 12841) 96 64 60170 := join (a:=96) (n:=32) (m:=32) (z:=52391) (w:=7779) p12841x3_4 p12841x4_5
private theorem p12841x5_6 : Sum (page 12841) 160 32 2451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12841x6_7 : Sum (page 12841) 192 15 (-23379) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12841x5_7 : Sum (page 12841) 160 47 (-20928) := join (a:=160) (n:=32) (m:=15) (z:=2451) (w:=(-23379)) p12841x5_6 p12841x6_7
private theorem p12841x3_7 : Sum (page 12841) 96 111 39242 := join (a:=96) (n:=64) (m:=47) (z:=60170) (w:=(-20928)) p12841x3_5 p12841x5_7
private theorem p12841x0_7 : Sum (page 12841) 0 207 (-20676) := join (a:=0) (n:=96) (m:=111) (z:=(-59918)) (w:=39242) p12841x0_3 p12841x3_7
private theorem r12841 : Mixed 12841 12842 := rect_one (certify (K:=367) (blocks:=207) (s:=(-2077)) (t:=(-20676)) (by decide +kernel) s12841x0_2 p12841x0_7 (by decide +kernel))
private theorem g12841 : Mixed 12842 12853 := from_sparse (skip_interval (n:=11) (w:=0x108e02018403a02028101202) (by decide +kernel))
private theorem s12853x0_1 : Sum (candidate 12853) 1 192 1013 := checked (by decide +kernel)
private theorem s12853x1_2 : Sum (candidate 12853) 193 175 (-3109) := checked (by decide +kernel)
private theorem s12853x0_2 : Sum (candidate 12853) 1 367 (-2096) := join (a:=1) (n:=192) (m:=175) (z:=1013) (w:=(-3109)) s12853x0_1 s12853x1_2
private theorem p12853x0_1 : Sum (page 12853) 0 32 71657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12853x1_2 : Sum (page 12853) 32 32 (-57724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12853x2_3 : Sum (page 12853) 64 32 (-73753) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12853x1_3 : Sum (page 12853) 32 64 (-131477) := join (a:=32) (n:=32) (m:=32) (z:=(-57724)) (w:=(-73753)) p12853x1_2 p12853x2_3
private theorem p12853x0_3 : Sum (page 12853) 0 96 (-59820) := join (a:=0) (n:=32) (m:=64) (z:=71657) (w:=(-131477)) p12853x0_1 p12853x1_3
private theorem p12853x3_4 : Sum (page 12853) 96 32 52317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12853x4_5 : Sum (page 12853) 128 32 7705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12853x3_5 : Sum (page 12853) 96 64 60022 := join (a:=96) (n:=32) (m:=32) (z:=52317) (w:=7705) p12853x3_4 p12853x4_5
private theorem p12853x5_6 : Sum (page 12853) 160 32 2518 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12853x6_7 : Sum (page 12853) 192 15 (-23377) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12853x5_7 : Sum (page 12853) 160 47 (-20859) := join (a:=160) (n:=32) (m:=15) (z:=2518) (w:=(-23377)) p12853x5_6 p12853x6_7
private theorem p12853x3_7 : Sum (page 12853) 96 111 39163 := join (a:=96) (n:=64) (m:=47) (z:=60022) (w:=(-20859)) p12853x3_5 p12853x5_7
private theorem p12853x0_7 : Sum (page 12853) 0 207 (-20657) := join (a:=0) (n:=96) (m:=111) (z:=(-59820)) (w:=39163) p12853x0_3 p12853x3_7
private theorem r12853 : Mixed 12853 12854 := rect_one (certify (K:=367) (blocks:=207) (s:=(-2096)) (t:=(-20657)) (by decide +kernel) s12853x0_2 p12853x0_7 (by decide +kernel))
private theorem g12853 : Mixed 12854 12889 := from_sparse (skip_interval (n:=35) (w:=0x206202018101a02058406a0227810ce02018207a02088100602029002602048100e02068200602) (by decide +kernel))
private theorem s12889x0_1 : Sum (candidate 12889) 1 192 1134 := checked (by decide +kernel)
private theorem s12889x1_2 : Sum (candidate 12889) 193 174 (-3155) := checked (by decide +kernel)
private theorem s12889x0_2 : Sum (candidate 12889) 1 366 (-2021) := join (a:=1) (n:=192) (m:=174) (z:=1134) (w:=(-3155)) s12889x0_1 s12889x1_2
private theorem p12889x0_1 : Sum (page 12889) 0 32 71451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12889x1_2 : Sum (page 12889) 32 32 (-57653) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12889x2_3 : Sum (page 12889) 64 32 (-73599) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12889x1_3 : Sum (page 12889) 32 64 (-131252) := join (a:=32) (n:=32) (m:=32) (z:=(-57653)) (w:=(-73599)) p12889x1_2 p12889x2_3
private theorem p12889x0_3 : Sum (page 12889) 0 96 (-59801) := join (a:=0) (n:=32) (m:=64) (z:=71451) (w:=(-131252)) p12889x0_1 p12889x1_3
private theorem p12889x3_4 : Sum (page 12889) 96 32 52126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12889x4_5 : Sum (page 12889) 128 32 7757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12889x3_5 : Sum (page 12889) 96 64 59883 := join (a:=96) (n:=32) (m:=32) (z:=52126) (w:=7757) p12889x3_4 p12889x4_5
private theorem p12889x5_6 : Sum (page 12889) 160 32 2564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12889x6_7 : Sum (page 12889) 192 15 (-23316) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12889x5_7 : Sum (page 12889) 160 47 (-20752) := join (a:=160) (n:=32) (m:=15) (z:=2564) (w:=(-23316)) p12889x5_6 p12889x6_7
private theorem p12889x3_7 : Sum (page 12889) 96 111 39131 := join (a:=96) (n:=64) (m:=47) (z:=59883) (w:=(-20752)) p12889x3_5 p12889x5_7
private theorem p12889x0_7 : Sum (page 12889) 0 207 (-20670) := join (a:=0) (n:=96) (m:=111) (z:=(-59801)) (w:=39131) p12889x0_3 p12889x3_7
private theorem r12889 : Mixed 12889 12890 := rect_one (certify (K:=366) (blocks:=207) (s:=(-2021)) (t:=(-20670)) (by decide +kernel) s12889x0_2 p12889x0_7 (by decide +kernel))
private theorem g12889 : Mixed 12890 12893 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s12893x0_1 : Sum (candidate 12893) 1 192 1109 := checked (by decide +kernel)
private theorem s12893x1_2 : Sum (candidate 12893) 193 173 (-3193) := checked (by decide +kernel)
private theorem s12893x0_2 : Sum (candidate 12893) 1 365 (-2084) := join (a:=1) (n:=192) (m:=173) (z:=1109) (w:=(-3193)) s12893x0_1 s12893x1_2
private theorem p12893x0_1 : Sum (page 12893) 0 32 71466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12893x1_2 : Sum (page 12893) 32 32 (-57619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12893x2_3 : Sum (page 12893) 64 32 (-73530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12893x1_3 : Sum (page 12893) 32 64 (-131149) := join (a:=32) (n:=32) (m:=32) (z:=(-57619)) (w:=(-73530)) p12893x1_2 p12893x2_3
private theorem p12893x0_3 : Sum (page 12893) 0 96 (-59683) := join (a:=0) (n:=32) (m:=64) (z:=71466) (w:=(-131149)) p12893x0_1 p12893x1_3
private theorem p12893x3_4 : Sum (page 12893) 96 32 52179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12893x4_5 : Sum (page 12893) 128 32 7731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12893x3_5 : Sum (page 12893) 96 64 59910 := join (a:=96) (n:=32) (m:=32) (z:=52179) (w:=7731) p12893x3_4 p12893x4_5
private theorem p12893x5_6 : Sum (page 12893) 160 32 2551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12893x6_7 : Sum (page 12893) 192 15 (-23323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12893x5_7 : Sum (page 12893) 160 47 (-20772) := join (a:=160) (n:=32) (m:=15) (z:=2551) (w:=(-23323)) p12893x5_6 p12893x6_7
private theorem p12893x3_7 : Sum (page 12893) 96 111 39138 := join (a:=96) (n:=64) (m:=47) (z:=59910) (w:=(-20772)) p12893x3_5 p12893x5_7
private theorem p12893x0_7 : Sum (page 12893) 0 207 (-20545) := join (a:=0) (n:=96) (m:=111) (z:=(-59683)) (w:=39138) p12893x0_3 p12893x3_7
private theorem r12893 : Mixed 12893 12894 := rect_one (certify (K:=365) (blocks:=207) (s:=(-2084)) (t:=(-20545)) (by decide +kernel) s12893x0_2 p12893x0_7 (by decide +kernel))
private theorem g12893 : Mixed 12894 12899 := from_sparse (skip_interval (n:=5) (w:=0x2048800a02) (by decide +kernel))
private theorem s12899x0_1 : Sum (candidate 12899) 1 192 1110 := checked (by decide +kernel)
private theorem s12899x1_2 : Sum (candidate 12899) 193 173 (-3060) := checked (by decide +kernel)
private theorem s12899x0_2 : Sum (candidate 12899) 1 365 (-1950) := join (a:=1) (n:=192) (m:=173) (z:=1110) (w:=(-3060)) s12899x0_1 s12899x1_2
private theorem p12899x0_1 : Sum (page 12899) 0 32 71390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12899x1_2 : Sum (page 12899) 32 32 (-57568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12899x2_3 : Sum (page 12899) 64 32 (-73484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12899x1_3 : Sum (page 12899) 32 64 (-131052) := join (a:=32) (n:=32) (m:=32) (z:=(-57568)) (w:=(-73484)) p12899x1_2 p12899x2_3
private theorem p12899x0_3 : Sum (page 12899) 0 96 (-59662) := join (a:=0) (n:=32) (m:=64) (z:=71390) (w:=(-131052)) p12899x0_1 p12899x1_3
private theorem p12899x3_4 : Sum (page 12899) 96 32 52133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12899x4_5 : Sum (page 12899) 128 32 7703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12899x3_5 : Sum (page 12899) 96 64 59836 := join (a:=96) (n:=32) (m:=32) (z:=52133) (w:=7703) p12899x3_4 p12899x4_5
private theorem p12899x5_6 : Sum (page 12899) 160 32 2466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12899x6_7 : Sum (page 12899) 192 15 (-23319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12899x5_7 : Sum (page 12899) 160 47 (-20853) := join (a:=160) (n:=32) (m:=15) (z:=2466) (w:=(-23319)) p12899x5_6 p12899x6_7
private theorem p12899x3_7 : Sum (page 12899) 96 111 38983 := join (a:=96) (n:=64) (m:=47) (z:=59836) (w:=(-20853)) p12899x3_5 p12899x5_7
private theorem p12899x0_7 : Sum (page 12899) 0 207 (-20679) := join (a:=0) (n:=96) (m:=111) (z:=(-59662)) (w:=38983) p12899x0_3 p12899x3_7
private theorem r12899 : Mixed 12899 12900 := rect_one (certify (K:=365) (blocks:=207) (s:=(-1950)) (t:=(-20679)) (by decide +kernel) s12899x0_2 p12899x0_7 (by decide +kernel))
private theorem g12899 : Mixed 12900 12907 := from_sparse (skip_interval (n:=7) (w:=0x80a08018080e04) (by decide +kernel))
private theorem s12907x0_1 : Sum (candidate 12907) 1 192 1172 := checked (by decide +kernel)
private theorem s12907x1_2 : Sum (candidate 12907) 193 173 (-3161) := checked (by decide +kernel)
private theorem s12907x0_2 : Sum (candidate 12907) 1 365 (-1989) := join (a:=1) (n:=192) (m:=173) (z:=1172) (w:=(-3161)) s12907x0_1 s12907x1_2
private theorem p12907x0_1 : Sum (page 12907) 0 32 71343 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12907x1_2 : Sum (page 12907) 32 32 (-57492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12907x2_3 : Sum (page 12907) 64 32 (-73433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12907x1_3 : Sum (page 12907) 32 64 (-130925) := join (a:=32) (n:=32) (m:=32) (z:=(-57492)) (w:=(-73433)) p12907x1_2 p12907x2_3
private theorem p12907x0_3 : Sum (page 12907) 0 96 (-59582) := join (a:=0) (n:=32) (m:=64) (z:=71343) (w:=(-130925)) p12907x0_1 p12907x1_3
private theorem p12907x3_4 : Sum (page 12907) 96 32 52087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12907x4_5 : Sum (page 12907) 128 32 7702 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12907x3_5 : Sum (page 12907) 96 64 59789 := join (a:=96) (n:=32) (m:=32) (z:=52087) (w:=7702) p12907x3_4 p12907x4_5
private theorem p12907x5_6 : Sum (page 12907) 160 32 2472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12907x6_7 : Sum (page 12907) 192 15 (-23319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12907x5_7 : Sum (page 12907) 160 47 (-20847) := join (a:=160) (n:=32) (m:=15) (z:=2472) (w:=(-23319)) p12907x5_6 p12907x6_7
private theorem p12907x3_7 : Sum (page 12907) 96 111 38942 := join (a:=96) (n:=64) (m:=47) (z:=59789) (w:=(-20847)) p12907x3_5 p12907x5_7
private theorem p12907x0_7 : Sum (page 12907) 0 207 (-20640) := join (a:=0) (n:=96) (m:=111) (z:=(-59582)) (w:=38942) p12907x0_3 p12907x3_7
private theorem r12907 : Mixed 12907 12908 := rect_one (certify (K:=365) (blocks:=207) (s:=(-1989)) (t:=(-20640)) (by decide +kernel) s12907x0_2 p12907x0_7 (by decide +kernel))
private theorem g12907 : Mixed 12908 12911 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s12911x0_1 : Sum (candidate 12911) 1 192 1015 := checked (by decide +kernel)
private theorem s12911x1_2 : Sum (candidate 12911) 193 173 (-3183) := checked (by decide +kernel)
private theorem s12911x0_2 : Sum (candidate 12911) 1 365 (-2168) := join (a:=1) (n:=192) (m:=173) (z:=1015) (w:=(-3183)) s12911x0_1 s12911x1_2
private theorem p12911x0_1 : Sum (page 12911) 0 32 71368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12911x1_2 : Sum (page 12911) 32 32 (-57446) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12911x2_3 : Sum (page 12911) 64 32 (-73460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12911x1_3 : Sum (page 12911) 32 64 (-130906) := join (a:=32) (n:=32) (m:=32) (z:=(-57446)) (w:=(-73460)) p12911x1_2 p12911x2_3
private theorem p12911x0_3 : Sum (page 12911) 0 96 (-59538) := join (a:=0) (n:=32) (m:=64) (z:=71368) (w:=(-130906)) p12911x0_1 p12911x1_3
private theorem p12911x3_4 : Sum (page 12911) 96 32 52037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12911x4_5 : Sum (page 12911) 128 32 7806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12911x3_5 : Sum (page 12911) 96 64 59843 := join (a:=96) (n:=32) (m:=32) (z:=52037) (w:=7806) p12911x3_4 p12911x4_5
private theorem p12911x5_6 : Sum (page 12911) 160 32 2496 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12911x6_7 : Sum (page 12911) 192 15 (-23262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12911x5_7 : Sum (page 12911) 160 47 (-20766) := join (a:=160) (n:=32) (m:=15) (z:=2496) (w:=(-23262)) p12911x5_6 p12911x6_7
private theorem p12911x3_7 : Sum (page 12911) 96 111 39077 := join (a:=96) (n:=64) (m:=47) (z:=59843) (w:=(-20766)) p12911x3_5 p12911x5_7
private theorem p12911x0_7 : Sum (page 12911) 0 207 (-20461) := join (a:=0) (n:=96) (m:=111) (z:=(-59538)) (w:=39077) p12911x0_3 p12911x3_7
private theorem r12911 : Mixed 12911 12912 := rect_one (certify (K:=365) (blocks:=207) (s:=(-2168)) (t:=(-20461)) (by decide +kernel) s12911x0_2 p12911x0_7 (by decide +kernel))
private theorem g12911 : Mixed 12912 12917 := from_sparse (skip_interval (n:=5) (w:=0x4048084a10) (by decide +kernel))
private theorem s12917x0_1 : Sum (candidate 12917) 1 192 1003 := checked (by decide +kernel)
private theorem s12917x1_2 : Sum (candidate 12917) 193 173 (-3151) := checked (by decide +kernel)
private theorem s12917x0_2 : Sum (candidate 12917) 1 365 (-2148) := join (a:=1) (n:=192) (m:=173) (z:=1003) (w:=(-3151)) s12917x0_1 s12917x1_2
private theorem p12917x0_1 : Sum (page 12917) 0 32 71339 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12917x1_2 : Sum (page 12917) 32 32 (-57537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12917x2_3 : Sum (page 12917) 64 32 (-73424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12917x1_3 : Sum (page 12917) 32 64 (-130961) := join (a:=32) (n:=32) (m:=32) (z:=(-57537)) (w:=(-73424)) p12917x1_2 p12917x2_3
private theorem p12917x0_3 : Sum (page 12917) 0 96 (-59622) := join (a:=0) (n:=32) (m:=64) (z:=71339) (w:=(-130961)) p12917x0_1 p12917x1_3
private theorem p12917x3_4 : Sum (page 12917) 96 32 52120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12917x4_5 : Sum (page 12917) 128 32 7715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12917x3_5 : Sum (page 12917) 96 64 59835 := join (a:=96) (n:=32) (m:=32) (z:=52120) (w:=7715) p12917x3_4 p12917x4_5
private theorem p12917x5_6 : Sum (page 12917) 160 32 2580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12917x6_7 : Sum (page 12917) 192 15 (-23274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12917x5_7 : Sum (page 12917) 160 47 (-20694) := join (a:=160) (n:=32) (m:=15) (z:=2580) (w:=(-23274)) p12917x5_6 p12917x6_7
private theorem p12917x3_7 : Sum (page 12917) 96 111 39141 := join (a:=96) (n:=64) (m:=47) (z:=59835) (w:=(-20694)) p12917x3_5 p12917x5_7
private theorem p12917x0_7 : Sum (page 12917) 0 207 (-20481) := join (a:=0) (n:=96) (m:=111) (z:=(-59622)) (w:=39141) p12917x0_3 p12917x3_7
private theorem r12917 : Mixed 12917 12918 := rect_one (certify (K:=365) (blocks:=207) (s:=(-2148)) (t:=(-20481)) (by decide +kernel) s12917x0_2 p12917x0_7 (by decide +kernel))
private theorem g12917 : Mixed 12918 12919 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s12919x0_1 : Sum (candidate 12919) 1 192 1000 := checked (by decide +kernel)
private theorem s12919x1_2 : Sum (candidate 12919) 193 173 (-3146) := checked (by decide +kernel)
private theorem s12919x0_2 : Sum (candidate 12919) 1 365 (-2146) := join (a:=1) (n:=192) (m:=173) (z:=1000) (w:=(-3146)) s12919x0_1 s12919x1_2
private theorem p12919x0_1 : Sum (page 12919) 0 32 71241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12919x1_2 : Sum (page 12919) 32 32 (-57412) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12919x2_3 : Sum (page 12919) 64 32 (-73353) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12919x1_3 : Sum (page 12919) 32 64 (-130765) := join (a:=32) (n:=32) (m:=32) (z:=(-57412)) (w:=(-73353)) p12919x1_2 p12919x2_3
private theorem p12919x0_3 : Sum (page 12919) 0 96 (-59524) := join (a:=0) (n:=32) (m:=64) (z:=71241) (w:=(-130765)) p12919x0_1 p12919x1_3
private theorem p12919x3_4 : Sum (page 12919) 96 32 52049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12919x4_5 : Sum (page 12919) 128 32 7712 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12919x3_5 : Sum (page 12919) 96 64 59761 := join (a:=96) (n:=32) (m:=32) (z:=52049) (w:=7712) p12919x3_4 p12919x4_5
private theorem p12919x5_6 : Sum (page 12919) 160 32 2546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12919x6_7 : Sum (page 12919) 192 15 (-23266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12919x5_7 : Sum (page 12919) 160 47 (-20720) := join (a:=160) (n:=32) (m:=15) (z:=2546) (w:=(-23266)) p12919x5_6 p12919x6_7
private theorem p12919x3_7 : Sum (page 12919) 96 111 39041 := join (a:=96) (n:=64) (m:=47) (z:=59761) (w:=(-20720)) p12919x3_5 p12919x5_7
private theorem p12919x0_7 : Sum (page 12919) 0 207 (-20483) := join (a:=0) (n:=96) (m:=111) (z:=(-59524)) (w:=39041) p12919x0_3 p12919x3_7
private theorem r12919 : Mixed 12919 12920 := rect_one (certify (K:=365) (blocks:=207) (s:=(-2146)) (t:=(-20483)) (by decide +kernel) s12919x0_2 p12919x0_7 (by decide +kernel))
private theorem g12919 : Mixed 12920 12923 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s12923x0_1 : Sum (candidate 12923) 1 192 1095 := checked (by decide +kernel)
private theorem s12923x1_2 : Sum (candidate 12923) 193 173 (-3170) := checked (by decide +kernel)
private theorem s12923x0_2 : Sum (candidate 12923) 1 365 (-2075) := join (a:=1) (n:=192) (m:=173) (z:=1095) (w:=(-3170)) s12923x0_1 s12923x1_2
private theorem p12923x0_1 : Sum (page 12923) 0 32 71262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12923x1_2 : Sum (page 12923) 32 32 (-57468) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12923x2_3 : Sum (page 12923) 64 32 (-73323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12923x1_3 : Sum (page 12923) 32 64 (-130791) := join (a:=32) (n:=32) (m:=32) (z:=(-57468)) (w:=(-73323)) p12923x1_2 p12923x2_3
private theorem p12923x0_3 : Sum (page 12923) 0 96 (-59529) := join (a:=0) (n:=32) (m:=64) (z:=71262) (w:=(-130791)) p12923x0_1 p12923x1_3
private theorem p12923x3_4 : Sum (page 12923) 96 32 52011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12923x4_5 : Sum (page 12923) 128 32 7664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12923x3_5 : Sum (page 12923) 96 64 59675 := join (a:=96) (n:=32) (m:=32) (z:=52011) (w:=7664) p12923x3_4 p12923x4_5
private theorem p12923x5_6 : Sum (page 12923) 160 32 2539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12923x6_7 : Sum (page 12923) 192 15 (-23239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12923x5_7 : Sum (page 12923) 160 47 (-20700) := join (a:=160) (n:=32) (m:=15) (z:=2539) (w:=(-23239)) p12923x5_6 p12923x6_7
private theorem p12923x3_7 : Sum (page 12923) 96 111 38975 := join (a:=96) (n:=64) (m:=47) (z:=59675) (w:=(-20700)) p12923x3_5 p12923x5_7
private theorem p12923x0_7 : Sum (page 12923) 0 207 (-20554) := join (a:=0) (n:=96) (m:=111) (z:=(-59529)) (w:=38975) p12923x0_3 p12923x3_7
private theorem r12923 : Mixed 12923 12924 := rect_one (certify (K:=365) (blocks:=207) (s:=(-2075)) (t:=(-20554)) (by decide +kernel) s12923x0_2 p12923x0_7 (by decide +kernel))
private theorem g12923 : Mixed 12924 12941 := from_sparse (skip_interval (n:=17) (w:=0x4018082208028083604218080e65018083204) (by decide +kernel))
private theorem s12941x0_1 : Sum (candidate 12941) 1 192 1151 := checked (by decide +kernel)
private theorem s12941x1_2 : Sum (candidate 12941) 193 172 (-3183) := checked (by decide +kernel)
private theorem s12941x0_2 : Sum (candidate 12941) 1 364 (-2032) := join (a:=1) (n:=192) (m:=172) (z:=1151) (w:=(-3183)) s12941x0_1 s12941x1_2
private theorem p12941x0_1 : Sum (page 12941) 0 32 71166 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12941x1_2 : Sum (page 12941) 32 32 (-57319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12941x2_3 : Sum (page 12941) 64 32 (-73263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12941x1_3 : Sum (page 12941) 32 64 (-130582) := join (a:=32) (n:=32) (m:=32) (z:=(-57319)) (w:=(-73263)) p12941x1_2 p12941x2_3
private theorem p12941x0_3 : Sum (page 12941) 0 96 (-59416) := join (a:=0) (n:=32) (m:=64) (z:=71166) (w:=(-130582)) p12941x0_1 p12941x1_3
private theorem p12941x3_4 : Sum (page 12941) 96 32 51916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12941x4_5 : Sum (page 12941) 128 32 7697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12941x3_5 : Sum (page 12941) 96 64 59613 := join (a:=96) (n:=32) (m:=32) (z:=51916) (w:=7697) p12941x3_4 p12941x4_5
private theorem p12941x5_6 : Sum (page 12941) 160 32 2514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12941x6_7 : Sum (page 12941) 192 15 (-23246) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12941x5_7 : Sum (page 12941) 160 47 (-20732) := join (a:=160) (n:=32) (m:=15) (z:=2514) (w:=(-23246)) p12941x5_6 p12941x6_7
private theorem p12941x3_7 : Sum (page 12941) 96 111 38881 := join (a:=96) (n:=64) (m:=47) (z:=59613) (w:=(-20732)) p12941x3_5 p12941x5_7
private theorem p12941x0_7 : Sum (page 12941) 0 207 (-20535) := join (a:=0) (n:=96) (m:=111) (z:=(-59416)) (w:=38881) p12941x0_3 p12941x3_7
private theorem r12941 : Mixed 12941 12942 := rect_one (certify (K:=364) (blocks:=207) (s:=(-2032)) (t:=(-20535)) (by decide +kernel) s12941x0_2 p12941x0_7 (by decide +kernel))
private theorem g12941 : Mixed 12942 12953 := from_sparse (skip_interval (n:=11) (w:=0x2012020b810d602018400e02) (by decide +kernel))
private theorem s12953x0_1 : Sum (candidate 12953) 1 192 930 := checked (by decide +kernel)
private theorem s12953x1_2 : Sum (candidate 12953) 193 173 (-3144) := checked (by decide +kernel)
private theorem s12953x0_2 : Sum (candidate 12953) 1 365 (-2214) := join (a:=1) (n:=192) (m:=173) (z:=930) (w:=(-3144)) s12953x0_1 s12953x1_2
private theorem p12953x0_1 : Sum (page 12953) 0 32 71108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12953x1_2 : Sum (page 12953) 32 32 (-57315) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12953x2_3 : Sum (page 12953) 64 32 (-73100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12953x1_3 : Sum (page 12953) 32 64 (-130415) := join (a:=32) (n:=32) (m:=32) (z:=(-57315)) (w:=(-73100)) p12953x1_2 p12953x2_3
private theorem p12953x0_3 : Sum (page 12953) 0 96 (-59307) := join (a:=0) (n:=32) (m:=64) (z:=71108) (w:=(-130415)) p12953x0_1 p12953x1_3
private theorem p12953x3_4 : Sum (page 12953) 96 32 51899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12953x4_5 : Sum (page 12953) 128 32 7715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12953x3_5 : Sum (page 12953) 96 64 59614 := join (a:=96) (n:=32) (m:=32) (z:=51899) (w:=7715) p12953x3_4 p12953x4_5
private theorem p12953x5_6 : Sum (page 12953) 160 32 2515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12953x6_7 : Sum (page 12953) 192 14 (-26887) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12953x5_7 : Sum (page 12953) 160 46 (-24372) := join (a:=160) (n:=32) (m:=14) (z:=2515) (w:=(-26887)) p12953x5_6 p12953x6_7
private theorem p12953x3_7 : Sum (page 12953) 96 110 35242 := join (a:=96) (n:=64) (m:=46) (z:=59614) (w:=(-24372)) p12953x3_5 p12953x5_7
private theorem p12953x0_7 : Sum (page 12953) 0 206 (-24065) := join (a:=0) (n:=96) (m:=110) (z:=(-59307)) (w:=35242) p12953x0_3 p12953x3_7
private theorem r12953 : Mixed 12953 12954 := rect_one (certify (K:=365) (blocks:=206) (s:=(-2214)) (t:=(-24065)) (by decide +kernel) s12953x0_2 p12953x0_7 (by decide +kernel))
private theorem g12953 : Mixed 12954 12959 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s12959x0_1 : Sum (candidate 12959) 1 192 1102 := checked (by decide +kernel)
private theorem s12959x1_2 : Sum (candidate 12959) 193 173 (-3298) := checked (by decide +kernel)
private theorem s12959x0_2 : Sum (candidate 12959) 1 365 (-2196) := join (a:=1) (n:=192) (m:=173) (z:=1102) (w:=(-3298)) s12959x0_1 s12959x1_2
private theorem p12959x0_1 : Sum (page 12959) 0 32 71062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12959x1_2 : Sum (page 12959) 32 32 (-57256) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12959x2_3 : Sum (page 12959) 64 32 (-73172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12959x1_3 : Sum (page 12959) 32 64 (-130428) := join (a:=32) (n:=32) (m:=32) (z:=(-57256)) (w:=(-73172)) p12959x1_2 p12959x2_3
private theorem p12959x0_3 : Sum (page 12959) 0 96 (-59366) := join (a:=0) (n:=32) (m:=64) (z:=71062) (w:=(-130428)) p12959x0_1 p12959x1_3
private theorem p12959x3_4 : Sum (page 12959) 96 32 51863 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12959x4_5 : Sum (page 12959) 128 32 7723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12959x3_5 : Sum (page 12959) 96 64 59586 := join (a:=96) (n:=32) (m:=32) (z:=51863) (w:=7723) p12959x3_4 p12959x4_5
private theorem p12959x5_6 : Sum (page 12959) 160 32 2511 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12959x6_7 : Sum (page 12959) 192 14 (-26814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12959x5_7 : Sum (page 12959) 160 46 (-24303) := join (a:=160) (n:=32) (m:=14) (z:=2511) (w:=(-26814)) p12959x5_6 p12959x6_7
private theorem p12959x3_7 : Sum (page 12959) 96 110 35283 := join (a:=96) (n:=64) (m:=46) (z:=59586) (w:=(-24303)) p12959x3_5 p12959x5_7
private theorem p12959x0_7 : Sum (page 12959) 0 206 (-24083) := join (a:=0) (n:=96) (m:=110) (z:=(-59366)) (w:=35283) p12959x0_3 p12959x3_7
private theorem r12959 : Mixed 12959 12960 := rect_one (certify (K:=365) (blocks:=206) (s:=(-2196)) (t:=(-24083)) (by decide +kernel) s12959x0_2 p12959x0_7 (by decide +kernel))
private theorem g12959 : Mixed 12960 12967 := from_sparse (skip_interval (n:=7) (w:=0x80a04018081a20) (by decide +kernel))
private theorem s12967x0_1 : Sum (candidate 12967) 1 192 1229 := checked (by decide +kernel)
private theorem s12967x1_2 : Sum (candidate 12967) 193 173 (-3357) := checked (by decide +kernel)
private theorem s12967x0_2 : Sum (candidate 12967) 1 365 (-2128) := join (a:=1) (n:=192) (m:=173) (z:=1229) (w:=(-3357)) s12967x0_1 s12967x1_2
private theorem p12967x0_1 : Sum (page 12967) 0 32 71032 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12967x1_2 : Sum (page 12967) 32 32 (-57215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12967x2_3 : Sum (page 12967) 64 32 (-73072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12967x1_3 : Sum (page 12967) 32 64 (-130287) := join (a:=32) (n:=32) (m:=32) (z:=(-57215)) (w:=(-73072)) p12967x1_2 p12967x2_3
private theorem p12967x0_3 : Sum (page 12967) 0 96 (-59255) := join (a:=0) (n:=32) (m:=64) (z:=71032) (w:=(-130287)) p12967x0_1 p12967x1_3
private theorem p12967x3_4 : Sum (page 12967) 96 32 51850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12967x4_5 : Sum (page 12967) 128 32 7643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12967x3_5 : Sum (page 12967) 96 64 59493 := join (a:=96) (n:=32) (m:=32) (z:=51850) (w:=7643) p12967x3_4 p12967x4_5
private theorem p12967x5_6 : Sum (page 12967) 160 32 2458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12967x6_7 : Sum (page 12967) 192 14 (-26847) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12967x5_7 : Sum (page 12967) 160 46 (-24389) := join (a:=160) (n:=32) (m:=14) (z:=2458) (w:=(-26847)) p12967x5_6 p12967x6_7
private theorem p12967x3_7 : Sum (page 12967) 96 110 35104 := join (a:=96) (n:=64) (m:=46) (z:=59493) (w:=(-24389)) p12967x3_5 p12967x5_7
private theorem p12967x0_7 : Sum (page 12967) 0 206 (-24151) := join (a:=0) (n:=96) (m:=110) (z:=(-59255)) (w:=35104) p12967x0_3 p12967x3_7
private theorem r12967 : Mixed 12967 12968 := rect_one (certify (K:=365) (blocks:=206) (s:=(-2128)) (t:=(-24151)) (by decide +kernel) s12967x0_2 p12967x0_7 (by decide +kernel))
private theorem g12967 : Mixed 12968 12973 := from_sparse (skip_interval (n:=5) (w:=0x4038081208) (by decide +kernel))
private theorem s12973x0_1 : Sum (candidate 12973) 1 192 1239 := checked (by decide +kernel)
private theorem s12973x1_2 : Sum (candidate 12973) 193 173 (-3283) := checked (by decide +kernel)
private theorem s12973x0_2 : Sum (candidate 12973) 1 365 (-2044) := join (a:=1) (n:=192) (m:=173) (z:=1239) (w:=(-3283)) s12973x0_1 s12973x1_2
private theorem p12973x0_1 : Sum (page 12973) 0 32 70976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12973x1_2 : Sum (page 12973) 32 32 (-57210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12973x2_3 : Sum (page 12973) 64 32 (-73133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12973x1_3 : Sum (page 12973) 32 64 (-130343) := join (a:=32) (n:=32) (m:=32) (z:=(-57210)) (w:=(-73133)) p12973x1_2 p12973x2_3
private theorem p12973x0_3 : Sum (page 12973) 0 96 (-59367) := join (a:=0) (n:=32) (m:=64) (z:=70976) (w:=(-130343)) p12973x0_1 p12973x1_3
private theorem p12973x3_4 : Sum (page 12973) 96 32 51760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12973x4_5 : Sum (page 12973) 128 32 7703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12973x3_5 : Sum (page 12973) 96 64 59463 := join (a:=96) (n:=32) (m:=32) (z:=51760) (w:=7703) p12973x3_4 p12973x4_5
private theorem p12973x5_6 : Sum (page 12973) 160 32 2506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12973x6_7 : Sum (page 12973) 192 14 (-26837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12973x5_7 : Sum (page 12973) 160 46 (-24331) := join (a:=160) (n:=32) (m:=14) (z:=2506) (w:=(-26837)) p12973x5_6 p12973x6_7
private theorem p12973x3_7 : Sum (page 12973) 96 110 35132 := join (a:=96) (n:=64) (m:=46) (z:=59463) (w:=(-24331)) p12973x3_5 p12973x5_7
private theorem p12973x0_7 : Sum (page 12973) 0 206 (-24235) := join (a:=0) (n:=96) (m:=110) (z:=(-59367)) (w:=35132) p12973x0_3 p12973x3_7
private theorem r12973 : Mixed 12973 12974 := rect_one (certify (K:=365) (blocks:=206) (s:=(-2044)) (t:=(-24235)) (by decide +kernel) s12973x0_2 p12973x0_7 (by decide +kernel))
private theorem g12973 : Mixed 12974 12979 := from_sparse (skip_interval (n:=5) (w:=0x2098400602) (by decide +kernel))
private theorem s12979x0_1 : Sum (candidate 12979) 1 192 1040 := checked (by decide +kernel)
private theorem s12979x1_2 : Sum (candidate 12979) 193 173 (-3338) := checked (by decide +kernel)
private theorem s12979x0_2 : Sum (candidate 12979) 1 365 (-2298) := join (a:=1) (n:=192) (m:=173) (z:=1040) (w:=(-3338)) s12979x0_1 s12979x1_2
private theorem p12979x0_1 : Sum (page 12979) 0 32 70923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12979x1_2 : Sum (page 12979) 32 32 (-57168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12979x2_3 : Sum (page 12979) 64 32 (-73010) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12979x1_3 : Sum (page 12979) 32 64 (-130178) := join (a:=32) (n:=32) (m:=32) (z:=(-57168)) (w:=(-73010)) p12979x1_2 p12979x2_3
private theorem p12979x0_3 : Sum (page 12979) 0 96 (-59255) := join (a:=0) (n:=32) (m:=64) (z:=70923) (w:=(-130178)) p12979x0_1 p12979x1_3
private theorem p12979x3_4 : Sum (page 12979) 96 32 51818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12979x4_5 : Sum (page 12979) 128 32 7776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12979x3_5 : Sum (page 12979) 96 64 59594 := join (a:=96) (n:=32) (m:=32) (z:=51818) (w:=7776) p12979x3_4 p12979x4_5
private theorem p12979x5_6 : Sum (page 12979) 160 32 2470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12979x6_7 : Sum (page 12979) 192 14 (-26790) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12979x5_7 : Sum (page 12979) 160 46 (-24320) := join (a:=160) (n:=32) (m:=14) (z:=2470) (w:=(-26790)) p12979x5_6 p12979x6_7
private theorem p12979x3_7 : Sum (page 12979) 96 110 35274 := join (a:=96) (n:=64) (m:=46) (z:=59594) (w:=(-24320)) p12979x3_5 p12979x5_7
private theorem p12979x0_7 : Sum (page 12979) 0 206 (-23981) := join (a:=0) (n:=96) (m:=110) (z:=(-59255)) (w:=35274) p12979x0_3 p12979x3_7
private theorem r12979 : Mixed 12979 12980 := rect_one (certify (K:=365) (blocks:=206) (s:=(-2298)) (t:=(-23981)) (by decide +kernel) s12979x0_2 p12979x0_7 (by decide +kernel))
private theorem g12979 : Mixed 12980 12983 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s12983x0_1 : Sum (candidate 12983) 1 192 1017 := checked (by decide +kernel)
private theorem s12983x1_2 : Sum (candidate 12983) 193 173 (-3401) := checked (by decide +kernel)
private theorem s12983x0_2 : Sum (candidate 12983) 1 365 (-2384) := join (a:=1) (n:=192) (m:=173) (z:=1017) (w:=(-3401)) s12983x0_1 s12983x1_2
private theorem p12983x0_1 : Sum (page 12983) 0 32 70902 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12983x1_2 : Sum (page 12983) 32 32 (-57095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12983x2_3 : Sum (page 12983) 64 32 (-72991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12983x1_3 : Sum (page 12983) 32 64 (-130086) := join (a:=32) (n:=32) (m:=32) (z:=(-57095)) (w:=(-72991)) p12983x1_2 p12983x2_3
private theorem p12983x0_3 : Sum (page 12983) 0 96 (-59184) := join (a:=0) (n:=32) (m:=64) (z:=70902) (w:=(-130086)) p12983x0_1 p12983x1_3
private theorem p12983x3_4 : Sum (page 12983) 96 32 51840 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12983x4_5 : Sum (page 12983) 128 32 7707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12983x3_5 : Sum (page 12983) 96 64 59547 := join (a:=96) (n:=32) (m:=32) (z:=51840) (w:=7707) p12983x3_4 p12983x4_5
private theorem p12983x5_6 : Sum (page 12983) 160 32 2520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12983x6_7 : Sum (page 12983) 192 14 (-26778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12983x5_7 : Sum (page 12983) 160 46 (-24258) := join (a:=160) (n:=32) (m:=14) (z:=2520) (w:=(-26778)) p12983x5_6 p12983x6_7
private theorem p12983x3_7 : Sum (page 12983) 96 110 35289 := join (a:=96) (n:=64) (m:=46) (z:=59547) (w:=(-24258)) p12983x3_5 p12983x5_7
private theorem p12983x0_7 : Sum (page 12983) 0 206 (-23895) := join (a:=0) (n:=96) (m:=110) (z:=(-59184)) (w:=35289) p12983x0_3 p12983x3_7
private theorem r12983 : Mixed 12983 12984 := rect_one (certify (K:=365) (blocks:=206) (s:=(-2384)) (t:=(-23895)) (by decide +kernel) s12983x0_2 p12983x0_7 (by decide +kernel))
private theorem g12983 : Mixed 12984 13001 := from_sparse (skip_interval (n:=17) (w:=0x8018085204028080640058083e040d8080a08) (by decide +kernel))
private theorem s13001x0_1 : Sum (candidate 13001) 1 192 1086 := checked (by decide +kernel)
private theorem s13001x1_2 : Sum (candidate 13001) 193 172 (-3356) := checked (by decide +kernel)
private theorem s13001x0_2 : Sum (candidate 13001) 1 364 (-2270) := join (a:=1) (n:=192) (m:=172) (z:=1086) (w:=(-3356)) s13001x0_1 s13001x1_2
private theorem p13001x0_1 : Sum (page 13001) 0 32 70826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13001x1_2 : Sum (page 13001) 32 32 (-57034) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13001x2_3 : Sum (page 13001) 64 32 (-72855) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13001x1_3 : Sum (page 13001) 32 64 (-129889) := join (a:=32) (n:=32) (m:=32) (z:=(-57034)) (w:=(-72855)) p13001x1_2 p13001x2_3
private theorem p13001x0_3 : Sum (page 13001) 0 96 (-59063) := join (a:=0) (n:=32) (m:=64) (z:=70826) (w:=(-129889)) p13001x0_1 p13001x1_3
private theorem p13001x3_4 : Sum (page 13001) 96 32 51762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13001x4_5 : Sum (page 13001) 128 32 7705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13001x3_5 : Sum (page 13001) 96 64 59467 := join (a:=96) (n:=32) (m:=32) (z:=51762) (w:=7705) p13001x3_4 p13001x4_5
private theorem p13001x5_6 : Sum (page 13001) 160 32 2448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13001x6_7 : Sum (page 13001) 192 14 (-26789) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13001x5_7 : Sum (page 13001) 160 46 (-24341) := join (a:=160) (n:=32) (m:=14) (z:=2448) (w:=(-26789)) p13001x5_6 p13001x6_7
private theorem p13001x3_7 : Sum (page 13001) 96 110 35126 := join (a:=96) (n:=64) (m:=46) (z:=59467) (w:=(-24341)) p13001x3_5 p13001x5_7
private theorem p13001x0_7 : Sum (page 13001) 0 206 (-23937) := join (a:=0) (n:=96) (m:=110) (z:=(-59063)) (w:=35126) p13001x0_3 p13001x3_7
private theorem r13001 : Mixed 13001 13002 := rect_one (certify (K:=364) (blocks:=206) (s:=(-2270)) (t:=(-23937)) (by decide +kernel) s13001x0_2 p13001x0_7 (by decide +kernel))
private theorem g13001 : Mixed 13002 13003 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s13003x0_1 : Sum (candidate 13003) 1 192 1012 := checked (by decide +kernel)
private theorem s13003x1_2 : Sum (candidate 13003) 193 172 (-3270) := checked (by decide +kernel)
private theorem s13003x0_2 : Sum (candidate 13003) 1 364 (-2258) := join (a:=1) (n:=192) (m:=172) (z:=1012) (w:=(-3270)) s13003x0_1 s13003x1_2
private theorem p13003x0_1 : Sum (page 13003) 0 32 70887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13003x1_2 : Sum (page 13003) 32 32 (-57113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13003x2_3 : Sum (page 13003) 64 32 (-72919) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13003x1_3 : Sum (page 13003) 32 64 (-130032) := join (a:=32) (n:=32) (m:=32) (z:=(-57113)) (w:=(-72919)) p13003x1_2 p13003x2_3
private theorem p13003x0_3 : Sum (page 13003) 0 96 (-59145) := join (a:=0) (n:=32) (m:=64) (z:=70887) (w:=(-130032)) p13003x0_1 p13003x1_3
private theorem p13003x3_4 : Sum (page 13003) 96 32 51760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13003x4_5 : Sum (page 13003) 128 32 7739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13003x3_5 : Sum (page 13003) 96 64 59499 := join (a:=96) (n:=32) (m:=32) (z:=51760) (w:=7739) p13003x3_4 p13003x4_5
private theorem p13003x5_6 : Sum (page 13003) 160 32 2463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13003x6_7 : Sum (page 13003) 192 14 (-26766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13003x5_7 : Sum (page 13003) 160 46 (-24303) := join (a:=160) (n:=32) (m:=14) (z:=2463) (w:=(-26766)) p13003x5_6 p13003x6_7
private theorem p13003x3_7 : Sum (page 13003) 96 110 35196 := join (a:=96) (n:=64) (m:=46) (z:=59499) (w:=(-24303)) p13003x3_5 p13003x5_7
private theorem p13003x0_7 : Sum (page 13003) 0 206 (-23949) := join (a:=0) (n:=96) (m:=110) (z:=(-59145)) (w:=35196) p13003x0_3 p13003x3_7
private theorem r13003 : Mixed 13003 13004 := rect_one (certify (K:=364) (blocks:=206) (s:=(-2258)) (t:=(-23949)) (by decide +kernel) s13003x0_2 p13003x0_7 (by decide +kernel))
private theorem g13003 : Mixed 13004 13007 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s13007x0_1 : Sum (candidate 13007) 1 192 1116 := checked (by decide +kernel)
private theorem s13007x1_2 : Sum (candidate 13007) 193 172 (-3207) := checked (by decide +kernel)
private theorem s13007x0_2 : Sum (candidate 13007) 1 364 (-2091) := join (a:=1) (n:=192) (m:=172) (z:=1116) (w:=(-3207)) s13007x0_1 s13007x1_2
private theorem p13007x0_1 : Sum (page 13007) 0 32 70778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13007x1_2 : Sum (page 13007) 32 32 (-57033) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13007x2_3 : Sum (page 13007) 64 32 (-72941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13007x1_3 : Sum (page 13007) 32 64 (-129974) := join (a:=32) (n:=32) (m:=32) (z:=(-57033)) (w:=(-72941)) p13007x1_2 p13007x2_3
private theorem p13007x0_3 : Sum (page 13007) 0 96 (-59196) := join (a:=0) (n:=32) (m:=64) (z:=70778) (w:=(-129974)) p13007x0_1 p13007x1_3
private theorem p13007x3_4 : Sum (page 13007) 96 32 51669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13007x4_5 : Sum (page 13007) 128 32 7718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13007x3_5 : Sum (page 13007) 96 64 59387 := join (a:=96) (n:=32) (m:=32) (z:=51669) (w:=7718) p13007x3_4 p13007x4_5
private theorem p13007x5_6 : Sum (page 13007) 160 32 2449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13007x6_7 : Sum (page 13007) 192 14 (-26756) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13007x5_7 : Sum (page 13007) 160 46 (-24307) := join (a:=160) (n:=32) (m:=14) (z:=2449) (w:=(-26756)) p13007x5_6 p13007x6_7
private theorem p13007x3_7 : Sum (page 13007) 96 110 35080 := join (a:=96) (n:=64) (m:=46) (z:=59387) (w:=(-24307)) p13007x3_5 p13007x5_7
private theorem p13007x0_7 : Sum (page 13007) 0 206 (-24116) := join (a:=0) (n:=96) (m:=110) (z:=(-59196)) (w:=35080) p13007x0_3 p13007x3_7
private theorem r13007 : Mixed 13007 13008 := rect_one (certify (K:=364) (blocks:=206) (s:=(-2091)) (t:=(-24116)) (by decide +kernel) s13007x0_2 p13007x0_7 (by decide +kernel))
private theorem g13007 : Mixed 13008 13009 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s13009x0_1 : Sum (candidate 13009) 1 192 1167 := checked (by decide +kernel)
private theorem s13009x1_2 : Sum (candidate 13009) 193 172 (-3298) := checked (by decide +kernel)
private theorem s13009x0_2 : Sum (candidate 13009) 1 364 (-2131) := join (a:=1) (n:=192) (m:=172) (z:=1167) (w:=(-3298)) s13009x0_1 s13009x1_2
private theorem p13009x0_1 : Sum (page 13009) 0 32 70807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13009x1_2 : Sum (page 13009) 32 32 (-57093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13009x2_3 : Sum (page 13009) 64 32 (-72874) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13009x1_3 : Sum (page 13009) 32 64 (-129967) := join (a:=32) (n:=32) (m:=32) (z:=(-57093)) (w:=(-72874)) p13009x1_2 p13009x2_3
private theorem p13009x0_3 : Sum (page 13009) 0 96 (-59160) := join (a:=0) (n:=32) (m:=64) (z:=70807) (w:=(-129967)) p13009x0_1 p13009x1_3
private theorem p13009x3_4 : Sum (page 13009) 96 32 51699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13009x4_5 : Sum (page 13009) 128 32 7703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13009x3_5 : Sum (page 13009) 96 64 59402 := join (a:=96) (n:=32) (m:=32) (z:=51699) (w:=7703) p13009x3_4 p13009x4_5
private theorem p13009x5_6 : Sum (page 13009) 160 32 2448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13009x6_7 : Sum (page 13009) 192 14 (-26766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13009x5_7 : Sum (page 13009) 160 46 (-24318) := join (a:=160) (n:=32) (m:=14) (z:=2448) (w:=(-26766)) p13009x5_6 p13009x6_7
private theorem p13009x3_7 : Sum (page 13009) 96 110 35084 := join (a:=96) (n:=64) (m:=46) (z:=59402) (w:=(-24318)) p13009x3_5 p13009x5_7
private theorem p13009x0_7 : Sum (page 13009) 0 206 (-24076) := join (a:=0) (n:=96) (m:=110) (z:=(-59160)) (w:=35084) p13009x0_3 p13009x3_7
private theorem r13009 : Mixed 13009 13010 := rect_one (certify (K:=364) (blocks:=206) (s:=(-2131)) (t:=(-24076)) (by decide +kernel) s13009x0_2 p13009x0_7 (by decide +kernel))
private theorem g13009 : Mixed 13010 13033 := from_sparse (skip_interval (n:=23) (w:=0x20a602018100e020c88012020e8105e02018200a02038100602) (by decide +kernel))
private theorem s13033x0_1 : Sum (candidate 13033) 1 192 1229 := checked (by decide +kernel)
private theorem s13033x1_2 : Sum (candidate 13033) 193 171 (-3401) := checked (by decide +kernel)
private theorem s13033x0_2 : Sum (candidate 13033) 1 363 (-2172) := join (a:=1) (n:=192) (m:=171) (z:=1229) (w:=(-3401)) s13033x0_1 s13033x1_2
private theorem p13033x0_1 : Sum (page 13033) 0 32 70720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13033x1_2 : Sum (page 13033) 32 32 (-56952) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13033x2_3 : Sum (page 13033) 64 32 (-72645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13033x1_3 : Sum (page 13033) 32 64 (-129597) := join (a:=32) (n:=32) (m:=32) (z:=(-56952)) (w:=(-72645)) p13033x1_2 p13033x2_3
private theorem p13033x0_3 : Sum (page 13033) 0 96 (-58877) := join (a:=0) (n:=32) (m:=64) (z:=70720) (w:=(-129597)) p13033x0_1 p13033x1_3
private theorem p13033x3_4 : Sum (page 13033) 96 32 51546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13033x4_5 : Sum (page 13033) 128 32 7643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13033x3_5 : Sum (page 13033) 96 64 59189 := join (a:=96) (n:=32) (m:=32) (z:=51546) (w:=7643) p13033x3_4 p13033x4_5
private theorem p13033x5_6 : Sum (page 13033) 160 32 2428 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13033x6_7 : Sum (page 13033) 192 14 (-26703) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13033x5_7 : Sum (page 13033) 160 46 (-24275) := join (a:=160) (n:=32) (m:=14) (z:=2428) (w:=(-26703)) p13033x5_6 p13033x6_7
private theorem p13033x3_7 : Sum (page 13033) 96 110 34914 := join (a:=96) (n:=64) (m:=46) (z:=59189) (w:=(-24275)) p13033x3_5 p13033x5_7
private theorem p13033x0_7 : Sum (page 13033) 0 206 (-23963) := join (a:=0) (n:=96) (m:=110) (z:=(-58877)) (w:=34914) p13033x0_3 p13033x3_7
private theorem r13033 : Mixed 13033 13034 := rect_one (certify (K:=363) (blocks:=206) (s:=(-2172)) (t:=(-23963)) (by decide +kernel) s13033x0_2 p13033x0_7 (by decide +kernel))
private theorem g13033 : Mixed 13034 13037 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s13037x0_1 : Sum (candidate 13037) 1 192 1340 := checked (by decide +kernel)
private theorem s13037x1_2 : Sum (candidate 13037) 193 171 (-3438) := checked (by decide +kernel)
private theorem s13037x0_2 : Sum (candidate 13037) 1 363 (-2098) := join (a:=1) (n:=192) (m:=171) (z:=1340) (w:=(-3438)) s13037x0_1 s13037x1_2
private theorem p13037x0_1 : Sum (page 13037) 0 32 70655 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13037x1_2 : Sum (page 13037) 32 32 (-56953) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13037x2_3 : Sum (page 13037) 64 32 (-72707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13037x1_3 : Sum (page 13037) 32 64 (-129660) := join (a:=32) (n:=32) (m:=32) (z:=(-56953)) (w:=(-72707)) p13037x1_2 p13037x2_3
private theorem p13037x0_3 : Sum (page 13037) 0 96 (-59005) := join (a:=0) (n:=32) (m:=64) (z:=70655) (w:=(-129660)) p13037x0_1 p13037x1_3
private theorem p13037x3_4 : Sum (page 13037) 96 32 51619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13037x4_5 : Sum (page 13037) 128 32 7631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13037x3_5 : Sum (page 13037) 96 64 59250 := join (a:=96) (n:=32) (m:=32) (z:=51619) (w:=7631) p13037x3_4 p13037x4_5
private theorem p13037x5_6 : Sum (page 13037) 160 32 2435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13037x6_7 : Sum (page 13037) 192 14 (-26717) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13037x5_7 : Sum (page 13037) 160 46 (-24282) := join (a:=160) (n:=32) (m:=14) (z:=2435) (w:=(-26717)) p13037x5_6 p13037x6_7
private theorem p13037x3_7 : Sum (page 13037) 96 110 34968 := join (a:=96) (n:=64) (m:=46) (z:=59250) (w:=(-24282)) p13037x3_5 p13037x5_7
private theorem p13037x0_7 : Sum (page 13037) 0 206 (-24037) := join (a:=0) (n:=96) (m:=110) (z:=(-59005)) (w:=34968) p13037x0_3 p13037x3_7
private theorem r13037 : Mixed 13037 13038 := rect_one (certify (K:=363) (blocks:=206) (s:=(-2098)) (t:=(-24037)) (by decide +kernel) s13037x0_2 p13037x0_7 (by decide +kernel))
private theorem g13037 : Mixed 13038 13043 := from_sparse (skip_interval (n:=5) (w:=0x2288401a02) (by decide +kernel))
private theorem s13043x0_1 : Sum (candidate 13043) 1 192 1295 := checked (by decide +kernel)
private theorem s13043x1_2 : Sum (candidate 13043) 193 171 (-3320) := checked (by decide +kernel)
private theorem s13043x0_2 : Sum (candidate 13043) 1 363 (-2025) := join (a:=1) (n:=192) (m:=171) (z:=1295) (w:=(-3320)) s13043x0_1 s13043x1_2
private theorem p13043x0_1 : Sum (page 13043) 0 32 70627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13043x1_2 : Sum (page 13043) 32 32 (-56851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13043x2_3 : Sum (page 13043) 64 32 (-72748) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13043x1_3 : Sum (page 13043) 32 64 (-129599) := join (a:=32) (n:=32) (m:=32) (z:=(-56851)) (w:=(-72748)) p13043x1_2 p13043x2_3
private theorem p13043x0_3 : Sum (page 13043) 0 96 (-58972) := join (a:=0) (n:=32) (m:=64) (z:=70627) (w:=(-129599)) p13043x0_1 p13043x1_3
private theorem p13043x3_4 : Sum (page 13043) 96 32 51532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13043x4_5 : Sum (page 13043) 128 32 7572 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13043x3_5 : Sum (page 13043) 96 64 59104 := join (a:=96) (n:=32) (m:=32) (z:=51532) (w:=7572) p13043x3_4 p13043x4_5
private theorem p13043x5_6 : Sum (page 13043) 160 32 2454 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13043x6_7 : Sum (page 13043) 192 14 (-26696) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13043x5_7 : Sum (page 13043) 160 46 (-24242) := join (a:=160) (n:=32) (m:=14) (z:=2454) (w:=(-26696)) p13043x5_6 p13043x6_7
private theorem p13043x3_7 : Sum (page 13043) 96 110 34862 := join (a:=96) (n:=64) (m:=46) (z:=59104) (w:=(-24242)) p13043x3_5 p13043x5_7
private theorem p13043x0_7 : Sum (page 13043) 0 206 (-24110) := join (a:=0) (n:=96) (m:=110) (z:=(-58972)) (w:=34862) p13043x0_3 p13043x3_7
private theorem r13043 : Mixed 13043 13044 := rect_one (certify (K:=363) (blocks:=206) (s:=(-2025)) (t:=(-24110)) (by decide +kernel) s13043x0_2 p13043x0_7 (by decide +kernel))
private theorem g13043 : Mixed 13044 13049 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s13049x0_1 : Sum (candidate 13049) 1 192 1046 := checked (by decide +kernel)
private theorem s13049x1_2 : Sum (candidate 13049) 193 171 (-3365) := checked (by decide +kernel)
private theorem s13049x0_2 : Sum (candidate 13049) 1 363 (-2319) := join (a:=1) (n:=192) (m:=171) (z:=1046) (w:=(-3365)) s13049x0_1 s13049x1_2
private theorem p13049x0_1 : Sum (page 13049) 0 32 70569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13049x1_2 : Sum (page 13049) 32 32 (-56846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13049x2_3 : Sum (page 13049) 64 32 (-72563) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13049x1_3 : Sum (page 13049) 32 64 (-129409) := join (a:=32) (n:=32) (m:=32) (z:=(-56846)) (w:=(-72563)) p13049x1_2 p13049x2_3
private theorem p13049x0_3 : Sum (page 13049) 0 96 (-58840) := join (a:=0) (n:=32) (m:=64) (z:=70569) (w:=(-129409)) p13049x0_1 p13049x1_3
private theorem p13049x3_4 : Sum (page 13049) 96 32 51534 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13049x4_5 : Sum (page 13049) 128 32 7652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13049x3_5 : Sum (page 13049) 96 64 59186 := join (a:=96) (n:=32) (m:=32) (z:=51534) (w:=7652) p13049x3_4 p13049x4_5
private theorem p13049x5_6 : Sum (page 13049) 160 32 2513 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13049x6_7 : Sum (page 13049) 192 14 (-26675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13049x5_7 : Sum (page 13049) 160 46 (-24162) := join (a:=160) (n:=32) (m:=14) (z:=2513) (w:=(-26675)) p13049x5_6 p13049x6_7
private theorem p13049x3_7 : Sum (page 13049) 96 110 35024 := join (a:=96) (n:=64) (m:=46) (z:=59186) (w:=(-24162)) p13049x3_5 p13049x5_7
private theorem p13049x0_7 : Sum (page 13049) 0 206 (-23816) := join (a:=0) (n:=96) (m:=110) (z:=(-58840)) (w:=35024) p13049x0_3 p13049x3_7
private theorem r13049 : Mixed 13049 13050 := rect_one (certify (K:=363) (blocks:=206) (s:=(-2319)) (t:=(-23816)) (by decide +kernel) s13049x0_2 p13049x0_7 (by decide +kernel))
private theorem g13049 : Mixed 13050 13063 := from_sparse (skip_interval (n:=13) (w:=0x2128101202058cc0a02018103e02) (by decide +kernel))
private theorem s13063x0_1 : Sum (candidate 13063) 1 192 1079 := checked (by decide +kernel)
private theorem s13063x1_2 : Sum (candidate 13063) 193 170 (-3237) := checked (by decide +kernel)
private theorem s13063x0_2 : Sum (candidate 13063) 1 362 (-2158) := join (a:=1) (n:=192) (m:=170) (z:=1079) (w:=(-3237)) s13063x0_1 s13063x1_2
private theorem p13063x0_1 : Sum (page 13063) 0 32 70503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13063x1_2 : Sum (page 13063) 32 32 (-56823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13063x2_3 : Sum (page 13063) 64 32 (-72476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13063x1_3 : Sum (page 13063) 32 64 (-129299) := join (a:=32) (n:=32) (m:=32) (z:=(-56823)) (w:=(-72476)) p13063x1_2 p13063x2_3
private theorem p13063x0_3 : Sum (page 13063) 0 96 (-58796) := join (a:=0) (n:=32) (m:=64) (z:=70503) (w:=(-129299)) p13063x0_1 p13063x1_3
private theorem p13063x3_4 : Sum (page 13063) 96 32 51452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13063x4_5 : Sum (page 13063) 128 32 7659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13063x3_5 : Sum (page 13063) 96 64 59111 := join (a:=96) (n:=32) (m:=32) (z:=51452) (w:=7659) p13063x3_4 p13063x4_5
private theorem p13063x5_6 : Sum (page 13063) 160 32 2384 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13063x6_7 : Sum (page 13063) 192 14 (-26604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13063x5_7 : Sum (page 13063) 160 46 (-24220) := join (a:=160) (n:=32) (m:=14) (z:=2384) (w:=(-26604)) p13063x5_6 p13063x6_7
private theorem p13063x3_7 : Sum (page 13063) 96 110 34891 := join (a:=96) (n:=64) (m:=46) (z:=59111) (w:=(-24220)) p13063x3_5 p13063x5_7
private theorem p13063x0_7 : Sum (page 13063) 0 206 (-23905) := join (a:=0) (n:=96) (m:=110) (z:=(-58796)) (w:=34891) p13063x0_3 p13063x3_7
private theorem r13063 : Mixed 13063 13064 := rect_one (certify (K:=362) (blocks:=206) (s:=(-2158)) (t:=(-23905)) (by decide +kernel) s13063x0_2 p13063x0_7 (by decide +kernel))
private theorem g13063 : Mixed 13064 13093 := from_sparse (skip_interval (n:=29) (w:=0x40680806200b8080a0401808ce080580812040c8082210018080e04248080608) (by decide +kernel))
private theorem s13093x0_1 : Sum (candidate 13093) 1 192 1220 := checked (by decide +kernel)
private theorem s13093x1_2 : Sum (candidate 13093) 193 171 (-3412) := checked (by decide +kernel)
private theorem s13093x0_2 : Sum (candidate 13093) 1 363 (-2192) := join (a:=1) (n:=192) (m:=171) (z:=1220) (w:=(-3412)) s13093x0_1 s13093x1_2
private theorem p13093x0_1 : Sum (page 13093) 0 32 70318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13093x1_2 : Sum (page 13093) 32 32 (-56591) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13093x2_3 : Sum (page 13093) 64 32 (-72396) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13093x1_3 : Sum (page 13093) 32 64 (-128987) := join (a:=32) (n:=32) (m:=32) (z:=(-56591)) (w:=(-72396)) p13093x1_2 p13093x2_3
private theorem p13093x0_3 : Sum (page 13093) 0 96 (-58669) := join (a:=0) (n:=32) (m:=64) (z:=70318) (w:=(-128987)) p13093x0_1 p13093x1_3
private theorem p13093x3_4 : Sum (page 13093) 96 32 51330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13093x4_5 : Sum (page 13093) 128 32 7587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13093x3_5 : Sum (page 13093) 96 64 58917 := join (a:=96) (n:=32) (m:=32) (z:=51330) (w:=7587) p13093x3_4 p13093x4_5
private theorem p13093x5_6 : Sum (page 13093) 160 32 2367 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13093x6_7 : Sum (page 13093) 192 13 (-22202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13093x5_7 : Sum (page 13093) 160 45 (-19835) := join (a:=160) (n:=32) (m:=13) (z:=2367) (w:=(-22202)) p13093x5_6 p13093x6_7
private theorem p13093x3_7 : Sum (page 13093) 96 109 39082 := join (a:=96) (n:=64) (m:=45) (z:=58917) (w:=(-19835)) p13093x3_5 p13093x5_7
private theorem p13093x0_7 : Sum (page 13093) 0 205 (-19587) := join (a:=0) (n:=96) (m:=109) (z:=(-58669)) (w:=39082) p13093x0_3 p13093x3_7
private theorem r13093 : Mixed 13093 13094 := rect_one (certify (K:=363) (blocks:=205) (s:=(-2192)) (t:=(-19587)) (by decide +kernel) s13093x0_2 p13093x0_7 (by decide +kernel))
private theorem g13093 : Mixed 13094 13099 := from_sparse (skip_interval (n:=5) (w:=0x2038203602) (by decide +kernel))
private theorem s13099x0_1 : Sum (candidate 13099) 1 192 1163 := checked (by decide +kernel)
private theorem s13099x1_2 : Sum (candidate 13099) 193 171 (-3326) := checked (by decide +kernel)
private theorem s13099x0_2 : Sum (candidate 13099) 1 363 (-2163) := join (a:=1) (n:=192) (m:=171) (z:=1163) (w:=(-3326)) s13099x0_1 s13099x1_2
private theorem p13099x0_1 : Sum (page 13099) 0 32 70298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13099x1_2 : Sum (page 13099) 32 32 (-56640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13099x2_3 : Sum (page 13099) 64 32 (-72424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13099x1_3 : Sum (page 13099) 32 64 (-129064) := join (a:=32) (n:=32) (m:=32) (z:=(-56640)) (w:=(-72424)) p13099x1_2 p13099x2_3
private theorem p13099x0_3 : Sum (page 13099) 0 96 (-58766) := join (a:=0) (n:=32) (m:=64) (z:=70298) (w:=(-129064)) p13099x0_1 p13099x1_3
private theorem p13099x3_4 : Sum (page 13099) 96 32 51266 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13099x4_5 : Sum (page 13099) 128 32 7676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13099x3_5 : Sum (page 13099) 96 64 58942 := join (a:=96) (n:=32) (m:=32) (z:=51266) (w:=7676) p13099x3_4 p13099x4_5
private theorem p13099x5_6 : Sum (page 13099) 160 32 2387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13099x6_7 : Sum (page 13099) 192 13 (-22179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13099x5_7 : Sum (page 13099) 160 45 (-19792) := join (a:=160) (n:=32) (m:=13) (z:=2387) (w:=(-22179)) p13099x5_6 p13099x6_7
private theorem p13099x3_7 : Sum (page 13099) 96 109 39150 := join (a:=96) (n:=64) (m:=45) (z:=58942) (w:=(-19792)) p13099x3_5 p13099x5_7
private theorem p13099x0_7 : Sum (page 13099) 0 205 (-19616) := join (a:=0) (n:=96) (m:=109) (z:=(-58766)) (w:=39150) p13099x0_3 p13099x3_7
private theorem r13099 : Mixed 13099 13100 := rect_one (certify (K:=363) (blocks:=205) (s:=(-2163)) (t:=(-19616)) (by decide +kernel) s13099x0_2 p13099x0_7 (by decide +kernel))
private theorem g13099 : Mixed 13100 13103 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s13103x0_1 : Sum (candidate 13103) 1 192 1121 := checked (by decide +kernel)
private theorem s13103x1_2 : Sum (candidate 13103) 193 171 (-3340) := checked (by decide +kernel)
private theorem s13103x0_2 : Sum (candidate 13103) 1 363 (-2219) := join (a:=1) (n:=192) (m:=171) (z:=1121) (w:=(-3340)) s13103x0_1 s13103x1_2
private theorem p13103x0_1 : Sum (page 13103) 0 32 70283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13103x1_2 : Sum (page 13103) 32 32 (-56666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13103x2_3 : Sum (page 13103) 64 32 (-72388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13103x1_3 : Sum (page 13103) 32 64 (-129054) := join (a:=32) (n:=32) (m:=32) (z:=(-56666)) (w:=(-72388)) p13103x1_2 p13103x2_3
private theorem p13103x0_3 : Sum (page 13103) 0 96 (-58771) := join (a:=0) (n:=32) (m:=64) (z:=70283) (w:=(-129054)) p13103x0_1 p13103x1_3
private theorem p13103x3_4 : Sum (page 13103) 96 32 51329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13103x4_5 : Sum (page 13103) 128 32 7640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13103x3_5 : Sum (page 13103) 96 64 58969 := join (a:=96) (n:=32) (m:=32) (z:=51329) (w:=7640) p13103x3_4 p13103x4_5
private theorem p13103x5_6 : Sum (page 13103) 160 32 2445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13103x6_7 : Sum (page 13103) 192 13 (-22203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13103x5_7 : Sum (page 13103) 160 45 (-19758) := join (a:=160) (n:=32) (m:=13) (z:=2445) (w:=(-22203)) p13103x5_6 p13103x6_7
private theorem p13103x3_7 : Sum (page 13103) 96 109 39211 := join (a:=96) (n:=64) (m:=45) (z:=58969) (w:=(-19758)) p13103x3_5 p13103x5_7
private theorem p13103x0_7 : Sum (page 13103) 0 205 (-19560) := join (a:=0) (n:=96) (m:=109) (z:=(-58771)) (w:=39211) p13103x0_3 p13103x3_7
private theorem r13103 : Mixed 13103 13104 := rect_one (certify (K:=363) (blocks:=205) (s:=(-2219)) (t:=(-19560)) (by decide +kernel) s13103x0_2 p13103x0_7 (by decide +kernel))
private theorem g13103 : Mixed 13104 13109 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s13109x0_1 : Sum (candidate 13109) 1 192 1032 := checked (by decide +kernel)
private theorem s13109x1_2 : Sum (candidate 13109) 193 171 (-3381) := checked (by decide +kernel)
private theorem s13109x0_2 : Sum (candidate 13109) 1 363 (-2349) := join (a:=1) (n:=192) (m:=171) (z:=1032) (w:=(-3381)) s13109x0_1 s13109x1_2
private theorem p13109x0_1 : Sum (page 13109) 0 32 70242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13109x1_2 : Sum (page 13109) 32 32 (-56636) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13109x2_3 : Sum (page 13109) 64 32 (-72209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13109x1_3 : Sum (page 13109) 32 64 (-128845) := join (a:=32) (n:=32) (m:=32) (z:=(-56636)) (w:=(-72209)) p13109x1_2 p13109x2_3
private theorem p13109x0_3 : Sum (page 13109) 0 96 (-58603) := join (a:=0) (n:=32) (m:=64) (z:=70242) (w:=(-128845)) p13109x0_1 p13109x1_3
private theorem p13109x3_4 : Sum (page 13109) 96 32 51310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13109x4_5 : Sum (page 13109) 128 32 7570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13109x3_5 : Sum (page 13109) 96 64 58880 := join (a:=96) (n:=32) (m:=32) (z:=51310) (w:=7570) p13109x3_4 p13109x4_5
private theorem p13109x5_6 : Sum (page 13109) 160 32 2479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13109x6_7 : Sum (page 13109) 192 13 (-22186) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13109x5_7 : Sum (page 13109) 160 45 (-19707) := join (a:=160) (n:=32) (m:=13) (z:=2479) (w:=(-22186)) p13109x5_6 p13109x6_7
private theorem p13109x3_7 : Sum (page 13109) 96 109 39173 := join (a:=96) (n:=64) (m:=45) (z:=58880) (w:=(-19707)) p13109x3_5 p13109x5_7
private theorem p13109x0_7 : Sum (page 13109) 0 205 (-19430) := join (a:=0) (n:=96) (m:=109) (z:=(-58603)) (w:=39173) p13109x0_3 p13109x3_7
private theorem r13109 : Mixed 13109 13110 := rect_one (certify (K:=363) (blocks:=205) (s:=(-2349)) (t:=(-19430)) (by decide +kernel) s13109x0_2 p13109x0_7 (by decide +kernel))
private theorem g13109 : Mixed 13110 13121 := from_sparse (skip_interval (n:=11) (w:=0x1000602068100a02048200e02) (by decide +kernel))
private theorem s13121x0_1 : Sum (candidate 13121) 1 192 1025 := checked (by decide +kernel)
private theorem s13121x1_2 : Sum (candidate 13121) 193 171 (-3357) := checked (by decide +kernel)
private theorem s13121x0_2 : Sum (candidate 13121) 1 363 (-2332) := join (a:=1) (n:=192) (m:=171) (z:=1025) (w:=(-3357)) s13121x0_1 s13121x1_2
private theorem p13121x0_1 : Sum (page 13121) 0 32 70165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13121x1_2 : Sum (page 13121) 32 32 (-56466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13121x2_3 : Sum (page 13121) 64 32 (-72282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13121x1_3 : Sum (page 13121) 32 64 (-128748) := join (a:=32) (n:=32) (m:=32) (z:=(-56466)) (w:=(-72282)) p13121x1_2 p13121x2_3
private theorem p13121x0_3 : Sum (page 13121) 0 96 (-58583) := join (a:=0) (n:=32) (m:=64) (z:=70165) (w:=(-128748)) p13121x0_1 p13121x1_3
private theorem p13121x3_4 : Sum (page 13121) 96 32 51222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13121x4_5 : Sum (page 13121) 128 32 7558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13121x3_5 : Sum (page 13121) 96 64 58780 := join (a:=96) (n:=32) (m:=32) (z:=51222) (w:=7558) p13121x3_4 p13121x4_5
private theorem p13121x5_6 : Sum (page 13121) 160 32 2531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13121x6_7 : Sum (page 13121) 192 13 (-22175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13121x5_7 : Sum (page 13121) 160 45 (-19644) := join (a:=160) (n:=32) (m:=13) (z:=2531) (w:=(-22175)) p13121x5_6 p13121x6_7
private theorem p13121x3_7 : Sum (page 13121) 96 109 39136 := join (a:=96) (n:=64) (m:=45) (z:=58780) (w:=(-19644)) p13121x3_5 p13121x5_7
private theorem p13121x0_7 : Sum (page 13121) 0 205 (-19447) := join (a:=0) (n:=96) (m:=109) (z:=(-58583)) (w:=39136) p13121x0_3 p13121x3_7
private theorem r13121 : Mixed 13121 13122 := rect_one (certify (K:=363) (blocks:=205) (s:=(-2332)) (t:=(-19447)) (by decide +kernel) s13121x0_2 p13121x0_7 (by decide +kernel))
private theorem g13121 : Mixed 13122 13127 := from_sparse (skip_interval (n:=5) (w:=0x2018101602) (by decide +kernel))
private theorem s13127x0_1 : Sum (candidate 13127) 1 192 1085 := checked (by decide +kernel)
private theorem s13127x1_2 : Sum (candidate 13127) 193 170 (-3394) := checked (by decide +kernel)
private theorem s13127x0_2 : Sum (candidate 13127) 1 362 (-2309) := join (a:=1) (n:=192) (m:=170) (z:=1085) (w:=(-3394)) s13127x0_1 s13127x1_2
private theorem p13127x0_1 : Sum (page 13127) 0 32 70118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13127x1_2 : Sum (page 13127) 32 32 (-56527) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13127x2_3 : Sum (page 13127) 64 32 (-72119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13127x1_3 : Sum (page 13127) 32 64 (-128646) := join (a:=32) (n:=32) (m:=32) (z:=(-56527)) (w:=(-72119)) p13127x1_2 p13127x2_3
private theorem p13127x0_3 : Sum (page 13127) 0 96 (-58528) := join (a:=0) (n:=32) (m:=64) (z:=70118) (w:=(-128646)) p13127x0_1 p13127x1_3
private theorem p13127x3_4 : Sum (page 13127) 96 32 51265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13127x4_5 : Sum (page 13127) 128 32 7643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13127x3_5 : Sum (page 13127) 96 64 58908 := join (a:=96) (n:=32) (m:=32) (z:=51265) (w:=7643) p13127x3_4 p13127x4_5
private theorem p13127x5_6 : Sum (page 13127) 160 32 2368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13127x6_7 : Sum (page 13127) 192 13 (-22158) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13127x5_7 : Sum (page 13127) 160 45 (-19790) := join (a:=160) (n:=32) (m:=13) (z:=2368) (w:=(-22158)) p13127x5_6 p13127x6_7
private theorem p13127x3_7 : Sum (page 13127) 96 109 39118 := join (a:=96) (n:=64) (m:=45) (z:=58908) (w:=(-19790)) p13127x3_5 p13127x5_7
private theorem p13127x0_7 : Sum (page 13127) 0 205 (-19410) := join (a:=0) (n:=96) (m:=109) (z:=(-58528)) (w:=39118) p13127x0_3 p13127x3_7
private theorem r13127 : Mixed 13127 13128 := rect_one (certify (K:=362) (blocks:=205) (s:=(-2309)) (t:=(-19410)) (by decide +kernel) s13127x0_2 p13127x0_7 (by decide +kernel))
private theorem g13127 : Mixed 13128 13147 := from_sparse (skip_interval (n:=19) (w:=0x80a08018082204038080610028082e04048082608) (by decide +kernel))
private theorem s13147x0_1 : Sum (candidate 13147) 1 192 999 := checked (by decide +kernel)
private theorem s13147x1_2 : Sum (candidate 13147) 193 170 (-3430) := checked (by decide +kernel)
private theorem s13147x0_2 : Sum (candidate 13147) 1 362 (-2431) := join (a:=1) (n:=192) (m:=170) (z:=999) (w:=(-3430)) s13147x0_1 s13147x1_2
private theorem p13147x0_1 : Sum (page 13147) 0 32 70066 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13147x1_2 : Sum (page 13147) 32 32 (-56395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13147x2_3 : Sum (page 13147) 64 32 (-72122) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13147x1_3 : Sum (page 13147) 32 64 (-128517) := join (a:=32) (n:=32) (m:=32) (z:=(-56395)) (w:=(-72122)) p13147x1_2 p13147x2_3
private theorem p13147x0_3 : Sum (page 13147) 0 96 (-58451) := join (a:=0) (n:=32) (m:=64) (z:=70066) (w:=(-128517)) p13147x0_1 p13147x1_3
private theorem p13147x3_4 : Sum (page 13147) 96 32 51160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13147x4_5 : Sum (page 13147) 128 32 7568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13147x3_5 : Sum (page 13147) 96 64 58728 := join (a:=96) (n:=32) (m:=32) (z:=51160) (w:=7568) p13147x3_4 p13147x4_5
private theorem p13147x5_6 : Sum (page 13147) 160 32 2548 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13147x6_7 : Sum (page 13147) 192 13 (-22113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13147x5_7 : Sum (page 13147) 160 45 (-19565) := join (a:=160) (n:=32) (m:=13) (z:=2548) (w:=(-22113)) p13147x5_6 p13147x6_7
private theorem p13147x3_7 : Sum (page 13147) 96 109 39163 := join (a:=96) (n:=64) (m:=45) (z:=58728) (w:=(-19565)) p13147x3_5 p13147x5_7
private theorem p13147x0_7 : Sum (page 13147) 0 205 (-19288) := join (a:=0) (n:=96) (m:=109) (z:=(-58451)) (w:=39163) p13147x0_3 p13147x3_7
private theorem r13147 : Mixed 13147 13148 := rect_one (certify (K:=362) (blocks:=205) (s:=(-2431)) (t:=(-19288)) (by decide +kernel) s13147x0_2 p13147x0_7 (by decide +kernel))
private theorem g13147 : Mixed 13148 13151 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s13151x0_1 : Sum (candidate 13151) 1 192 984 := checked (by decide +kernel)
private theorem s13151x1_2 : Sum (candidate 13151) 193 170 (-3349) := checked (by decide +kernel)
private theorem s13151x0_2 : Sum (candidate 13151) 1 362 (-2365) := join (a:=1) (n:=192) (m:=170) (z:=984) (w:=(-3349)) s13151x0_1 s13151x1_2
private theorem p13151x0_1 : Sum (page 13151) 0 32 70034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13151x1_2 : Sum (page 13151) 32 32 (-56462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13151x2_3 : Sum (page 13151) 64 32 (-72055) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13151x1_3 : Sum (page 13151) 32 64 (-128517) := join (a:=32) (n:=32) (m:=32) (z:=(-56462)) (w:=(-72055)) p13151x1_2 p13151x2_3
private theorem p13151x0_3 : Sum (page 13151) 0 96 (-58483) := join (a:=0) (n:=32) (m:=64) (z:=70034) (w:=(-128517)) p13151x0_1 p13151x1_3
private theorem p13151x3_4 : Sum (page 13151) 96 32 51107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13151x4_5 : Sum (page 13151) 128 32 7615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13151x3_5 : Sum (page 13151) 96 64 58722 := join (a:=96) (n:=32) (m:=32) (z:=51107) (w:=7615) p13151x3_4 p13151x4_5
private theorem p13151x5_6 : Sum (page 13151) 160 32 2537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13151x6_7 : Sum (page 13151) 192 13 (-22130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13151x5_7 : Sum (page 13151) 160 45 (-19593) := join (a:=160) (n:=32) (m:=13) (z:=2537) (w:=(-22130)) p13151x5_6 p13151x6_7
private theorem p13151x3_7 : Sum (page 13151) 96 109 39129 := join (a:=96) (n:=64) (m:=45) (z:=58722) (w:=(-19593)) p13151x3_5 p13151x5_7
private theorem p13151x0_7 : Sum (page 13151) 0 205 (-19354) := join (a:=0) (n:=96) (m:=109) (z:=(-58483)) (w:=39129) p13151x0_3 p13151x3_7
private theorem r13151 : Mixed 13151 13152 := rect_one (certify (K:=362) (blocks:=205) (s:=(-2365)) (t:=(-19354)) (by decide +kernel) s13151x0_2 p13151x0_7 (by decide +kernel))
private theorem g13151 : Mixed 13152 13159 := from_sparse (skip_interval (n:=7) (w:=0x87604018080e20) (by decide +kernel))
private theorem s13159x0_1 : Sum (candidate 13159) 1 192 1031 := checked (by decide +kernel)
private theorem s13159x1_2 : Sum (candidate 13159) 193 170 (-3319) := checked (by decide +kernel)
private theorem s13159x0_2 : Sum (candidate 13159) 1 362 (-2288) := join (a:=1) (n:=192) (m:=170) (z:=1031) (w:=(-3319)) s13159x0_1 s13159x1_2
private theorem p13159x0_1 : Sum (page 13159) 0 32 70005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13159x1_2 : Sum (page 13159) 32 32 (-56389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13159x2_3 : Sum (page 13159) 64 32 (-72039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13159x1_3 : Sum (page 13159) 32 64 (-128428) := join (a:=32) (n:=32) (m:=32) (z:=(-56389)) (w:=(-72039)) p13159x1_2 p13159x2_3
private theorem p13159x0_3 : Sum (page 13159) 0 96 (-58423) := join (a:=0) (n:=32) (m:=64) (z:=70005) (w:=(-128428)) p13159x0_1 p13159x1_3
private theorem p13159x3_4 : Sum (page 13159) 96 32 51079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13159x4_5 : Sum (page 13159) 128 32 7591 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13159x3_5 : Sum (page 13159) 96 64 58670 := join (a:=96) (n:=32) (m:=32) (z:=51079) (w:=7591) p13159x3_4 p13159x4_5
private theorem p13159x5_6 : Sum (page 13159) 160 32 2414 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13159x6_7 : Sum (page 13159) 192 13 (-22092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13159x5_7 : Sum (page 13159) 160 45 (-19678) := join (a:=160) (n:=32) (m:=13) (z:=2414) (w:=(-22092)) p13159x5_6 p13159x6_7
private theorem p13159x3_7 : Sum (page 13159) 96 109 38992 := join (a:=96) (n:=64) (m:=45) (z:=58670) (w:=(-19678)) p13159x3_5 p13159x5_7
private theorem p13159x0_7 : Sum (page 13159) 0 205 (-19431) := join (a:=0) (n:=96) (m:=109) (z:=(-58423)) (w:=38992) p13159x0_3 p13159x3_7
private theorem r13159 : Mixed 13159 13160 := rect_one (certify (K:=362) (blocks:=205) (s:=(-2288)) (t:=(-19431)) (by decide +kernel) s13159x0_2 p13159x0_7 (by decide +kernel))
private theorem g13159 : Mixed 13160 13163 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s13163x0_1 : Sum (candidate 13163) 1 192 1099 := checked (by decide +kernel)
private theorem s13163x1_2 : Sum (candidate 13163) 193 169 (-3267) := checked (by decide +kernel)
private theorem s13163x0_2 : Sum (candidate 13163) 1 361 (-2168) := join (a:=1) (n:=192) (m:=169) (z:=1099) (w:=(-3267)) s13163x0_1 s13163x1_2
private theorem p13163x0_1 : Sum (page 13163) 0 32 69993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13163x1_2 : Sum (page 13163) 32 32 (-56361) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13163x2_3 : Sum (page 13163) 64 32 (-71974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13163x1_3 : Sum (page 13163) 32 64 (-128335) := join (a:=32) (n:=32) (m:=32) (z:=(-56361)) (w:=(-71974)) p13163x1_2 p13163x2_3
private theorem p13163x0_3 : Sum (page 13163) 0 96 (-58342) := join (a:=0) (n:=32) (m:=64) (z:=69993) (w:=(-128335)) p13163x0_1 p13163x1_3
private theorem p13163x3_4 : Sum (page 13163) 96 32 51055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13163x4_5 : Sum (page 13163) 128 32 7484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13163x3_5 : Sum (page 13163) 96 64 58539 := join (a:=96) (n:=32) (m:=32) (z:=51055) (w:=7484) p13163x3_4 p13163x4_5
private theorem p13163x5_6 : Sum (page 13163) 160 32 2408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13163x6_7 : Sum (page 13163) 192 13 (-22096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13163x5_7 : Sum (page 13163) 160 45 (-19688) := join (a:=160) (n:=32) (m:=13) (z:=2408) (w:=(-22096)) p13163x5_6 p13163x6_7
private theorem p13163x3_7 : Sum (page 13163) 96 109 38851 := join (a:=96) (n:=64) (m:=45) (z:=58539) (w:=(-19688)) p13163x3_5 p13163x5_7
private theorem p13163x0_7 : Sum (page 13163) 0 205 (-19491) := join (a:=0) (n:=96) (m:=109) (z:=(-58342)) (w:=38851) p13163x0_3 p13163x3_7
private theorem r13163 : Mixed 13163 13164 := rect_one (certify (K:=361) (blocks:=205) (s:=(-2168)) (t:=(-19491)) (by decide +kernel) s13163x0_2 p13163x0_7 (by decide +kernel))
private theorem g13163 : Mixed 13164 13171 := from_sparse (skip_interval (n:=7) (w:=0x81a10048080a04) (by decide +kernel))
private theorem s13171x0_1 : Sum (candidate 13171) 1 192 1085 := checked (by decide +kernel)
private theorem s13171x1_2 : Sum (candidate 13171) 193 169 (-3416) := checked (by decide +kernel)
private theorem s13171x0_2 : Sum (candidate 13171) 1 361 (-2331) := join (a:=1) (n:=192) (m:=169) (z:=1085) (w:=(-3416)) s13171x0_1 s13171x1_2
private theorem p13171x0_1 : Sum (page 13171) 0 32 69943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13171x1_2 : Sum (page 13171) 32 32 (-56290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13171x2_3 : Sum (page 13171) 64 32 (-71958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13171x1_3 : Sum (page 13171) 32 64 (-128248) := join (a:=32) (n:=32) (m:=32) (z:=(-56290)) (w:=(-71958)) p13171x1_2 p13171x2_3
private theorem p13171x0_3 : Sum (page 13171) 0 96 (-58305) := join (a:=0) (n:=32) (m:=64) (z:=69943) (w:=(-128248)) p13171x0_1 p13171x1_3
private theorem p13171x3_4 : Sum (page 13171) 96 32 51050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13171x4_5 : Sum (page 13171) 128 32 7570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13171x3_5 : Sum (page 13171) 96 64 58620 := join (a:=96) (n:=32) (m:=32) (z:=51050) (w:=7570) p13171x3_4 p13171x4_5
private theorem p13171x5_6 : Sum (page 13171) 160 32 2400 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13171x6_7 : Sum (page 13171) 192 13 (-22043) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13171x5_7 : Sum (page 13171) 160 45 (-19643) := join (a:=160) (n:=32) (m:=13) (z:=2400) (w:=(-22043)) p13171x5_6 p13171x6_7
private theorem p13171x3_7 : Sum (page 13171) 96 109 38977 := join (a:=96) (n:=64) (m:=45) (z:=58620) (w:=(-19643)) p13171x3_5 p13171x5_7
private theorem p13171x0_7 : Sum (page 13171) 0 205 (-19328) := join (a:=0) (n:=96) (m:=109) (z:=(-58305)) (w:=38977) p13171x0_3 p13171x3_7
private theorem r13171 : Mixed 13171 13172 := rect_one (certify (K:=361) (blocks:=205) (s:=(-2331)) (t:=(-19328)) (by decide +kernel) s13171x0_2 p13171x0_7 (by decide +kernel))
private theorem g13171 : Mixed 13172 13177 := from_sparse (skip_interval (n:=5) (w:=0x80c8080604) (by decide +kernel))
private theorem s13177x0_1 : Sum (candidate 13177) 1 192 983 := checked (by decide +kernel)
private theorem s13177x1_2 : Sum (candidate 13177) 193 169 (-3410) := checked (by decide +kernel)
private theorem s13177x0_2 : Sum (candidate 13177) 1 361 (-2427) := join (a:=1) (n:=192) (m:=169) (z:=983) (w:=(-3410)) s13177x0_1 s13177x1_2
private theorem p13177x0_1 : Sum (page 13177) 0 32 69911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13177x1_2 : Sum (page 13177) 32 32 (-56350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13177x2_3 : Sum (page 13177) 64 32 (-71922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13177x1_3 : Sum (page 13177) 32 64 (-128272) := join (a:=32) (n:=32) (m:=32) (z:=(-56350)) (w:=(-71922)) p13177x1_2 p13177x2_3
private theorem p13177x0_3 : Sum (page 13177) 0 96 (-58361) := join (a:=0) (n:=32) (m:=64) (z:=69911) (w:=(-128272)) p13177x0_1 p13177x1_3
private theorem p13177x3_4 : Sum (page 13177) 96 32 51080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13177x4_5 : Sum (page 13177) 128 32 7596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13177x3_5 : Sum (page 13177) 96 64 58676 := join (a:=96) (n:=32) (m:=32) (z:=51080) (w:=7596) p13177x3_4 p13177x4_5
private theorem p13177x5_6 : Sum (page 13177) 160 32 2545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13177x6_7 : Sum (page 13177) 192 13 (-22092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13177x5_7 : Sum (page 13177) 160 45 (-19547) := join (a:=160) (n:=32) (m:=13) (z:=2545) (w:=(-22092)) p13177x5_6 p13177x6_7
private theorem p13177x3_7 : Sum (page 13177) 96 109 39129 := join (a:=96) (n:=64) (m:=45) (z:=58676) (w:=(-19547)) p13177x3_5 p13177x5_7
private theorem p13177x0_7 : Sum (page 13177) 0 205 (-19232) := join (a:=0) (n:=96) (m:=109) (z:=(-58361)) (w:=39129) p13177x0_3 p13177x3_7
private theorem r13177 : Mixed 13177 13178 := rect_one (certify (K:=361) (blocks:=205) (s:=(-2427)) (t:=(-19232)) (by decide +kernel) s13177x0_2 p13177x0_7 (by decide +kernel))
private theorem g13177 : Mixed 13178 13183 := from_sparse (skip_interval (n:=5) (w:=0x2188100602) (by decide +kernel))
private theorem s13183x0_1 : Sum (candidate 13183) 1 192 1033 := checked (by decide +kernel)
private theorem s13183x1_2 : Sum (candidate 13183) 193 169 (-3357) := checked (by decide +kernel)
private theorem s13183x0_2 : Sum (candidate 13183) 1 361 (-2324) := join (a:=1) (n:=192) (m:=169) (z:=1033) (w:=(-3357)) s13183x0_1 s13183x1_2
private theorem p13183x0_1 : Sum (page 13183) 0 32 69877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13183x1_2 : Sum (page 13183) 32 32 (-56312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13183x2_3 : Sum (page 13183) 64 32 (-71934) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13183x1_3 : Sum (page 13183) 32 64 (-128246) := join (a:=32) (n:=32) (m:=32) (z:=(-56312)) (w:=(-71934)) p13183x1_2 p13183x2_3
private theorem p13183x0_3 : Sum (page 13183) 0 96 (-58369) := join (a:=0) (n:=32) (m:=64) (z:=69877) (w:=(-128246)) p13183x0_1 p13183x1_3
private theorem p13183x3_4 : Sum (page 13183) 96 32 51015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13183x4_5 : Sum (page 13183) 128 32 7600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13183x3_5 : Sum (page 13183) 96 64 58615 := join (a:=96) (n:=32) (m:=32) (z:=51015) (w:=7600) p13183x3_4 p13183x4_5
private theorem p13183x5_6 : Sum (page 13183) 160 32 2481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13183x6_7 : Sum (page 13183) 192 13 (-22062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13183x5_7 : Sum (page 13183) 160 45 (-19581) := join (a:=160) (n:=32) (m:=13) (z:=2481) (w:=(-22062)) p13183x5_6 p13183x6_7
private theorem p13183x3_7 : Sum (page 13183) 96 109 39034 := join (a:=96) (n:=64) (m:=45) (z:=58615) (w:=(-19581)) p13183x3_5 p13183x5_7
private theorem p13183x0_7 : Sum (page 13183) 0 205 (-19335) := join (a:=0) (n:=96) (m:=109) (z:=(-58369)) (w:=39034) p13183x0_3 p13183x3_7
private theorem r13183 : Mixed 13183 13184 := rect_one (certify (K:=361) (blocks:=205) (s:=(-2324)) (t:=(-19335)) (by decide +kernel) s13183x0_2 p13183x0_7 (by decide +kernel))
private theorem g13183 : Mixed 13184 13187 := from_sparse (skip_interval (n:=3) (w:=0x81267) (by decide +kernel))
private theorem s13187x0_1 : Sum (candidate 13187) 1 192 1075 := checked (by decide +kernel)
private theorem s13187x1_2 : Sum (candidate 13187) 193 169 (-3273) := checked (by decide +kernel)
private theorem s13187x0_2 : Sum (candidate 13187) 1 361 (-2198) := join (a:=1) (n:=192) (m:=169) (z:=1075) (w:=(-3273)) s13187x0_1 s13187x1_2
private theorem p13187x0_1 : Sum (page 13187) 0 32 69863 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13187x1_2 : Sum (page 13187) 32 32 (-56307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13187x2_3 : Sum (page 13187) 64 32 (-71879) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13187x1_3 : Sum (page 13187) 32 64 (-128186) := join (a:=32) (n:=32) (m:=32) (z:=(-56307)) (w:=(-71879)) p13187x1_2 p13187x2_3
private theorem p13187x0_3 : Sum (page 13187) 0 96 (-58323) := join (a:=0) (n:=32) (m:=64) (z:=69863) (w:=(-128186)) p13187x0_1 p13187x1_3
private theorem p13187x3_4 : Sum (page 13187) 96 32 50962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13187x4_5 : Sum (page 13187) 128 32 7529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13187x3_5 : Sum (page 13187) 96 64 58491 := join (a:=96) (n:=32) (m:=32) (z:=50962) (w:=7529) p13187x3_4 p13187x4_5
private theorem p13187x5_6 : Sum (page 13187) 160 32 2455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13187x6_7 : Sum (page 13187) 192 13 (-22084) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13187x5_7 : Sum (page 13187) 160 45 (-19629) := join (a:=160) (n:=32) (m:=13) (z:=2455) (w:=(-22084)) p13187x5_6 p13187x6_7
private theorem p13187x3_7 : Sum (page 13187) 96 109 38862 := join (a:=96) (n:=64) (m:=45) (z:=58491) (w:=(-19629)) p13187x3_5 p13187x5_7
private theorem p13187x0_7 : Sum (page 13187) 0 205 (-19461) := join (a:=0) (n:=96) (m:=109) (z:=(-58323)) (w:=38862) p13187x0_3 p13187x3_7
private theorem r13187 : Mixed 13187 13188 := rect_one (certify (K:=361) (blocks:=205) (s:=(-2198)) (t:=(-19461)) (by decide +kernel) s13187x0_2 p13187x0_7 (by decide +kernel))
private theorem g13187 : Mixed 13188 13217 := from_sparse (skip_interval (n:=29) (w:=0x20018089204058080608178080a04288085610218080604028089e0801808da04) (by decide +kernel))
private theorem s13217x0_1 : Sum (candidate 13217) 1 192 1105 := checked (by decide +kernel)
private theorem s13217x1_2 : Sum (candidate 13217) 193 170 (-3627) := checked (by decide +kernel)
private theorem s13217x0_2 : Sum (candidate 13217) 1 362 (-2522) := join (a:=1) (n:=192) (m:=170) (z:=1105) (w:=(-3627)) s13217x0_1 s13217x1_2
private theorem p13217x0_1 : Sum (page 13217) 0 32 69687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13217x1_2 : Sum (page 13217) 32 32 (-56146) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13217x2_3 : Sum (page 13217) 64 32 (-71727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13217x1_3 : Sum (page 13217) 32 64 (-127873) := join (a:=32) (n:=32) (m:=32) (z:=(-56146)) (w:=(-71727)) p13217x1_2 p13217x2_3
private theorem p13217x0_3 : Sum (page 13217) 0 96 (-58186) := join (a:=0) (n:=32) (m:=64) (z:=69687) (w:=(-127873)) p13217x0_1 p13217x1_3
private theorem p13217x3_4 : Sum (page 13217) 96 32 50932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13217x4_5 : Sum (page 13217) 128 32 7544 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13217x3_5 : Sum (page 13217) 96 64 58476 := join (a:=96) (n:=32) (m:=32) (z:=50932) (w:=7544) p13217x3_4 p13217x4_5
private theorem p13217x5_6 : Sum (page 13217) 160 32 2477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13217x6_7 : Sum (page 13217) 192 12 (-25222) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13217x5_7 : Sum (page 13217) 160 44 (-22745) := join (a:=160) (n:=32) (m:=12) (z:=2477) (w:=(-25222)) p13217x5_6 p13217x6_7
private theorem p13217x3_7 : Sum (page 13217) 96 108 35731 := join (a:=96) (n:=64) (m:=44) (z:=58476) (w:=(-22745)) p13217x3_5 p13217x5_7
private theorem p13217x0_7 : Sum (page 13217) 0 204 (-22455) := join (a:=0) (n:=96) (m:=108) (z:=(-58186)) (w:=35731) p13217x0_3 p13217x3_7
private theorem r13217 : Mixed 13217 13218 := rect_one (certify (K:=362) (blocks:=204) (s:=(-2522)) (t:=(-22455)) (by decide +kernel) s13217x0_2 p13217x0_7 (by decide +kernel))
private theorem g13217 : Mixed 13218 13219 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s13219x0_1 : Sum (candidate 13219) 1 192 1078 := checked (by decide +kernel)
private theorem s13219x1_2 : Sum (candidate 13219) 193 170 (-3511) := checked (by decide +kernel)
private theorem s13219x0_2 : Sum (candidate 13219) 1 362 (-2433) := join (a:=1) (n:=192) (m:=170) (z:=1078) (w:=(-3511)) s13219x0_1 s13219x1_2
private theorem p13219x0_1 : Sum (page 13219) 0 32 69672 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13219x1_2 : Sum (page 13219) 32 32 (-56170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13219x2_3 : Sum (page 13219) 64 32 (-71678) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13219x1_3 : Sum (page 13219) 32 64 (-127848) := join (a:=32) (n:=32) (m:=32) (z:=(-56170)) (w:=(-71678)) p13219x1_2 p13219x2_3
private theorem p13219x0_3 : Sum (page 13219) 0 96 (-58176) := join (a:=0) (n:=32) (m:=64) (z:=69672) (w:=(-127848)) p13219x0_1 p13219x1_3
private theorem p13219x3_4 : Sum (page 13219) 96 32 50886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13219x4_5 : Sum (page 13219) 128 32 7504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13219x3_5 : Sum (page 13219) 96 64 58390 := join (a:=96) (n:=32) (m:=32) (z:=50886) (w:=7504) p13219x3_4 p13219x4_5
private theorem p13219x5_6 : Sum (page 13219) 160 32 2480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13219x6_7 : Sum (page 13219) 192 12 (-25238) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13219x5_7 : Sum (page 13219) 160 44 (-22758) := join (a:=160) (n:=32) (m:=12) (z:=2480) (w:=(-25238)) p13219x5_6 p13219x6_7
private theorem p13219x3_7 : Sum (page 13219) 96 108 35632 := join (a:=96) (n:=64) (m:=44) (z:=58390) (w:=(-22758)) p13219x3_5 p13219x5_7
private theorem p13219x0_7 : Sum (page 13219) 0 204 (-22544) := join (a:=0) (n:=96) (m:=108) (z:=(-58176)) (w:=35632) p13219x0_3 p13219x3_7
private theorem r13219 : Mixed 13219 13220 := rect_one (certify (K:=362) (blocks:=204) (s:=(-2433)) (t:=(-22544)) (by decide +kernel) s13219x0_2 p13219x0_7 (by decide +kernel))
private theorem g13219 : Mixed 13220 13229 := from_sparse (skip_interval (n:=9) (w:=0x4018083208038081204) (by decide +kernel))
private theorem s13229x0_1 : Sum (candidate 13229) 1 192 968 := checked (by decide +kernel)
private theorem s13229x1_2 : Sum (candidate 13229) 193 169 (-3398) := checked (by decide +kernel)
private theorem s13229x0_2 : Sum (candidate 13229) 1 361 (-2430) := join (a:=1) (n:=192) (m:=169) (z:=968) (w:=(-3398)) s13229x0_1 s13229x1_2
private theorem p13229x0_1 : Sum (page 13229) 0 32 69577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13229x1_2 : Sum (page 13229) 32 32 (-56089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13229x2_3 : Sum (page 13229) 64 32 (-71639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13229x1_3 : Sum (page 13229) 32 64 (-127728) := join (a:=32) (n:=32) (m:=32) (z:=(-56089)) (w:=(-71639)) p13229x1_2 p13229x2_3
private theorem p13229x0_3 : Sum (page 13229) 0 96 (-58151) := join (a:=0) (n:=32) (m:=64) (z:=69577) (w:=(-127728)) p13229x0_1 p13229x1_3
private theorem p13229x3_4 : Sum (page 13229) 96 32 50851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13229x4_5 : Sum (page 13229) 128 32 7617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13229x3_5 : Sum (page 13229) 96 64 58468 := join (a:=96) (n:=32) (m:=32) (z:=50851) (w:=7617) p13229x3_4 p13229x4_5
private theorem p13229x5_6 : Sum (page 13229) 160 32 2397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13229x6_7 : Sum (page 13229) 192 12 (-25192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13229x5_7 : Sum (page 13229) 160 44 (-22795) := join (a:=160) (n:=32) (m:=12) (z:=2397) (w:=(-25192)) p13229x5_6 p13229x6_7
private theorem p13229x3_7 : Sum (page 13229) 96 108 35673 := join (a:=96) (n:=64) (m:=44) (z:=58468) (w:=(-22795)) p13229x3_5 p13229x5_7
private theorem p13229x0_7 : Sum (page 13229) 0 204 (-22478) := join (a:=0) (n:=96) (m:=108) (z:=(-58151)) (w:=35673) p13229x0_3 p13229x3_7
private theorem r13229 : Mixed 13229 13230 := rect_one (certify (K:=361) (blocks:=204) (s:=(-2430)) (t:=(-22478)) (by decide +kernel) s13229x0_2 p13229x0_7 (by decide +kernel))
private theorem g13229 : Mixed 13230 13241 := from_sparse (skip_interval (n:=11) (w:=0x201202038100a0201840ca02) (by decide +kernel))
private theorem s13241x0_1 : Sum (candidate 13241) 1 192 919 := checked (by decide +kernel)
private theorem s13241x1_2 : Sum (candidate 13241) 193 169 (-3382) := checked (by decide +kernel)
private theorem s13241x0_2 : Sum (candidate 13241) 1 361 (-2463) := join (a:=1) (n:=192) (m:=169) (z:=919) (w:=(-3382)) s13241x0_1 s13241x1_2
private theorem p13241x0_1 : Sum (page 13241) 0 32 69599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13241x1_2 : Sum (page 13241) 32 32 (-56068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13241x2_3 : Sum (page 13241) 64 32 (-71592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13241x1_3 : Sum (page 13241) 32 64 (-127660) := join (a:=32) (n:=32) (m:=32) (z:=(-56068)) (w:=(-71592)) p13241x1_2 p13241x2_3
private theorem p13241x0_3 : Sum (page 13241) 0 96 (-58061) := join (a:=0) (n:=32) (m:=64) (z:=69599) (w:=(-127660)) p13241x0_1 p13241x1_3
private theorem p13241x3_4 : Sum (page 13241) 96 32 50739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13241x4_5 : Sum (page 13241) 128 32 7564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13241x3_5 : Sum (page 13241) 96 64 58303 := join (a:=96) (n:=32) (m:=32) (z:=50739) (w:=7564) p13241x3_4 p13241x4_5
private theorem p13241x5_6 : Sum (page 13241) 160 32 2481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13241x6_7 : Sum (page 13241) 192 12 (-25168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13241x5_7 : Sum (page 13241) 160 44 (-22687) := join (a:=160) (n:=32) (m:=12) (z:=2481) (w:=(-25168)) p13241x5_6 p13241x6_7
private theorem p13241x3_7 : Sum (page 13241) 96 108 35616 := join (a:=96) (n:=64) (m:=44) (z:=58303) (w:=(-22687)) p13241x3_5 p13241x5_7
private theorem p13241x0_7 : Sum (page 13241) 0 204 (-22445) := join (a:=0) (n:=96) (m:=108) (z:=(-58061)) (w:=35616) p13241x0_3 p13241x3_7
private theorem r13241 : Mixed 13241 13242 := rect_one (certify (K:=361) (blocks:=204) (s:=(-2463)) (t:=(-22445)) (by decide +kernel) s13241x0_2 p13241x0_7 (by decide +kernel))
private theorem g13241 : Mixed 13242 13249 := from_sparse (skip_interval (n:=7) (w:=0x1001a02018102202) (by decide +kernel))
private theorem s13249x0_1 : Sum (candidate 13249) 1 192 1070 := checked (by decide +kernel)
private theorem s13249x1_2 : Sum (candidate 13249) 193 169 (-3421) := checked (by decide +kernel)
private theorem s13249x0_2 : Sum (candidate 13249) 1 361 (-2351) := join (a:=1) (n:=192) (m:=169) (z:=1070) (w:=(-3421)) s13249x0_1 s13249x1_2
private theorem p13249x0_1 : Sum (page 13249) 0 32 69568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13249x1_2 : Sum (page 13249) 32 32 (-56064) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13249x2_3 : Sum (page 13249) 64 32 (-71541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13249x1_3 : Sum (page 13249) 32 64 (-127605) := join (a:=32) (n:=32) (m:=32) (z:=(-56064)) (w:=(-71541)) p13249x1_2 p13249x2_3
private theorem p13249x0_3 : Sum (page 13249) 0 96 (-58037) := join (a:=0) (n:=32) (m:=64) (z:=69568) (w:=(-127605)) p13249x0_1 p13249x1_3
private theorem p13249x3_4 : Sum (page 13249) 96 32 50740 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13249x4_5 : Sum (page 13249) 128 32 7457 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13249x3_5 : Sum (page 13249) 96 64 58197 := join (a:=96) (n:=32) (m:=32) (z:=50740) (w:=7457) p13249x3_4 p13249x4_5
private theorem p13249x5_6 : Sum (page 13249) 160 32 2486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13249x6_7 : Sum (page 13249) 192 12 (-25203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13249x5_7 : Sum (page 13249) 160 44 (-22717) := join (a:=160) (n:=32) (m:=12) (z:=2486) (w:=(-25203)) p13249x5_6 p13249x6_7
private theorem p13249x3_7 : Sum (page 13249) 96 108 35480 := join (a:=96) (n:=64) (m:=44) (z:=58197) (w:=(-22717)) p13249x3_5 p13249x5_7
private theorem p13249x0_7 : Sum (page 13249) 0 204 (-22557) := join (a:=0) (n:=96) (m:=108) (z:=(-58037)) (w:=35480) p13249x0_3 p13249x3_7
private theorem r13249 : Mixed 13249 13250 := rect_one (certify (K:=361) (blocks:=204) (s:=(-2351)) (t:=(-22557)) (by decide +kernel) s13249x0_2 p13249x0_7 (by decide +kernel))
private theorem g13249 : Mixed 13250 13259 := from_sparse (skip_interval (n:=9) (w:=0x20d8200a020e8100602) (by decide +kernel))
private theorem h0_1 : Mixed 12821 12822 := r12821
private theorem h1_2 : Mixed 12822 12823 := g12821
private theorem h2_3 : Mixed 12823 12824 := r12823
private theorem h1_3 : Mixed 12822 12824 := mixed_join (b:=12823) h1_2 h2_3
private theorem h0_3 : Mixed 12821 12824 := mixed_join (b:=12822) h0_1 h1_3
private theorem h3_4 : Mixed 12824 12829 := g12823
private theorem h4_5 : Mixed 12829 12830 := r12829
private theorem h5_6 : Mixed 12830 12841 := g12829
private theorem h4_6 : Mixed 12829 12841 := mixed_join (b:=12830) h4_5 h5_6
private theorem h3_6 : Mixed 12824 12841 := mixed_join (b:=12829) h3_4 h4_6
private theorem h0_6 : Mixed 12821 12841 := mixed_join (b:=12824) h0_3 h3_6
private theorem h6_7 : Mixed 12841 12842 := r12841
private theorem h7_8 : Mixed 12842 12853 := g12841
private theorem h8_9 : Mixed 12853 12854 := r12853
private theorem h7_9 : Mixed 12842 12854 := mixed_join (b:=12853) h7_8 h8_9
private theorem h6_9 : Mixed 12841 12854 := mixed_join (b:=12842) h6_7 h7_9
private theorem h9_10 : Mixed 12854 12889 := g12853
private theorem h10_11 : Mixed 12889 12890 := r12889
private theorem h11_12 : Mixed 12890 12893 := g12889
private theorem h10_12 : Mixed 12889 12893 := mixed_join (b:=12890) h10_11 h11_12
private theorem h9_12 : Mixed 12854 12893 := mixed_join (b:=12889) h9_10 h10_12
private theorem h6_12 : Mixed 12841 12893 := mixed_join (b:=12854) h6_9 h9_12
private theorem h0_12 : Mixed 12821 12893 := mixed_join (b:=12841) h0_6 h6_12
private theorem h12_13 : Mixed 12893 12894 := r12893
private theorem h13_14 : Mixed 12894 12899 := g12893
private theorem h14_15 : Mixed 12899 12900 := r12899
private theorem h13_15 : Mixed 12894 12900 := mixed_join (b:=12899) h13_14 h14_15
private theorem h12_15 : Mixed 12893 12900 := mixed_join (b:=12894) h12_13 h13_15
private theorem h15_16 : Mixed 12900 12907 := g12899
private theorem h16_17 : Mixed 12907 12908 := r12907
private theorem h17_18 : Mixed 12908 12911 := g12907
private theorem h16_18 : Mixed 12907 12911 := mixed_join (b:=12908) h16_17 h17_18
private theorem h15_18 : Mixed 12900 12911 := mixed_join (b:=12907) h15_16 h16_18
private theorem h12_18 : Mixed 12893 12911 := mixed_join (b:=12900) h12_15 h15_18
private theorem h18_19 : Mixed 12911 12912 := r12911
private theorem h19_20 : Mixed 12912 12917 := g12911
private theorem h20_21 : Mixed 12917 12918 := r12917
private theorem h19_21 : Mixed 12912 12918 := mixed_join (b:=12917) h19_20 h20_21
private theorem h18_21 : Mixed 12911 12918 := mixed_join (b:=12912) h18_19 h19_21
private theorem h21_22 : Mixed 12918 12919 := g12917
private theorem h22_23 : Mixed 12919 12920 := r12919
private theorem h23_24 : Mixed 12920 12923 := g12919
private theorem h22_24 : Mixed 12919 12923 := mixed_join (b:=12920) h22_23 h23_24
private theorem h21_24 : Mixed 12918 12923 := mixed_join (b:=12919) h21_22 h22_24
private theorem h18_24 : Mixed 12911 12923 := mixed_join (b:=12918) h18_21 h21_24
private theorem h12_24 : Mixed 12893 12923 := mixed_join (b:=12911) h12_18 h18_24
private theorem h0_24 : Mixed 12821 12923 := mixed_join (b:=12893) h0_12 h12_24
private theorem h24_25 : Mixed 12923 12924 := r12923
private theorem h25_26 : Mixed 12924 12941 := g12923
private theorem h26_27 : Mixed 12941 12942 := r12941
private theorem h25_27 : Mixed 12924 12942 := mixed_join (b:=12941) h25_26 h26_27
private theorem h24_27 : Mixed 12923 12942 := mixed_join (b:=12924) h24_25 h25_27
private theorem h27_28 : Mixed 12942 12953 := g12941
private theorem h28_29 : Mixed 12953 12954 := r12953
private theorem h29_30 : Mixed 12954 12959 := g12953
private theorem h28_30 : Mixed 12953 12959 := mixed_join (b:=12954) h28_29 h29_30
private theorem h27_30 : Mixed 12942 12959 := mixed_join (b:=12953) h27_28 h28_30
private theorem h24_30 : Mixed 12923 12959 := mixed_join (b:=12942) h24_27 h27_30
private theorem h30_31 : Mixed 12959 12960 := r12959
private theorem h31_32 : Mixed 12960 12967 := g12959
private theorem h32_33 : Mixed 12967 12968 := r12967
private theorem h31_33 : Mixed 12960 12968 := mixed_join (b:=12967) h31_32 h32_33
private theorem h30_33 : Mixed 12959 12968 := mixed_join (b:=12960) h30_31 h31_33
private theorem h33_34 : Mixed 12968 12973 := g12967
private theorem h34_35 : Mixed 12973 12974 := r12973
private theorem h35_36 : Mixed 12974 12979 := g12973
private theorem h34_36 : Mixed 12973 12979 := mixed_join (b:=12974) h34_35 h35_36
private theorem h33_36 : Mixed 12968 12979 := mixed_join (b:=12973) h33_34 h34_36
private theorem h30_36 : Mixed 12959 12979 := mixed_join (b:=12968) h30_33 h33_36
private theorem h24_36 : Mixed 12923 12979 := mixed_join (b:=12959) h24_30 h30_36
private theorem h36_37 : Mixed 12979 12980 := r12979
private theorem h37_38 : Mixed 12980 12983 := g12979
private theorem h38_39 : Mixed 12983 12984 := r12983
private theorem h37_39 : Mixed 12980 12984 := mixed_join (b:=12983) h37_38 h38_39
private theorem h36_39 : Mixed 12979 12984 := mixed_join (b:=12980) h36_37 h37_39
private theorem h39_40 : Mixed 12984 13001 := g12983
private theorem h40_41 : Mixed 13001 13002 := r13001
private theorem h41_42 : Mixed 13002 13003 := g13001
private theorem h40_42 : Mixed 13001 13003 := mixed_join (b:=13002) h40_41 h41_42
private theorem h39_42 : Mixed 12984 13003 := mixed_join (b:=13001) h39_40 h40_42
private theorem h36_42 : Mixed 12979 13003 := mixed_join (b:=12984) h36_39 h39_42
private theorem h42_43 : Mixed 13003 13004 := r13003
private theorem h43_44 : Mixed 13004 13007 := g13003
private theorem h44_45 : Mixed 13007 13008 := r13007
private theorem h43_45 : Mixed 13004 13008 := mixed_join (b:=13007) h43_44 h44_45
private theorem h42_45 : Mixed 13003 13008 := mixed_join (b:=13004) h42_43 h43_45
private theorem h45_46 : Mixed 13008 13009 := g13007
private theorem h46_47 : Mixed 13009 13010 := r13009
private theorem h47_48 : Mixed 13010 13033 := g13009
private theorem h46_48 : Mixed 13009 13033 := mixed_join (b:=13010) h46_47 h47_48
private theorem h45_48 : Mixed 13008 13033 := mixed_join (b:=13009) h45_46 h46_48
private theorem h42_48 : Mixed 13003 13033 := mixed_join (b:=13008) h42_45 h45_48
private theorem h36_48 : Mixed 12979 13033 := mixed_join (b:=13003) h36_42 h42_48
private theorem h24_48 : Mixed 12923 13033 := mixed_join (b:=12979) h24_36 h36_48
private theorem h0_48 : Mixed 12821 13033 := mixed_join (b:=12923) h0_24 h24_48
private theorem h48_49 : Mixed 13033 13034 := r13033
private theorem h49_50 : Mixed 13034 13037 := g13033
private theorem h50_51 : Mixed 13037 13038 := r13037
private theorem h49_51 : Mixed 13034 13038 := mixed_join (b:=13037) h49_50 h50_51
private theorem h48_51 : Mixed 13033 13038 := mixed_join (b:=13034) h48_49 h49_51
private theorem h51_52 : Mixed 13038 13043 := g13037
private theorem h52_53 : Mixed 13043 13044 := r13043
private theorem h53_54 : Mixed 13044 13049 := g13043
private theorem h52_54 : Mixed 13043 13049 := mixed_join (b:=13044) h52_53 h53_54
private theorem h51_54 : Mixed 13038 13049 := mixed_join (b:=13043) h51_52 h52_54
private theorem h48_54 : Mixed 13033 13049 := mixed_join (b:=13038) h48_51 h51_54
private theorem h54_55 : Mixed 13049 13050 := r13049
private theorem h55_56 : Mixed 13050 13063 := g13049
private theorem h56_57 : Mixed 13063 13064 := r13063
private theorem h55_57 : Mixed 13050 13064 := mixed_join (b:=13063) h55_56 h56_57
private theorem h54_57 : Mixed 13049 13064 := mixed_join (b:=13050) h54_55 h55_57
private theorem h57_58 : Mixed 13064 13093 := g13063
private theorem h58_59 : Mixed 13093 13094 := r13093
private theorem h59_60 : Mixed 13094 13099 := g13093
private theorem h58_60 : Mixed 13093 13099 := mixed_join (b:=13094) h58_59 h59_60
private theorem h57_60 : Mixed 13064 13099 := mixed_join (b:=13093) h57_58 h58_60
private theorem h54_60 : Mixed 13049 13099 := mixed_join (b:=13064) h54_57 h57_60
private theorem h48_60 : Mixed 13033 13099 := mixed_join (b:=13049) h48_54 h54_60
private theorem h60_61 : Mixed 13099 13100 := r13099
private theorem h61_62 : Mixed 13100 13103 := g13099
private theorem h62_63 : Mixed 13103 13104 := r13103
private theorem h61_63 : Mixed 13100 13104 := mixed_join (b:=13103) h61_62 h62_63
private theorem h60_63 : Mixed 13099 13104 := mixed_join (b:=13100) h60_61 h61_63
private theorem h63_64 : Mixed 13104 13109 := g13103
private theorem h64_65 : Mixed 13109 13110 := r13109
private theorem h65_66 : Mixed 13110 13121 := g13109
private theorem h64_66 : Mixed 13109 13121 := mixed_join (b:=13110) h64_65 h65_66
private theorem h63_66 : Mixed 13104 13121 := mixed_join (b:=13109) h63_64 h64_66
private theorem h60_66 : Mixed 13099 13121 := mixed_join (b:=13104) h60_63 h63_66
private theorem h66_67 : Mixed 13121 13122 := r13121
private theorem h67_68 : Mixed 13122 13127 := g13121
private theorem h68_69 : Mixed 13127 13128 := r13127
private theorem h67_69 : Mixed 13122 13128 := mixed_join (b:=13127) h67_68 h68_69
private theorem h66_69 : Mixed 13121 13128 := mixed_join (b:=13122) h66_67 h67_69
private theorem h69_70 : Mixed 13128 13147 := g13127
private theorem h70_71 : Mixed 13147 13148 := r13147
private theorem h71_72 : Mixed 13148 13151 := g13147
private theorem h70_72 : Mixed 13147 13151 := mixed_join (b:=13148) h70_71 h71_72
private theorem h69_72 : Mixed 13128 13151 := mixed_join (b:=13147) h69_70 h70_72
private theorem h66_72 : Mixed 13121 13151 := mixed_join (b:=13128) h66_69 h69_72
private theorem h60_72 : Mixed 13099 13151 := mixed_join (b:=13121) h60_66 h66_72
private theorem h48_72 : Mixed 13033 13151 := mixed_join (b:=13099) h48_60 h60_72
private theorem h72_73 : Mixed 13151 13152 := r13151
private theorem h73_74 : Mixed 13152 13159 := g13151
private theorem h74_75 : Mixed 13159 13160 := r13159
private theorem h73_75 : Mixed 13152 13160 := mixed_join (b:=13159) h73_74 h74_75
private theorem h72_75 : Mixed 13151 13160 := mixed_join (b:=13152) h72_73 h73_75
private theorem h75_76 : Mixed 13160 13163 := g13159
private theorem h76_77 : Mixed 13163 13164 := r13163
private theorem h77_78 : Mixed 13164 13171 := g13163
private theorem h76_78 : Mixed 13163 13171 := mixed_join (b:=13164) h76_77 h77_78
private theorem h75_78 : Mixed 13160 13171 := mixed_join (b:=13163) h75_76 h76_78
private theorem h72_78 : Mixed 13151 13171 := mixed_join (b:=13160) h72_75 h75_78
private theorem h78_79 : Mixed 13171 13172 := r13171
private theorem h79_80 : Mixed 13172 13177 := g13171
private theorem h80_81 : Mixed 13177 13178 := r13177
private theorem h79_81 : Mixed 13172 13178 := mixed_join (b:=13177) h79_80 h80_81
private theorem h78_81 : Mixed 13171 13178 := mixed_join (b:=13172) h78_79 h79_81
private theorem h81_82 : Mixed 13178 13183 := g13177
private theorem h82_83 : Mixed 13183 13184 := r13183
private theorem h83_84 : Mixed 13184 13187 := g13183
private theorem h82_84 : Mixed 13183 13187 := mixed_join (b:=13184) h82_83 h83_84
private theorem h81_84 : Mixed 13178 13187 := mixed_join (b:=13183) h81_82 h82_84
private theorem h78_84 : Mixed 13171 13187 := mixed_join (b:=13178) h78_81 h81_84
private theorem h72_84 : Mixed 13151 13187 := mixed_join (b:=13171) h72_78 h78_84
private theorem h84_85 : Mixed 13187 13188 := r13187
private theorem h85_86 : Mixed 13188 13217 := g13187
private theorem h86_87 : Mixed 13217 13218 := r13217
private theorem h85_87 : Mixed 13188 13218 := mixed_join (b:=13217) h85_86 h86_87
private theorem h84_87 : Mixed 13187 13218 := mixed_join (b:=13188) h84_85 h85_87
private theorem h87_88 : Mixed 13218 13219 := g13217
private theorem h88_89 : Mixed 13219 13220 := r13219
private theorem h89_90 : Mixed 13220 13229 := g13219
private theorem h88_90 : Mixed 13219 13229 := mixed_join (b:=13220) h88_89 h89_90
private theorem h87_90 : Mixed 13218 13229 := mixed_join (b:=13219) h87_88 h88_90
private theorem h84_90 : Mixed 13187 13229 := mixed_join (b:=13218) h84_87 h87_90
private theorem h90_91 : Mixed 13229 13230 := r13229
private theorem h91_92 : Mixed 13230 13241 := g13229
private theorem h92_93 : Mixed 13241 13242 := r13241
private theorem h91_93 : Mixed 13230 13242 := mixed_join (b:=13241) h91_92 h92_93
private theorem h90_93 : Mixed 13229 13242 := mixed_join (b:=13230) h90_91 h91_93
private theorem h93_94 : Mixed 13242 13249 := g13241
private theorem h94_95 : Mixed 13249 13250 := r13249
private theorem h95_96 : Mixed 13250 13259 := g13249
private theorem h94_96 : Mixed 13249 13259 := mixed_join (b:=13250) h94_95 h95_96
private theorem h93_96 : Mixed 13242 13259 := mixed_join (b:=13249) h93_94 h94_96
private theorem h90_96 : Mixed 13229 13259 := mixed_join (b:=13242) h90_93 h93_96
private theorem h84_96 : Mixed 13187 13259 := mixed_join (b:=13229) h84_90 h90_96
private theorem h72_96 : Mixed 13151 13259 := mixed_join (b:=13187) h72_84 h84_96
private theorem h48_96 : Mixed 13033 13259 := mixed_join (b:=13151) h48_72 h72_96
private theorem h0_96 : Mixed 12821 13259 := mixed_join (b:=13033) h0_48 h48_96
public theorem rows : Mixed 12821 13259 := h0_96
end ButheNumeric.Rect.RectGroup033
