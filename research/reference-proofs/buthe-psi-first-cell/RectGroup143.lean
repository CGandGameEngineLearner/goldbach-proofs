module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup143
private theorem s67967x0_1 : Sum (candidate 67967) 1 159 (-848) := checked (by decide +kernel)
private theorem p67967x0_1 : Sum (page 67967) 0 32 13568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67967x1_2 : Sum (page 67967) 32 32 (-10927) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67967x2_3 : Sum (page 67967) 64 26 (-2269) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67967x1_3 : Sum (page 67967) 32 58 (-13196) := join (a:=32) (n:=32) (m:=26) (z:=(-10927)) (w:=(-2269)) p67967x1_2 p67967x2_3
private theorem p67967x0_3 : Sum (page 67967) 0 90 372 := join (a:=0) (n:=32) (m:=58) (z:=13568) (w:=(-13196)) p67967x0_1 p67967x1_3
private theorem r67967 : Mixed 67967 67968 := rect_one (certify (K:=159) (blocks:=90) (s:=(-848)) (t:=372) (by decide +kernel) s67967x0_1 p67967x0_3 (by decide +kernel))
private theorem g67967 : Mixed 67968 67979 := from_sparse (skip_interval (n:=11) (w:=0x812080c808ca04018081680) (by decide +kernel))
private theorem s67979x0_1 : Sum (candidate 67979) 1 159 (-834) := checked (by decide +kernel)
private theorem p67979x0_1 : Sum (page 67979) 0 32 13562 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67979x1_2 : Sum (page 67979) 32 32 (-10945) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67979x2_3 : Sum (page 67979) 64 26 (-2259) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67979x1_3 : Sum (page 67979) 32 58 (-13204) := join (a:=32) (n:=32) (m:=26) (z:=(-10945)) (w:=(-2259)) p67979x1_2 p67979x2_3
private theorem p67979x0_3 : Sum (page 67979) 0 90 358 := join (a:=0) (n:=32) (m:=58) (z:=13562) (w:=(-13204)) p67979x0_1 p67979x1_3
private theorem r67979 : Mixed 67979 67980 := rect_one (certify (K:=159) (blocks:=90) (s:=(-834)) (t:=358) (by decide +kernel) s67979x0_1 p67979x0_3 (by decide +kernel))
private theorem g67979 : Mixed 67980 67987 := from_sparse (skip_interval (n:=7) (w:=0x80a10018093a04) (by decide +kernel))
private theorem s67987x0_1 : Sum (candidate 67987) 1 159 (-828) := checked (by decide +kernel)
private theorem p67987x0_1 : Sum (page 67987) 0 32 13524 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67987x1_2 : Sum (page 67987) 32 32 (-10955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67987x2_3 : Sum (page 67987) 64 26 (-2217) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67987x1_3 : Sum (page 67987) 32 58 (-13172) := join (a:=32) (n:=32) (m:=26) (z:=(-10955)) (w:=(-2217)) p67987x1_2 p67987x2_3
private theorem p67987x0_3 : Sum (page 67987) 0 90 352 := join (a:=0) (n:=32) (m:=58) (z:=13524) (w:=(-13172)) p67987x0_1 p67987x1_3
private theorem r67987 : Mixed 67987 67988 := rect_one (certify (K:=159) (blocks:=90) (s:=(-828)) (t:=352) (by decide +kernel) s67987x0_1 p67987x0_3 (by decide +kernel))
private theorem g67987 : Mixed 67988 67993 := from_sparse (skip_interval (n:=5) (w:=0x8038080604) (by decide +kernel))
private theorem s67993x0_1 : Sum (candidate 67993) 1 159 (-804) := checked (by decide +kernel)
private theorem p67993x0_1 : Sum (page 67993) 0 32 13446 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67993x1_2 : Sum (page 67993) 32 32 (-10895) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67993x2_3 : Sum (page 67993) 64 26 (-2223) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67993x1_3 : Sum (page 67993) 32 58 (-13118) := join (a:=32) (n:=32) (m:=26) (z:=(-10895)) (w:=(-2223)) p67993x1_2 p67993x2_3
private theorem p67993x0_3 : Sum (page 67993) 0 90 328 := join (a:=0) (n:=32) (m:=58) (z:=13446) (w:=(-13118)) p67993x0_1 p67993x1_3
private theorem r67993 : Mixed 67993 67994 := rect_one (certify (K:=159) (blocks:=90) (s:=(-804)) (t:=328) (by decide +kernel) s67993x0_1 p67993x0_3 (by decide +kernel))
private theorem g67993 : Mixed 67994 68023 := from_sparse (skip_interval (n:=29) (w:=0x27d8100602088400a020d8102e02178200602028101a02018806a02308101202) (by decide +kernel))
private theorem s68023x0_1 : Sum (candidate 68023) 1 159 (-791) := checked (by decide +kernel)
private theorem p68023x0_1 : Sum (page 68023) 0 32 13506 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68023x1_2 : Sum (page 68023) 32 32 (-10933) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68023x2_3 : Sum (page 68023) 64 26 (-2258) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68023x1_3 : Sum (page 68023) 32 58 (-13191) := join (a:=32) (n:=32) (m:=26) (z:=(-10933)) (w:=(-2258)) p68023x1_2 p68023x2_3
private theorem p68023x0_3 : Sum (page 68023) 0 90 315 := join (a:=0) (n:=32) (m:=58) (z:=13506) (w:=(-13191)) p68023x0_1 p68023x1_3
private theorem r68023 : Mixed 68023 68024 := rect_one (certify (K:=159) (blocks:=90) (s:=(-791)) (t:=315) (by decide +kernel) s68023x0_1 p68023x0_3 (by decide +kernel))
private theorem g68023 : Mixed 68024 68041 := from_sparse (skip_interval (n:=17) (w:=0x8098080604028080e40048081a041d8080608) (by decide +kernel))
private theorem s68041x0_1 : Sum (candidate 68041) 1 159 (-819) := checked (by decide +kernel)
private theorem p68041x0_1 : Sum (page 68041) 0 32 13558 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68041x1_2 : Sum (page 68041) 32 32 (-10969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68041x2_3 : Sum (page 68041) 64 26 (-2246) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68041x1_3 : Sum (page 68041) 32 58 (-13215) := join (a:=32) (n:=32) (m:=26) (z:=(-10969)) (w:=(-2246)) p68041x1_2 p68041x2_3
private theorem p68041x0_3 : Sum (page 68041) 0 90 343 := join (a:=0) (n:=32) (m:=58) (z:=13558) (w:=(-13215)) p68041x0_1 p68041x1_3
private theorem r68041 : Mixed 68041 68042 := rect_one (certify (K:=159) (blocks:=90) (s:=(-819)) (t:=343) (by decide +kernel) s68041x0_1 p68041x0_3 (by decide +kernel))
private theorem g68041 : Mixed 68042 68053 := from_sparse (skip_interval (n:=11) (w:=0x102202048400e02028100602) (by decide +kernel))
private theorem s68053x0_1 : Sum (candidate 68053) 1 159 (-852) := checked (by decide +kernel)
private theorem p68053x0_1 : Sum (page 68053) 0 32 13561 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68053x1_2 : Sum (page 68053) 32 32 (-10932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68053x2_3 : Sum (page 68053) 64 26 (-2253) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68053x1_3 : Sum (page 68053) 32 58 (-13185) := join (a:=32) (n:=32) (m:=26) (z:=(-10932)) (w:=(-2253)) p68053x1_2 p68053x2_3
private theorem p68053x0_3 : Sum (page 68053) 0 90 376 := join (a:=0) (n:=32) (m:=58) (z:=13561) (w:=(-13185)) p68053x0_1 p68053x1_3
private theorem r68053 : Mixed 68053 68054 := rect_one (certify (K:=159) (blocks:=90) (s:=(-852)) (t:=376) (by decide +kernel) s68053x0_1 p68053x0_3 (by decide +kernel))
private theorem g68053 : Mixed 68054 68059 := from_sparse (skip_interval (n:=5) (w:=0x2058200602) (by decide +kernel))
private theorem s68059x0_1 : Sum (candidate 68059) 1 159 (-857) := checked (by decide +kernel)
private theorem p68059x0_1 : Sum (page 68059) 0 32 13563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68059x1_2 : Sum (page 68059) 32 32 (-10918) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68059x2_3 : Sum (page 68059) 64 26 (-2264) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68059x1_3 : Sum (page 68059) 32 58 (-13182) := join (a:=32) (n:=32) (m:=26) (z:=(-10918)) (w:=(-2264)) p68059x1_2 p68059x2_3
private theorem p68059x0_3 : Sum (page 68059) 0 90 381 := join (a:=0) (n:=32) (m:=58) (z:=13563) (w:=(-13182)) p68059x0_1 p68059x1_3
private theorem r68059 : Mixed 68059 68060 := rect_one (certify (K:=159) (blocks:=90) (s:=(-857)) (t:=381) (by decide +kernel) s68059x0_1 p68059x0_3 (by decide +kernel))
private theorem g68059 : Mixed 68060 68071 := from_sparse (skip_interval (n:=11) (w:=0x856040d8080a200e8080604) (by decide +kernel))
private theorem s68071x0_1 : Sum (candidate 68071) 1 159 (-835) := checked (by decide +kernel)
private theorem p68071x0_1 : Sum (page 68071) 0 32 13532 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68071x1_2 : Sum (page 68071) 32 32 (-10914) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68071x2_3 : Sum (page 68071) 64 26 (-2259) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68071x1_3 : Sum (page 68071) 32 58 (-13173) := join (a:=32) (n:=32) (m:=26) (z:=(-10914)) (w:=(-2259)) p68071x1_2 p68071x2_3
private theorem p68071x0_3 : Sum (page 68071) 0 90 359 := join (a:=0) (n:=32) (m:=58) (z:=13532) (w:=(-13173)) p68071x0_1 p68071x1_3
private theorem r68071 : Mixed 68071 68072 := rect_one (certify (K:=159) (blocks:=90) (s:=(-835)) (t:=359) (by decide +kernel) s68071x0_1 p68071x0_3 (by decide +kernel))
private theorem g68071 : Mixed 68072 68087 := from_sparse (skip_interval (n:=15) (w:=0x81204338081a100180826040c8080608) (by decide +kernel))
private theorem s68087x0_1 : Sum (candidate 68087) 1 159 (-869) := checked (by decide +kernel)
private theorem p68087x0_1 : Sum (page 68087) 0 32 13491 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68087x1_2 : Sum (page 68087) 32 32 (-10826) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68087x2_3 : Sum (page 68087) 64 26 (-2272) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68087x1_3 : Sum (page 68087) 32 58 (-13098) := join (a:=32) (n:=32) (m:=26) (z:=(-10826)) (w:=(-2272)) p68087x1_2 p68087x2_3
private theorem p68087x0_3 : Sum (page 68087) 0 90 393 := join (a:=0) (n:=32) (m:=58) (z:=13491) (w:=(-13098)) p68087x0_1 p68087x1_3
private theorem r68087 : Mixed 68087 68088 := rect_one (certify (K:=159) (blocks:=90) (s:=(-869)) (t:=393) (by decide +kernel) s68087x0_1 p68087x0_3 (by decide +kernel))
private theorem g68087 : Mixed 68088 68099 := from_sparse (skip_interval (n:=11) (w:=0x80685028092a04018080e08) (by decide +kernel))
private theorem s68099x0_1 : Sum (candidate 68099) 1 159 (-891) := checked (by decide +kernel)
private theorem p68099x0_1 : Sum (page 68099) 0 32 13555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68099x1_2 : Sum (page 68099) 32 32 (-10876) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68099x2_3 : Sum (page 68099) 64 26 (-2264) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68099x1_3 : Sum (page 68099) 32 58 (-13140) := join (a:=32) (n:=32) (m:=26) (z:=(-10876)) (w:=(-2264)) p68099x1_2 p68099x2_3
private theorem p68099x0_3 : Sum (page 68099) 0 90 415 := join (a:=0) (n:=32) (m:=58) (z:=13555) (w:=(-13140)) p68099x0_1 p68099x1_3
private theorem r68099 : Mixed 68099 68100 := rect_one (certify (K:=159) (blocks:=90) (s:=(-891)) (t:=415) (by decide +kernel) s68099x0_1 p68099x0_3 (by decide +kernel))
private theorem g68099 : Mixed 68100 68111 := from_sparse (skip_interval (n:=11) (w:=0x806040f8080a08048081604) (by decide +kernel))
private theorem s68111x0_1 : Sum (candidate 68111) 1 159 (-833) := checked (by decide +kernel)
private theorem p68111x0_1 : Sum (page 68111) 0 32 13519 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68111x1_2 : Sum (page 68111) 32 32 (-10862) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68111x2_3 : Sum (page 68111) 64 26 (-2300) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68111x1_3 : Sum (page 68111) 32 58 (-13162) := join (a:=32) (n:=32) (m:=26) (z:=(-10862)) (w:=(-2300)) p68111x1_2 p68111x2_3
private theorem p68111x0_3 : Sum (page 68111) 0 90 357 := join (a:=0) (n:=32) (m:=58) (z:=13519) (w:=(-13162)) p68111x0_1 p68111x1_3
private theorem r68111 : Mixed 68111 68112 := rect_one (certify (K:=159) (blocks:=90) (s:=(-833)) (t:=357) (by decide +kernel) s68111x0_1 p68111x0_3 (by decide +kernel))
private theorem g68111 : Mixed 68112 68113 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s68113x0_1 : Sum (candidate 68113) 1 159 (-836) := checked (by decide +kernel)
private theorem p68113x0_1 : Sum (page 68113) 0 32 13501 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68113x1_2 : Sum (page 68113) 32 32 (-10853) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68113x2_3 : Sum (page 68113) 64 26 (-2288) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68113x1_3 : Sum (page 68113) 32 58 (-13141) := join (a:=32) (n:=32) (m:=26) (z:=(-10853)) (w:=(-2288)) p68113x1_2 p68113x2_3
private theorem p68113x0_3 : Sum (page 68113) 0 90 360 := join (a:=0) (n:=32) (m:=58) (z:=13501) (w:=(-13141)) p68113x0_1 p68113x1_3
private theorem r68113 : Mixed 68113 68114 := rect_one (certify (K:=159) (blocks:=90) (s:=(-836)) (t:=360) (by decide +kernel) s68113x0_1 p68113x0_3 (by decide +kernel))
private theorem g68113 : Mixed 68114 68141 := from_sparse (skip_interval (n:=27) (w:=0x1012021e8200a02018100e0260880060236810f202288202202038100602) (by decide +kernel))
private theorem s68141x0_1 : Sum (candidate 68141) 1 159 (-903) := checked (by decide +kernel)
private theorem p68141x0_1 : Sum (page 68141) 0 32 13487 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68141x1_2 : Sum (page 68141) 32 32 (-10831) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68141x2_3 : Sum (page 68141) 64 26 (-2229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68141x1_3 : Sum (page 68141) 32 58 (-13060) := join (a:=32) (n:=32) (m:=26) (z:=(-10831)) (w:=(-2229)) p68141x1_2 p68141x2_3
private theorem p68141x0_3 : Sum (page 68141) 0 90 427 := join (a:=0) (n:=32) (m:=58) (z:=13487) (w:=(-13060)) p68141x0_1 p68141x1_3
private theorem r68141 : Mixed 68141 68142 := rect_one (certify (K:=159) (blocks:=90) (s:=(-903)) (t:=427) (by decide +kernel) s68141x0_1 p68141x0_3 (by decide +kernel))
private theorem g68141 : Mixed 68142 68147 := from_sparse (skip_interval (n:=5) (w:=0x201840a602) (by decide +kernel))
private theorem s68147x0_1 : Sum (candidate 68147) 1 159 (-895) := checked (by decide +kernel)
private theorem p68147x0_1 : Sum (page 68147) 0 32 13513 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68147x1_2 : Sum (page 68147) 32 32 (-10865) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68147x2_3 : Sum (page 68147) 64 26 (-2229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68147x1_3 : Sum (page 68147) 32 58 (-13094) := join (a:=32) (n:=32) (m:=26) (z:=(-10865)) (w:=(-2229)) p68147x1_2 p68147x2_3
private theorem p68147x0_3 : Sum (page 68147) 0 90 419 := join (a:=0) (n:=32) (m:=58) (z:=13513) (w:=(-13094)) p68147x0_1 p68147x1_3
private theorem r68147 : Mixed 68147 68148 := rect_one (certify (K:=159) (blocks:=90) (s:=(-895)) (t:=419) (by decide +kernel) s68147x0_1 p68147x0_3 (by decide +kernel))
private theorem g68147 : Mixed 68148 68161 := from_sparse (skip_interval (n:=13) (w:=0x40188081204028082208018082e04) (by decide +kernel))
private theorem s68161x0_1 : Sum (candidate 68161) 1 159 (-868) := checked (by decide +kernel)
private theorem p68161x0_1 : Sum (page 68161) 0 32 13529 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68161x1_2 : Sum (page 68161) 32 32 (-10889) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68161x2_3 : Sum (page 68161) 64 26 (-2248) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68161x1_3 : Sum (page 68161) 32 58 (-13137) := join (a:=32) (n:=32) (m:=26) (z:=(-10889)) (w:=(-2248)) p68161x1_2 p68161x2_3
private theorem p68161x0_3 : Sum (page 68161) 0 90 392 := join (a:=0) (n:=32) (m:=58) (z:=13529) (w:=(-13137)) p68161x0_1 p68161x1_3
private theorem r68161 : Mixed 68161 68162 := rect_one (certify (K:=159) (blocks:=90) (s:=(-868)) (t:=392) (by decide +kernel) s68161x0_1 p68161x0_3 (by decide +kernel))
private theorem g68161 : Mixed 68162 68171 := from_sparse (skip_interval (n:=9) (w:=0x2018201602028100602) (by decide +kernel))
private theorem s68171x0_1 : Sum (candidate 68171) 1 159 (-832) := checked (by decide +kernel)
private theorem p68171x0_1 : Sum (page 68171) 0 32 13496 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68171x1_2 : Sum (page 68171) 32 32 (-10893) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68171x2_3 : Sum (page 68171) 64 26 (-2247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68171x1_3 : Sum (page 68171) 32 58 (-13140) := join (a:=32) (n:=32) (m:=26) (z:=(-10893)) (w:=(-2247)) p68171x1_2 p68171x2_3
private theorem p68171x0_3 : Sum (page 68171) 0 90 356 := join (a:=0) (n:=32) (m:=58) (z:=13496) (w:=(-13140)) p68171x0_1 p68171x1_3
private theorem r68171 : Mixed 68171 68172 := rect_one (certify (K:=159) (blocks:=90) (s:=(-832)) (t:=356) (by decide +kernel) s68171x0_1 p68171x0_3 (by decide +kernel))
private theorem g68171 : Mixed 68172 68207 := from_sparse (skip_interval (n:=35) (w:=0x80604788080e08018085e04028081220098081604018080a081480806040e8089e100d8080e04) (by decide +kernel))
private theorem s68207x0_1 : Sum (candidate 68207) 1 159 (-800) := checked (by decide +kernel)
private theorem p68207x0_1 : Sum (page 68207) 0 32 13476 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68207x1_2 : Sum (page 68207) 32 32 (-10925) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68207x2_3 : Sum (page 68207) 64 26 (-2227) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68207x1_3 : Sum (page 68207) 32 58 (-13152) := join (a:=32) (n:=32) (m:=26) (z:=(-10925)) (w:=(-2227)) p68207x1_2 p68207x2_3
private theorem p68207x0_3 : Sum (page 68207) 0 90 324 := join (a:=0) (n:=32) (m:=58) (z:=13476) (w:=(-13152)) p68207x0_1 p68207x1_3
private theorem r68207 : Mixed 68207 68208 := rect_one (certify (K:=159) (blocks:=90) (s:=(-800)) (t:=324) (by decide +kernel) s68207x0_1 p68207x0_3 (by decide +kernel))
private theorem g68207 : Mixed 68208 68209 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s68209x0_1 : Sum (candidate 68209) 1 159 (-802) := checked (by decide +kernel)
private theorem p68209x0_1 : Sum (page 68209) 0 32 13479 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68209x1_2 : Sum (page 68209) 32 32 (-10925) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68209x2_3 : Sum (page 68209) 64 26 (-2228) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68209x1_3 : Sum (page 68209) 32 58 (-13153) := join (a:=32) (n:=32) (m:=26) (z:=(-10925)) (w:=(-2228)) p68209x1_2 p68209x2_3
private theorem p68209x0_3 : Sum (page 68209) 0 90 326 := join (a:=0) (n:=32) (m:=58) (z:=13479) (w:=(-13153)) p68209x0_1 p68209x1_3
private theorem r68209 : Mixed 68209 68210 := rect_one (certify (K:=159) (blocks:=90) (s:=(-802)) (t:=326) (by decide +kernel) s68209x0_1 p68209x0_3 (by decide +kernel))
private theorem g68209 : Mixed 68210 68213 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s68213x0_1 : Sum (candidate 68213) 1 159 (-815) := checked (by decide +kernel)
private theorem p68213x0_1 : Sum (page 68213) 0 32 13473 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68213x1_2 : Sum (page 68213) 32 32 (-10912) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68213x2_3 : Sum (page 68213) 64 26 (-2222) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68213x1_3 : Sum (page 68213) 32 58 (-13134) := join (a:=32) (n:=32) (m:=26) (z:=(-10912)) (w:=(-2222)) p68213x1_2 p68213x2_3
private theorem p68213x0_3 : Sum (page 68213) 0 90 339 := join (a:=0) (n:=32) (m:=58) (z:=13473) (w:=(-13134)) p68213x0_1 p68213x1_3
private theorem r68213 : Mixed 68213 68214 := rect_one (certify (K:=159) (blocks:=90) (s:=(-815)) (t:=339) (by decide +kernel) s68213x0_1 p68213x0_3 (by decide +kernel))
private theorem g68213 : Mixed 68214 68219 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s68219x0_1 : Sum (candidate 68219) 1 159 (-828) := checked (by decide +kernel)
private theorem p68219x0_1 : Sum (page 68219) 0 32 13474 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68219x1_2 : Sum (page 68219) 32 32 (-10911) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68219x2_3 : Sum (page 68219) 64 26 (-2211) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68219x1_3 : Sum (page 68219) 32 58 (-13122) := join (a:=32) (n:=32) (m:=26) (z:=(-10911)) (w:=(-2211)) p68219x1_2 p68219x2_3
private theorem p68219x0_3 : Sum (page 68219) 0 90 352 := join (a:=0) (n:=32) (m:=58) (z:=13474) (w:=(-13122)) p68219x0_1 p68219x1_3
private theorem r68219 : Mixed 68219 68220 := rect_one (certify (K:=159) (blocks:=90) (s:=(-828)) (t:=352) (by decide +kernel) s68219x0_1 p68219x0_3 (by decide +kernel))
private theorem g68219 : Mixed 68220 68227 := from_sparse (skip_interval (n:=7) (w:=0x83280018082204) (by decide +kernel))
private theorem s68227x0_1 : Sum (candidate 68227) 1 159 (-854) := checked (by decide +kernel)
private theorem p68227x0_1 : Sum (page 68227) 0 32 13532 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68227x1_2 : Sum (page 68227) 32 32 (-10947) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68227x2_3 : Sum (page 68227) 64 26 (-2207) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68227x1_3 : Sum (page 68227) 32 58 (-13154) := join (a:=32) (n:=32) (m:=26) (z:=(-10947)) (w:=(-2207)) p68227x1_2 p68227x2_3
private theorem p68227x0_3 : Sum (page 68227) 0 90 378 := join (a:=0) (n:=32) (m:=58) (z:=13532) (w:=(-13154)) p68227x0_1 p68227x1_3
private theorem r68227 : Mixed 68227 68228 := rect_one (certify (K:=159) (blocks:=90) (s:=(-854)) (t:=378) (by decide +kernel) s68227x0_1 p68227x0_3 (by decide +kernel))
private theorem g68227 : Mixed 68228 68239 := from_sparse (skip_interval (n:=11) (w:=0x81a04018081608238083604) (by decide +kernel))
private theorem s68239x0_1 : Sum (candidate 68239) 1 159 (-891) := checked (by decide +kernel)
private theorem p68239x0_1 : Sum (page 68239) 0 32 13497 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68239x1_2 : Sum (page 68239) 32 32 (-10889) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68239x2_3 : Sum (page 68239) 64 26 (-2193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68239x1_3 : Sum (page 68239) 32 58 (-13082) := join (a:=32) (n:=32) (m:=26) (z:=(-10889)) (w:=(-2193)) p68239x1_2 p68239x2_3
private theorem p68239x0_3 : Sum (page 68239) 0 90 415 := join (a:=0) (n:=32) (m:=58) (z:=13497) (w:=(-13082)) p68239x0_1 p68239x1_3
private theorem r68239 : Mixed 68239 68240 := rect_one (certify (K:=159) (blocks:=90) (s:=(-891)) (t:=415) (by decide +kernel) s68239x0_1 p68239x0_3 (by decide +kernel))
private theorem g68239 : Mixed 68240 68261 := from_sparse (skip_interval (n:=21) (w:=0x4018098e20028080604418091608048080a04038080610) (by decide +kernel))
private theorem s68261x0_1 : Sum (candidate 68261) 1 158 (-871) := checked (by decide +kernel)
private theorem p68261x0_1 : Sum (page 68261) 0 32 13444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68261x1_2 : Sum (page 68261) 32 32 (-10869) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68261x2_3 : Sum (page 68261) 64 26 (-2177) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68261x1_3 : Sum (page 68261) 32 58 (-13046) := join (a:=32) (n:=32) (m:=26) (z:=(-10869)) (w:=(-2177)) p68261x1_2 p68261x2_3
private theorem p68261x0_3 : Sum (page 68261) 0 90 398 := join (a:=0) (n:=32) (m:=58) (z:=13444) (w:=(-13046)) p68261x0_1 p68261x1_3
private theorem r68261 : Mixed 68261 68262 := rect_one (certify (K:=158) (blocks:=90) (s:=(-871)) (t:=398) (by decide +kernel) s68261x0_1 p68261x0_3 (by decide +kernel))
private theorem g68261 : Mixed 68262 68279 := from_sparse (skip_interval (n:=17) (w:=0x2018103202218400602748102602048201a02) (by decide +kernel))
private theorem s68279x0_1 : Sum (candidate 68279) 1 158 (-938) := checked (by decide +kernel)
private theorem p68279x0_1 : Sum (page 68279) 0 32 13474 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68279x1_2 : Sum (page 68279) 32 32 (-10812) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68279x2_3 : Sum (page 68279) 64 26 (-2197) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68279x1_3 : Sum (page 68279) 32 58 (-13009) := join (a:=32) (n:=32) (m:=26) (z:=(-10812)) (w:=(-2197)) p68279x1_2 p68279x2_3
private theorem p68279x0_3 : Sum (page 68279) 0 90 465 := join (a:=0) (n:=32) (m:=58) (z:=13474) (w:=(-13009)) p68279x0_1 p68279x1_3
private theorem r68279 : Mixed 68279 68280 := rect_one (certify (K:=158) (blocks:=90) (s:=(-938)) (t:=465) (by decide +kernel) s68279x0_1 p68279x0_3 (by decide +kernel))
private theorem g68279 : Mixed 68280 68281 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s68281x0_1 : Sum (candidate 68281) 1 158 (-932) := checked (by decide +kernel)
private theorem p68281x0_1 : Sum (page 68281) 0 32 13490 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68281x1_2 : Sum (page 68281) 32 32 (-10838) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68281x2_3 : Sum (page 68281) 64 26 (-2193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68281x1_3 : Sum (page 68281) 32 58 (-13031) := join (a:=32) (n:=32) (m:=26) (z:=(-10838)) (w:=(-2193)) p68281x1_2 p68281x2_3
private theorem p68281x0_3 : Sum (page 68281) 0 90 459 := join (a:=0) (n:=32) (m:=58) (z:=13490) (w:=(-13031)) p68281x0_1 p68281x1_3
private theorem r68281 : Mixed 68281 68282 := rect_one (certify (K:=158) (blocks:=90) (s:=(-932)) (t:=459) (by decide +kernel) s68281x0_1 p68281x0_3 (by decide +kernel))
private theorem g68281 : Mixed 68282 68311 := from_sparse (skip_interval (n:=29) (w:=0x2298100602028414e02048100e025182006020f8105e02019002e0202811e602) (by decide +kernel))
private theorem s68311x0_1 : Sum (candidate 68311) 1 158 (-971) := checked (by decide +kernel)
private theorem p68311x0_1 : Sum (page 68311) 0 32 13465 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68311x1_2 : Sum (page 68311) 32 32 (-10780) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68311x2_3 : Sum (page 68311) 64 26 (-2187) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68311x1_3 : Sum (page 68311) 32 58 (-12967) := join (a:=32) (n:=32) (m:=26) (z:=(-10780)) (w:=(-2187)) p68311x1_2 p68311x2_3
private theorem p68311x0_3 : Sum (page 68311) 0 90 498 := join (a:=0) (n:=32) (m:=58) (z:=13465) (w:=(-12967)) p68311x0_1 p68311x1_3
private theorem r68311 : Mixed 68311 68312 := rect_one (certify (K:=158) (blocks:=90) (s:=(-971)) (t:=498) (by decide +kernel) s68311x0_1 p68311x0_3 (by decide +kernel))
private theorem g68311 : Mixed 68312 68329 := from_sparse (skip_interval (n:=17) (w:=0x8038080604088081620048086a04028080608) (by decide +kernel))
private theorem s68329x0_1 : Sum (candidate 68329) 1 158 (-922) := checked (by decide +kernel)
private theorem p68329x0_1 : Sum (page 68329) 0 32 13511 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68329x1_2 : Sum (page 68329) 32 32 (-10852) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68329x2_3 : Sum (page 68329) 64 26 (-2210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68329x1_3 : Sum (page 68329) 32 58 (-13062) := join (a:=32) (n:=32) (m:=26) (z:=(-10852)) (w:=(-2210)) p68329x1_2 p68329x2_3
private theorem p68329x0_3 : Sum (page 68329) 0 90 449 := join (a:=0) (n:=32) (m:=58) (z:=13511) (w:=(-13062)) p68329x0_1 p68329x1_3
private theorem r68329 : Mixed 68329 68330 := rect_one (certify (K:=158) (blocks:=90) (s:=(-922)) (t:=449) (by decide +kernel) s68329x0_1 p68329x0_3 (by decide +kernel))
private theorem g68329 : Mixed 68330 68351 := from_sparse (skip_interval (n:=21) (w:=0x2018105202028200602038104a020d8400a020b8100602) (by decide +kernel))
private theorem s68351x0_1 : Sum (candidate 68351) 1 158 (-835) := checked (by decide +kernel)
private theorem p68351x0_1 : Sum (page 68351) 0 32 13437 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68351x1_2 : Sum (page 68351) 32 32 (-10848) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68351x2_3 : Sum (page 68351) 64 26 (-2227) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68351x1_3 : Sum (page 68351) 32 58 (-13075) := join (a:=32) (n:=32) (m:=26) (z:=(-10848)) (w:=(-2227)) p68351x1_2 p68351x2_3
private theorem p68351x0_3 : Sum (page 68351) 0 90 362 := join (a:=0) (n:=32) (m:=58) (z:=13437) (w:=(-13075)) p68351x0_1 p68351x1_3
private theorem r68351 : Mixed 68351 68352 := rect_one (certify (K:=158) (blocks:=90) (s:=(-835)) (t:=362) (by decide +kernel) s68351x0_1 p68351x0_3 (by decide +kernel))
private theorem g68351 : Mixed 68352 68371 := from_sparse (skip_interval (n:=19) (w:=0x80e10018080a04448080608628082204048083b00) (by decide +kernel))
private theorem s68371x0_1 : Sum (candidate 68371) 1 158 (-768) := checked (by decide +kernel)
private theorem p68371x0_1 : Sum (page 68371) 0 32 13438 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68371x1_2 : Sum (page 68371) 32 32 (-10898) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68371x2_3 : Sum (page 68371) 64 26 (-2245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68371x1_3 : Sum (page 68371) 32 58 (-13143) := join (a:=32) (n:=32) (m:=26) (z:=(-10898)) (w:=(-2245)) p68371x1_2 p68371x2_3
private theorem p68371x0_3 : Sum (page 68371) 0 90 295 := join (a:=0) (n:=32) (m:=58) (z:=13438) (w:=(-13143)) p68371x0_1 p68371x1_3
private theorem r68371 : Mixed 68371 68372 := rect_one (certify (K:=158) (blocks:=90) (s:=(-768)) (t:=295) (by decide +kernel) s68371x0_1 p68371x0_3 (by decide +kernel))
private theorem g68371 : Mixed 68372 68389 := from_sparse (skip_interval (n:=17) (w:=0x405808062003808260401808ca083e8081204) (by decide +kernel))
private theorem s68389x0_1 : Sum (candidate 68389) 1 158 (-766) := checked (by decide +kernel)
private theorem p68389x0_1 : Sum (page 68389) 0 32 13474 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68389x1_2 : Sum (page 68389) 32 32 (-10891) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68389x2_3 : Sum (page 68389) 64 26 (-2290) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68389x1_3 : Sum (page 68389) 32 58 (-13181) := join (a:=32) (n:=32) (m:=26) (z:=(-10891)) (w:=(-2290)) p68389x1_2 p68389x2_3
private theorem p68389x0_3 : Sum (page 68389) 0 90 293 := join (a:=0) (n:=32) (m:=58) (z:=13474) (w:=(-13181)) p68389x0_1 p68389x1_3
private theorem r68389 : Mixed 68389 68390 := rect_one (certify (K:=158) (blocks:=90) (s:=(-766)) (t:=293) (by decide +kernel) s68389x0_1 p68389x0_3 (by decide +kernel))
private theorem g68389 : Mixed 68390 68399 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02068203602) (by decide +kernel))
private theorem s68399x0_1 : Sum (candidate 68399) 1 158 (-755) := checked (by decide +kernel)
private theorem p68399x0_1 : Sum (page 68399) 0 32 13481 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68399x1_2 : Sum (page 68399) 32 32 (-10900) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68399x2_3 : Sum (page 68399) 64 26 (-2299) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68399x1_3 : Sum (page 68399) 32 58 (-13199) := join (a:=32) (n:=32) (m:=26) (z:=(-10900)) (w:=(-2299)) p68399x1_2 p68399x2_3
private theorem p68399x0_3 : Sum (page 68399) 0 90 282 := join (a:=0) (n:=32) (m:=58) (z:=13481) (w:=(-13199)) p68399x0_1 p68399x1_3
private theorem r68399 : Mixed 68399 68400 := rect_one (certify (K:=158) (blocks:=90) (s:=(-755)) (t:=282) (by decide +kernel) s68399x0_1 p68399x0_3 (by decide +kernel))
private theorem g68399 : Mixed 68400 68437 := from_sparse (skip_interval (n:=37) (w:=0x40280806100580852040480832081a8080604068083e40018084a04038081208218080a04018089210) (by decide +kernel))
private theorem s68437x0_1 : Sum (candidate 68437) 1 158 (-776) := checked (by decide +kernel)
private theorem p68437x0_1 : Sum (page 68437) 0 32 13424 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68437x1_2 : Sum (page 68437) 32 32 (-10856) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68437x2_3 : Sum (page 68437) 64 26 (-2265) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68437x1_3 : Sum (page 68437) 32 58 (-13121) := join (a:=32) (n:=32) (m:=26) (z:=(-10856)) (w:=(-2265)) p68437x1_2 p68437x2_3
private theorem p68437x0_3 : Sum (page 68437) 0 90 303 := join (a:=0) (n:=32) (m:=58) (z:=13424) (w:=(-13121)) p68437x0_1 p68437x1_3
private theorem r68437 : Mixed 68437 68438 := rect_one (certify (K:=158) (blocks:=90) (s:=(-776)) (t:=303) (by decide +kernel) s68437x0_1 p68437x0_3 (by decide +kernel))
private theorem g68437 : Mixed 68438 68443 := from_sparse (skip_interval (n:=5) (w:=0x22c8200602) (by decide +kernel))
private theorem s68443x0_1 : Sum (candidate 68443) 1 158 (-775) := checked (by decide +kernel)
private theorem p68443x0_1 : Sum (page 68443) 0 32 13419 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68443x1_2 : Sum (page 68443) 32 32 (-10850) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68443x2_3 : Sum (page 68443) 64 26 (-2267) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68443x1_3 : Sum (page 68443) 32 58 (-13117) := join (a:=32) (n:=32) (m:=26) (z:=(-10850)) (w:=(-2267)) p68443x1_2 p68443x2_3
private theorem p68443x0_3 : Sum (page 68443) 0 90 302 := join (a:=0) (n:=32) (m:=58) (z:=13419) (w:=(-13117)) p68443x0_1 p68443x1_3
private theorem r68443 : Mixed 68443 68444 := rect_one (certify (K:=158) (blocks:=90) (s:=(-775)) (t:=302) (by decide +kernel) s68443x0_1 p68443x0_3 (by decide +kernel))
private theorem g68443 : Mixed 68444 68447 := from_sparse (skip_interval (n:=3) (w:=0x8a204) (by decide +kernel))
private theorem s68447x0_1 : Sum (candidate 68447) 1 158 (-784) := checked (by decide +kernel)
private theorem p68447x0_1 : Sum (page 68447) 0 32 13453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68447x1_2 : Sum (page 68447) 32 32 (-10850) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68447x2_3 : Sum (page 68447) 64 26 (-2292) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68447x1_3 : Sum (page 68447) 32 58 (-13142) := join (a:=32) (n:=32) (m:=26) (z:=(-10850)) (w:=(-2292)) p68447x1_2 p68447x2_3
private theorem p68447x0_3 : Sum (page 68447) 0 90 311 := join (a:=0) (n:=32) (m:=58) (z:=13453) (w:=(-13142)) p68447x0_1 p68447x1_3
private theorem r68447 : Mixed 68447 68448 := rect_one (certify (K:=158) (blocks:=90) (s:=(-784)) (t:=311) (by decide +kernel) s68447x0_1 p68447x0_3 (by decide +kernel))
private theorem g68447 : Mixed 68448 68449 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s68449x0_1 : Sum (candidate 68449) 1 158 (-788) := checked (by decide +kernel)
private theorem p68449x0_1 : Sum (page 68449) 0 32 13450 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68449x1_2 : Sum (page 68449) 32 32 (-10846) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68449x2_3 : Sum (page 68449) 64 26 (-2289) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68449x1_3 : Sum (page 68449) 32 58 (-13135) := join (a:=32) (n:=32) (m:=26) (z:=(-10846)) (w:=(-2289)) p68449x1_2 p68449x2_3
private theorem p68449x0_3 : Sum (page 68449) 0 90 315 := join (a:=0) (n:=32) (m:=58) (z:=13450) (w:=(-13135)) p68449x0_1 p68449x1_3
private theorem r68449 : Mixed 68449 68450 := rect_one (certify (K:=158) (blocks:=90) (s:=(-788)) (t:=315) (by decide +kernel) s68449x0_1 p68449x0_3 (by decide +kernel))
private theorem g68449 : Mixed 68450 68473 := from_sparse (skip_interval (n:=23) (w:=0x201a02018100e020284012026f8102202018200a02188100602) (by decide +kernel))
private theorem s68473x0_1 : Sum (candidate 68473) 1 158 (-820) := checked (by decide +kernel)
private theorem p68473x0_1 : Sum (page 68473) 0 32 13462 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68473x1_2 : Sum (page 68473) 32 32 (-10813) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68473x2_3 : Sum (page 68473) 64 26 (-2302) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68473x1_3 : Sum (page 68473) 32 58 (-13115) := join (a:=32) (n:=32) (m:=26) (z:=(-10813)) (w:=(-2302)) p68473x1_2 p68473x2_3
private theorem p68473x0_3 : Sum (page 68473) 0 90 347 := join (a:=0) (n:=32) (m:=58) (z:=13462) (w:=(-13115)) p68473x0_1 p68473x1_3
private theorem r68473 : Mixed 68473 68474 := rect_one (certify (K:=158) (blocks:=90) (s:=(-820)) (t:=347) (by decide +kernel) s68473x0_1 p68473x0_3 (by decide +kernel))
private theorem g68473 : Mixed 68474 68477 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s68477x0_1 : Sum (candidate 68477) 1 158 (-819) := checked (by decide +kernel)
private theorem p68477x0_1 : Sum (page 68477) 0 32 13443 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68477x1_2 : Sum (page 68477) 32 32 (-10811) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68477x2_3 : Sum (page 68477) 64 26 (-2286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68477x1_3 : Sum (page 68477) 32 58 (-13097) := join (a:=32) (n:=32) (m:=26) (z:=(-10811)) (w:=(-2286)) p68477x1_2 p68477x2_3
private theorem p68477x0_3 : Sum (page 68477) 0 90 346 := join (a:=0) (n:=32) (m:=58) (z:=13443) (w:=(-13097)) p68477x0_1 p68477x1_3
private theorem r68477 : Mixed 68477 68478 := rect_one (certify (K:=158) (blocks:=90) (s:=(-819)) (t:=346) (by decide +kernel) s68477x0_1 p68477x0_3 (by decide +kernel))
private theorem g68477 : Mixed 68478 68483 := from_sparse (skip_interval (n:=5) (w:=0x204a003e02) (by decide +kernel))
private theorem s68483x0_1 : Sum (candidate 68483) 1 158 (-847) := checked (by decide +kernel)
private theorem p68483x0_1 : Sum (page 68483) 0 32 13406 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68483x1_2 : Sum (page 68483) 32 32 (-10768) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68483x2_3 : Sum (page 68483) 64 26 (-2264) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68483x1_3 : Sum (page 68483) 32 58 (-13032) := join (a:=32) (n:=32) (m:=26) (z:=(-10768)) (w:=(-2264)) p68483x1_2 p68483x2_3
private theorem p68483x0_3 : Sum (page 68483) 0 90 374 := join (a:=0) (n:=32) (m:=58) (z:=13406) (w:=(-13032)) p68483x0_1 p68483x1_3
private theorem r68483 : Mixed 68483 68484 := rect_one (certify (K:=158) (blocks:=90) (s:=(-847)) (t:=374) (by decide +kernel) s68483x0_1 p68483x0_3 (by decide +kernel))
private theorem g68483 : Mixed 68484 68489 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s68489x0_1 : Sum (candidate 68489) 1 158 (-844) := checked (by decide +kernel)
private theorem p68489x0_1 : Sum (page 68489) 0 32 13422 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68489x1_2 : Sum (page 68489) 32 32 (-10764) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68489x2_3 : Sum (page 68489) 64 26 (-2287) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68489x1_3 : Sum (page 68489) 32 58 (-13051) := join (a:=32) (n:=32) (m:=26) (z:=(-10764)) (w:=(-2287)) p68489x1_2 p68489x2_3
private theorem p68489x0_3 : Sum (page 68489) 0 90 371 := join (a:=0) (n:=32) (m:=58) (z:=13422) (w:=(-13051)) p68489x0_1 p68489x1_3
private theorem r68489 : Mixed 68489 68490 := rect_one (certify (K:=158) (blocks:=90) (s:=(-844)) (t:=371) (by decide +kernel) s68489x0_1 p68489x0_3 (by decide +kernel))
private theorem g68489 : Mixed 68490 68491 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s68491x0_1 : Sum (candidate 68491) 1 158 (-859) := checked (by decide +kernel)
private theorem p68491x0_1 : Sum (page 68491) 0 32 13454 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68491x1_2 : Sum (page 68491) 32 32 (-10771) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68491x2_3 : Sum (page 68491) 64 26 (-2297) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68491x1_3 : Sum (page 68491) 32 58 (-13068) := join (a:=32) (n:=32) (m:=26) (z:=(-10771)) (w:=(-2297)) p68491x1_2 p68491x2_3
private theorem p68491x0_3 : Sum (page 68491) 0 90 386 := join (a:=0) (n:=32) (m:=58) (z:=13454) (w:=(-13068)) p68491x0_1 p68491x1_3
private theorem r68491 : Mixed 68491 68492 := rect_one (certify (K:=158) (blocks:=90) (s:=(-859)) (t:=386) (by decide +kernel) s68491x0_1 p68491x0_3 (by decide +kernel))
private theorem g68491 : Mixed 68492 68501 := from_sparse (skip_interval (n:=9) (w:=0x40d8081610028080604) (by decide +kernel))
private theorem s68501x0_1 : Sum (candidate 68501) 1 158 (-861) := checked (by decide +kernel)
private theorem p68501x0_1 : Sum (page 68501) 0 32 13452 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68501x1_2 : Sum (page 68501) 32 32 (-10787) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68501x2_3 : Sum (page 68501) 64 26 (-2277) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68501x1_3 : Sum (page 68501) 32 58 (-13064) := join (a:=32) (n:=32) (m:=26) (z:=(-10787)) (w:=(-2277)) p68501x1_2 p68501x2_3
private theorem p68501x0_3 : Sum (page 68501) 0 90 388 := join (a:=0) (n:=32) (m:=58) (z:=13452) (w:=(-13064)) p68501x0_1 p68501x1_3
private theorem r68501 : Mixed 68501 68502 := rect_one (certify (K:=158) (blocks:=90) (s:=(-861)) (t:=388) (by decide +kernel) s68501x0_1 p68501x0_3 (by decide +kernel))
private theorem g68501 : Mixed 68502 68507 := from_sparse (skip_interval (n:=5) (w:=0x2018207a02) (by decide +kernel))
private theorem s68507x0_1 : Sum (candidate 68507) 1 158 (-870) := checked (by decide +kernel)
private theorem p68507x0_1 : Sum (page 68507) 0 32 13435 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68507x1_2 : Sum (page 68507) 32 32 (-10790) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68507x2_3 : Sum (page 68507) 64 26 (-2248) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68507x1_3 : Sum (page 68507) 32 58 (-13038) := join (a:=32) (n:=32) (m:=26) (z:=(-10790)) (w:=(-2248)) p68507x1_2 p68507x2_3
private theorem p68507x0_3 : Sum (page 68507) 0 90 397 := join (a:=0) (n:=32) (m:=58) (z:=13435) (w:=(-13038)) p68507x0_1 p68507x1_3
private theorem r68507 : Mixed 68507 68508 := rect_one (certify (K:=158) (blocks:=90) (s:=(-870)) (t:=397) (by decide +kernel) s68507x0_1 p68507x0_3 (by decide +kernel))
private theorem g68507 : Mixed 68508 68521 := from_sparse (skip_interval (n:=13) (w:=0x8058081204028090620018080e04) (by decide +kernel))
private theorem s68521x0_1 : Sum (candidate 68521) 1 158 (-860) := checked (by decide +kernel)
private theorem p68521x0_1 : Sum (page 68521) 0 32 13426 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68521x1_2 : Sum (page 68521) 32 32 (-10777) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68521x2_3 : Sum (page 68521) 64 26 (-2262) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68521x1_3 : Sum (page 68521) 32 58 (-13039) := join (a:=32) (n:=32) (m:=26) (z:=(-10777)) (w:=(-2262)) p68521x1_2 p68521x2_3
private theorem p68521x0_3 : Sum (page 68521) 0 90 387 := join (a:=0) (n:=32) (m:=58) (z:=13426) (w:=(-13039)) p68521x0_1 p68521x1_3
private theorem r68521 : Mixed 68521 68522 := rect_one (certify (K:=158) (blocks:=90) (s:=(-860)) (t:=387) (by decide +kernel) s68521x0_1 p68521x0_3 (by decide +kernel))
private theorem g68521 : Mixed 68522 68531 := from_sparse (skip_interval (n:=9) (w:=0x20184022020c8100602) (by decide +kernel))
private theorem s68531x0_1 : Sum (candidate 68531) 1 158 (-853) := checked (by decide +kernel)
private theorem p68531x0_1 : Sum (page 68531) 0 32 13446 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68531x1_2 : Sum (page 68531) 32 32 (-10812) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68531x2_3 : Sum (page 68531) 64 26 (-2254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68531x1_3 : Sum (page 68531) 32 58 (-13066) := join (a:=32) (n:=32) (m:=26) (z:=(-10812)) (w:=(-2254)) p68531x1_2 p68531x2_3
private theorem p68531x0_3 : Sum (page 68531) 0 90 380 := join (a:=0) (n:=32) (m:=58) (z:=13446) (w:=(-13066)) p68531x0_1 p68531x1_3
private theorem r68531 : Mixed 68531 68532 := rect_one (certify (K:=158) (blocks:=90) (s:=(-853)) (t:=380) (by decide +kernel) s68531x0_1 p68531x0_3 (by decide +kernel))
private theorem g68531 : Mixed 68532 68539 := from_sparse (skip_interval (n:=7) (w:=0x80e08048082604) (by decide +kernel))
private theorem s68539x0_1 : Sum (candidate 68539) 1 158 (-842) := checked (by decide +kernel)
private theorem p68539x0_1 : Sum (page 68539) 0 32 13468 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68539x1_2 : Sum (page 68539) 32 32 (-10869) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68539x2_3 : Sum (page 68539) 64 26 (-2230) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68539x1_3 : Sum (page 68539) 32 58 (-13099) := join (a:=32) (n:=32) (m:=26) (z:=(-10869)) (w:=(-2230)) p68539x1_2 p68539x2_3
private theorem p68539x0_3 : Sum (page 68539) 0 90 369 := join (a:=0) (n:=32) (m:=58) (z:=13468) (w:=(-13099)) p68539x0_1 p68539x1_3
private theorem r68539 : Mixed 68539 68540 := rect_one (certify (K:=158) (blocks:=90) (s:=(-842)) (t:=369) (by decide +kernel) s68539x0_1 p68539x0_3 (by decide +kernel))
private theorem g68539 : Mixed 68540 68543 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s68543x0_1 : Sum (candidate 68543) 1 158 (-829) := checked (by decide +kernel)
private theorem p68543x0_1 : Sum (page 68543) 0 32 13454 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68543x1_2 : Sum (page 68543) 32 32 (-10857) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68543x2_3 : Sum (page 68543) 64 26 (-2241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68543x1_3 : Sum (page 68543) 32 58 (-13098) := join (a:=32) (n:=32) (m:=26) (z:=(-10857)) (w:=(-2241)) p68543x1_2 p68543x2_3
private theorem p68543x0_3 : Sum (page 68543) 0 90 356 := join (a:=0) (n:=32) (m:=58) (z:=13454) (w:=(-13098)) p68543x0_1 p68543x1_3
private theorem r68543 : Mixed 68543 68544 := rect_one (certify (K:=158) (blocks:=90) (s:=(-829)) (t:=356) (by decide +kernel) s68543x0_1 p68543x0_3 (by decide +kernel))
private theorem g68543 : Mixed 68544 68567 := from_sparse (skip_interval (n:=23) (w:=0x80604058082210018096604028083608188081a04018080a40) (by decide +kernel))
private theorem s68567x0_1 : Sum (candidate 68567) 1 158 (-860) := checked (by decide +kernel)
private theorem p68567x0_1 : Sum (page 68567) 0 32 13403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68567x1_2 : Sum (page 68567) 32 32 (-10839) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68567x2_3 : Sum (page 68567) 64 26 (-2177) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68567x1_3 : Sum (page 68567) 32 58 (-13016) := join (a:=32) (n:=32) (m:=26) (z:=(-10839)) (w:=(-2177)) p68567x1_2 p68567x2_3
private theorem p68567x0_3 : Sum (page 68567) 0 90 387 := join (a:=0) (n:=32) (m:=58) (z:=13403) (w:=(-13016)) p68567x0_1 p68567x1_3
private theorem r68567 : Mixed 68567 68568 := rect_one (certify (K:=158) (blocks:=90) (s:=(-860)) (t:=387) (by decide +kernel) s68567x0_1 p68567x0_3 (by decide +kernel))
private theorem g68567 : Mixed 68568 68581 := from_sparse (skip_interval (n:=13) (w:=0x40380806200c8085e04048097e08) (by decide +kernel))
private theorem h0_1 : Mixed 67967 67968 := r67967
private theorem h1_2 : Mixed 67968 67979 := g67967
private theorem h2_3 : Mixed 67979 67980 := r67979
private theorem h1_3 : Mixed 67968 67980 := mixed_join (b:=67979) h1_2 h2_3
private theorem h0_3 : Mixed 67967 67980 := mixed_join (b:=67968) h0_1 h1_3
private theorem h3_4 : Mixed 67980 67987 := g67979
private theorem h4_5 : Mixed 67987 67988 := r67987
private theorem h5_6 : Mixed 67988 67993 := g67987
private theorem h4_6 : Mixed 67987 67993 := mixed_join (b:=67988) h4_5 h5_6
private theorem h3_6 : Mixed 67980 67993 := mixed_join (b:=67987) h3_4 h4_6
private theorem h0_6 : Mixed 67967 67993 := mixed_join (b:=67980) h0_3 h3_6
private theorem h6_7 : Mixed 67993 67994 := r67993
private theorem h7_8 : Mixed 67994 68023 := g67993
private theorem h8_9 : Mixed 68023 68024 := r68023
private theorem h7_9 : Mixed 67994 68024 := mixed_join (b:=68023) h7_8 h8_9
private theorem h6_9 : Mixed 67993 68024 := mixed_join (b:=67994) h6_7 h7_9
private theorem h9_10 : Mixed 68024 68041 := g68023
private theorem h10_11 : Mixed 68041 68042 := r68041
private theorem h11_12 : Mixed 68042 68053 := g68041
private theorem h10_12 : Mixed 68041 68053 := mixed_join (b:=68042) h10_11 h11_12
private theorem h9_12 : Mixed 68024 68053 := mixed_join (b:=68041) h9_10 h10_12
private theorem h6_12 : Mixed 67993 68053 := mixed_join (b:=68024) h6_9 h9_12
private theorem h0_12 : Mixed 67967 68053 := mixed_join (b:=67993) h0_6 h6_12
private theorem h12_13 : Mixed 68053 68054 := r68053
private theorem h13_14 : Mixed 68054 68059 := g68053
private theorem h14_15 : Mixed 68059 68060 := r68059
private theorem h13_15 : Mixed 68054 68060 := mixed_join (b:=68059) h13_14 h14_15
private theorem h12_15 : Mixed 68053 68060 := mixed_join (b:=68054) h12_13 h13_15
private theorem h15_16 : Mixed 68060 68071 := g68059
private theorem h16_17 : Mixed 68071 68072 := r68071
private theorem h17_18 : Mixed 68072 68087 := g68071
private theorem h16_18 : Mixed 68071 68087 := mixed_join (b:=68072) h16_17 h17_18
private theorem h15_18 : Mixed 68060 68087 := mixed_join (b:=68071) h15_16 h16_18
private theorem h12_18 : Mixed 68053 68087 := mixed_join (b:=68060) h12_15 h15_18
private theorem h18_19 : Mixed 68087 68088 := r68087
private theorem h19_20 : Mixed 68088 68099 := g68087
private theorem h20_21 : Mixed 68099 68100 := r68099
private theorem h19_21 : Mixed 68088 68100 := mixed_join (b:=68099) h19_20 h20_21
private theorem h18_21 : Mixed 68087 68100 := mixed_join (b:=68088) h18_19 h19_21
private theorem h21_22 : Mixed 68100 68111 := g68099
private theorem h22_23 : Mixed 68111 68112 := r68111
private theorem h23_24 : Mixed 68112 68113 := g68111
private theorem h22_24 : Mixed 68111 68113 := mixed_join (b:=68112) h22_23 h23_24
private theorem h21_24 : Mixed 68100 68113 := mixed_join (b:=68111) h21_22 h22_24
private theorem h18_24 : Mixed 68087 68113 := mixed_join (b:=68100) h18_21 h21_24
private theorem h12_24 : Mixed 68053 68113 := mixed_join (b:=68087) h12_18 h18_24
private theorem h0_24 : Mixed 67967 68113 := mixed_join (b:=68053) h0_12 h12_24
private theorem h24_25 : Mixed 68113 68114 := r68113
private theorem h25_26 : Mixed 68114 68141 := g68113
private theorem h26_27 : Mixed 68141 68142 := r68141
private theorem h25_27 : Mixed 68114 68142 := mixed_join (b:=68141) h25_26 h26_27
private theorem h24_27 : Mixed 68113 68142 := mixed_join (b:=68114) h24_25 h25_27
private theorem h27_28 : Mixed 68142 68147 := g68141
private theorem h28_29 : Mixed 68147 68148 := r68147
private theorem h29_30 : Mixed 68148 68161 := g68147
private theorem h28_30 : Mixed 68147 68161 := mixed_join (b:=68148) h28_29 h29_30
private theorem h27_30 : Mixed 68142 68161 := mixed_join (b:=68147) h27_28 h28_30
private theorem h24_30 : Mixed 68113 68161 := mixed_join (b:=68142) h24_27 h27_30
private theorem h30_31 : Mixed 68161 68162 := r68161
private theorem h31_32 : Mixed 68162 68171 := g68161
private theorem h32_33 : Mixed 68171 68172 := r68171
private theorem h31_33 : Mixed 68162 68172 := mixed_join (b:=68171) h31_32 h32_33
private theorem h30_33 : Mixed 68161 68172 := mixed_join (b:=68162) h30_31 h31_33
private theorem h33_34 : Mixed 68172 68207 := g68171
private theorem h34_35 : Mixed 68207 68208 := r68207
private theorem h35_36 : Mixed 68208 68209 := g68207
private theorem h34_36 : Mixed 68207 68209 := mixed_join (b:=68208) h34_35 h35_36
private theorem h33_36 : Mixed 68172 68209 := mixed_join (b:=68207) h33_34 h34_36
private theorem h30_36 : Mixed 68161 68209 := mixed_join (b:=68172) h30_33 h33_36
private theorem h24_36 : Mixed 68113 68209 := mixed_join (b:=68161) h24_30 h30_36
private theorem h36_37 : Mixed 68209 68210 := r68209
private theorem h37_38 : Mixed 68210 68213 := g68209
private theorem h38_39 : Mixed 68213 68214 := r68213
private theorem h37_39 : Mixed 68210 68214 := mixed_join (b:=68213) h37_38 h38_39
private theorem h36_39 : Mixed 68209 68214 := mixed_join (b:=68210) h36_37 h37_39
private theorem h39_40 : Mixed 68214 68219 := g68213
private theorem h40_41 : Mixed 68219 68220 := r68219
private theorem h41_42 : Mixed 68220 68227 := g68219
private theorem h40_42 : Mixed 68219 68227 := mixed_join (b:=68220) h40_41 h41_42
private theorem h39_42 : Mixed 68214 68227 := mixed_join (b:=68219) h39_40 h40_42
private theorem h36_42 : Mixed 68209 68227 := mixed_join (b:=68214) h36_39 h39_42
private theorem h42_43 : Mixed 68227 68228 := r68227
private theorem h43_44 : Mixed 68228 68239 := g68227
private theorem h44_45 : Mixed 68239 68240 := r68239
private theorem h43_45 : Mixed 68228 68240 := mixed_join (b:=68239) h43_44 h44_45
private theorem h42_45 : Mixed 68227 68240 := mixed_join (b:=68228) h42_43 h43_45
private theorem h45_46 : Mixed 68240 68261 := g68239
private theorem h46_47 : Mixed 68261 68262 := r68261
private theorem h47_48 : Mixed 68262 68279 := g68261
private theorem h46_48 : Mixed 68261 68279 := mixed_join (b:=68262) h46_47 h47_48
private theorem h45_48 : Mixed 68240 68279 := mixed_join (b:=68261) h45_46 h46_48
private theorem h42_48 : Mixed 68227 68279 := mixed_join (b:=68240) h42_45 h45_48
private theorem h36_48 : Mixed 68209 68279 := mixed_join (b:=68227) h36_42 h42_48
private theorem h24_48 : Mixed 68113 68279 := mixed_join (b:=68209) h24_36 h36_48
private theorem h0_48 : Mixed 67967 68279 := mixed_join (b:=68113) h0_24 h24_48
private theorem h48_49 : Mixed 68279 68280 := r68279
private theorem h49_50 : Mixed 68280 68281 := g68279
private theorem h50_51 : Mixed 68281 68282 := r68281
private theorem h49_51 : Mixed 68280 68282 := mixed_join (b:=68281) h49_50 h50_51
private theorem h48_51 : Mixed 68279 68282 := mixed_join (b:=68280) h48_49 h49_51
private theorem h51_52 : Mixed 68282 68311 := g68281
private theorem h52_53 : Mixed 68311 68312 := r68311
private theorem h53_54 : Mixed 68312 68329 := g68311
private theorem h52_54 : Mixed 68311 68329 := mixed_join (b:=68312) h52_53 h53_54
private theorem h51_54 : Mixed 68282 68329 := mixed_join (b:=68311) h51_52 h52_54
private theorem h48_54 : Mixed 68279 68329 := mixed_join (b:=68282) h48_51 h51_54
private theorem h54_55 : Mixed 68329 68330 := r68329
private theorem h55_56 : Mixed 68330 68351 := g68329
private theorem h56_57 : Mixed 68351 68352 := r68351
private theorem h55_57 : Mixed 68330 68352 := mixed_join (b:=68351) h55_56 h56_57
private theorem h54_57 : Mixed 68329 68352 := mixed_join (b:=68330) h54_55 h55_57
private theorem h57_58 : Mixed 68352 68371 := g68351
private theorem h58_59 : Mixed 68371 68372 := r68371
private theorem h59_60 : Mixed 68372 68389 := g68371
private theorem h58_60 : Mixed 68371 68389 := mixed_join (b:=68372) h58_59 h59_60
private theorem h57_60 : Mixed 68352 68389 := mixed_join (b:=68371) h57_58 h58_60
private theorem h54_60 : Mixed 68329 68389 := mixed_join (b:=68352) h54_57 h57_60
private theorem h48_60 : Mixed 68279 68389 := mixed_join (b:=68329) h48_54 h54_60
private theorem h60_61 : Mixed 68389 68390 := r68389
private theorem h61_62 : Mixed 68390 68399 := g68389
private theorem h62_63 : Mixed 68399 68400 := r68399
private theorem h61_63 : Mixed 68390 68400 := mixed_join (b:=68399) h61_62 h62_63
private theorem h60_63 : Mixed 68389 68400 := mixed_join (b:=68390) h60_61 h61_63
private theorem h63_64 : Mixed 68400 68437 := g68399
private theorem h64_65 : Mixed 68437 68438 := r68437
private theorem h65_66 : Mixed 68438 68443 := g68437
private theorem h64_66 : Mixed 68437 68443 := mixed_join (b:=68438) h64_65 h65_66
private theorem h63_66 : Mixed 68400 68443 := mixed_join (b:=68437) h63_64 h64_66
private theorem h60_66 : Mixed 68389 68443 := mixed_join (b:=68400) h60_63 h63_66
private theorem h66_67 : Mixed 68443 68444 := r68443
private theorem h67_68 : Mixed 68444 68447 := g68443
private theorem h68_69 : Mixed 68447 68448 := r68447
private theorem h67_69 : Mixed 68444 68448 := mixed_join (b:=68447) h67_68 h68_69
private theorem h66_69 : Mixed 68443 68448 := mixed_join (b:=68444) h66_67 h67_69
private theorem h69_70 : Mixed 68448 68449 := g68447
private theorem h70_71 : Mixed 68449 68450 := r68449
private theorem h71_72 : Mixed 68450 68473 := g68449
private theorem h70_72 : Mixed 68449 68473 := mixed_join (b:=68450) h70_71 h71_72
private theorem h69_72 : Mixed 68448 68473 := mixed_join (b:=68449) h69_70 h70_72
private theorem h66_72 : Mixed 68443 68473 := mixed_join (b:=68448) h66_69 h69_72
private theorem h60_72 : Mixed 68389 68473 := mixed_join (b:=68443) h60_66 h66_72
private theorem h48_72 : Mixed 68279 68473 := mixed_join (b:=68389) h48_60 h60_72
private theorem h72_73 : Mixed 68473 68474 := r68473
private theorem h73_74 : Mixed 68474 68477 := g68473
private theorem h74_75 : Mixed 68477 68478 := r68477
private theorem h73_75 : Mixed 68474 68478 := mixed_join (b:=68477) h73_74 h74_75
private theorem h72_75 : Mixed 68473 68478 := mixed_join (b:=68474) h72_73 h73_75
private theorem h75_76 : Mixed 68478 68483 := g68477
private theorem h76_77 : Mixed 68483 68484 := r68483
private theorem h77_78 : Mixed 68484 68489 := g68483
private theorem h76_78 : Mixed 68483 68489 := mixed_join (b:=68484) h76_77 h77_78
private theorem h75_78 : Mixed 68478 68489 := mixed_join (b:=68483) h75_76 h76_78
private theorem h72_78 : Mixed 68473 68489 := mixed_join (b:=68478) h72_75 h75_78
private theorem h78_79 : Mixed 68489 68490 := r68489
private theorem h79_80 : Mixed 68490 68491 := g68489
private theorem h80_81 : Mixed 68491 68492 := r68491
private theorem h79_81 : Mixed 68490 68492 := mixed_join (b:=68491) h79_80 h80_81
private theorem h78_81 : Mixed 68489 68492 := mixed_join (b:=68490) h78_79 h79_81
private theorem h81_82 : Mixed 68492 68501 := g68491
private theorem h82_83 : Mixed 68501 68502 := r68501
private theorem h83_84 : Mixed 68502 68507 := g68501
private theorem h82_84 : Mixed 68501 68507 := mixed_join (b:=68502) h82_83 h83_84
private theorem h81_84 : Mixed 68492 68507 := mixed_join (b:=68501) h81_82 h82_84
private theorem h78_84 : Mixed 68489 68507 := mixed_join (b:=68492) h78_81 h81_84
private theorem h72_84 : Mixed 68473 68507 := mixed_join (b:=68489) h72_78 h78_84
private theorem h84_85 : Mixed 68507 68508 := r68507
private theorem h85_86 : Mixed 68508 68521 := g68507
private theorem h86_87 : Mixed 68521 68522 := r68521
private theorem h85_87 : Mixed 68508 68522 := mixed_join (b:=68521) h85_86 h86_87
private theorem h84_87 : Mixed 68507 68522 := mixed_join (b:=68508) h84_85 h85_87
private theorem h87_88 : Mixed 68522 68531 := g68521
private theorem h88_89 : Mixed 68531 68532 := r68531
private theorem h89_90 : Mixed 68532 68539 := g68531
private theorem h88_90 : Mixed 68531 68539 := mixed_join (b:=68532) h88_89 h89_90
private theorem h87_90 : Mixed 68522 68539 := mixed_join (b:=68531) h87_88 h88_90
private theorem h84_90 : Mixed 68507 68539 := mixed_join (b:=68522) h84_87 h87_90
private theorem h90_91 : Mixed 68539 68540 := r68539
private theorem h91_92 : Mixed 68540 68543 := g68539
private theorem h92_93 : Mixed 68543 68544 := r68543
private theorem h91_93 : Mixed 68540 68544 := mixed_join (b:=68543) h91_92 h92_93
private theorem h90_93 : Mixed 68539 68544 := mixed_join (b:=68540) h90_91 h91_93
private theorem h93_94 : Mixed 68544 68567 := g68543
private theorem h94_95 : Mixed 68567 68568 := r68567
private theorem h95_96 : Mixed 68568 68581 := g68567
private theorem h94_96 : Mixed 68567 68581 := mixed_join (b:=68568) h94_95 h95_96
private theorem h93_96 : Mixed 68544 68581 := mixed_join (b:=68567) h93_94 h94_96
private theorem h90_96 : Mixed 68539 68581 := mixed_join (b:=68544) h90_93 h93_96
private theorem h84_96 : Mixed 68507 68581 := mixed_join (b:=68539) h84_90 h90_96
private theorem h72_96 : Mixed 68473 68581 := mixed_join (b:=68507) h72_84 h84_96
private theorem h48_96 : Mixed 68279 68581 := mixed_join (b:=68473) h48_72 h72_96
private theorem h0_96 : Mixed 67967 68581 := mixed_join (b:=68279) h0_48 h48_96
public theorem rows : Mixed 67967 68581 := h0_96
end ButheNumeric.Rect.RectGroup143
