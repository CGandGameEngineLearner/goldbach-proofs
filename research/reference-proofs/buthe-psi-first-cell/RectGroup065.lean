module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup065
private theorem s27943x0_1 : Sum (candidate 27943) 1 192 (-810) := checked (by decide +kernel)
private theorem s27943x1_2 : Sum (candidate 27943) 193 55 5 := checked (by decide +kernel)
private theorem s27943x0_2 : Sum (candidate 27943) 1 247 (-805) := join (a:=1) (n:=192) (m:=55) (z:=(-810)) (w:=5) s27943x0_1 s27943x1_2
private theorem p27943x0_1 : Sum (page 27943) 0 32 32964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27943x1_2 : Sum (page 27943) 32 32 (-26551) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27943x0_2 : Sum (page 27943) 0 64 6413 := join (a:=0) (n:=32) (m:=32) (z:=32964) (w:=(-26551)) p27943x0_1 p27943x1_2
private theorem p27943x2_3 : Sum (page 27943) 64 32 (-33857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27943x3_4 : Sum (page 27943) 96 32 24108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27943x4_5 : Sum (page 27943) 128 13 (-6232) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27943x3_5 : Sum (page 27943) 96 45 17876 := join (a:=96) (n:=32) (m:=13) (z:=24108) (w:=(-6232)) p27943x3_4 p27943x4_5
private theorem p27943x2_5 : Sum (page 27943) 64 77 (-15981) := join (a:=64) (n:=32) (m:=45) (z:=(-33857)) (w:=17876) p27943x2_3 p27943x3_5
private theorem p27943x0_5 : Sum (page 27943) 0 141 (-9568) := join (a:=0) (n:=64) (m:=77) (z:=6413) (w:=(-15981)) p27943x0_2 p27943x2_5
private theorem r27943 : Mixed 27943 27944 := rect_one (certify (K:=247) (blocks:=141) (s:=(-805)) (t:=(-9568)) (by decide +kernel) s27943x0_2 p27943x0_5 (by decide +kernel))
private theorem g27943 : Mixed 27944 27947 := from_sparse (skip_interval (n:=3) (w:=0x8e608) (by decide +kernel))
private theorem s27947x0_1 : Sum (candidate 27947) 1 192 (-751) := checked (by decide +kernel)
private theorem s27947x1_2 : Sum (candidate 27947) 193 55 21 := checked (by decide +kernel)
private theorem s27947x0_2 : Sum (candidate 27947) 1 247 (-730) := join (a:=1) (n:=192) (m:=55) (z:=(-751)) (w:=21) s27947x0_1 s27947x1_2
private theorem p27947x0_1 : Sum (page 27947) 0 32 32939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27947x1_2 : Sum (page 27947) 32 32 (-26529) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27947x0_2 : Sum (page 27947) 0 64 6410 := join (a:=0) (n:=32) (m:=32) (z:=32939) (w:=(-26529)) p27947x0_1 p27947x1_2
private theorem p27947x2_3 : Sum (page 27947) 64 32 (-33913) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27947x3_4 : Sum (page 27947) 96 32 24105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27947x4_5 : Sum (page 27947) 128 13 (-6245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27947x3_5 : Sum (page 27947) 96 45 17860 := join (a:=96) (n:=32) (m:=13) (z:=24105) (w:=(-6245)) p27947x3_4 p27947x4_5
private theorem p27947x2_5 : Sum (page 27947) 64 77 (-16053) := join (a:=64) (n:=32) (m:=45) (z:=(-33913)) (w:=17860) p27947x2_3 p27947x3_5
private theorem p27947x0_5 : Sum (page 27947) 0 141 (-9643) := join (a:=0) (n:=64) (m:=77) (z:=6410) (w:=(-16053)) p27947x0_2 p27947x2_5
private theorem r27947 : Mixed 27947 27948 := rect_one (certify (K:=247) (blocks:=141) (s:=(-730)) (t:=(-9643)) (by decide +kernel) s27947x0_2 p27947x0_5 (by decide +kernel))
private theorem g27947 : Mixed 27948 27953 := from_sparse (skip_interval (n:=5) (w:=0x10018082604) (by decide +kernel))
private theorem s27953x0_1 : Sum (candidate 27953) 1 192 (-739) := checked (by decide +kernel)
private theorem s27953x1_2 : Sum (candidate 27953) 193 55 39 := checked (by decide +kernel)
private theorem s27953x0_2 : Sum (candidate 27953) 1 247 (-700) := join (a:=1) (n:=192) (m:=55) (z:=(-739)) (w:=39) s27953x0_1 s27953x1_2
private theorem p27953x0_1 : Sum (page 27953) 0 32 32969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27953x1_2 : Sum (page 27953) 32 32 (-26642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27953x0_2 : Sum (page 27953) 0 64 6327 := join (a:=0) (n:=32) (m:=32) (z:=32969) (w:=(-26642)) p27953x0_1 p27953x1_2
private theorem p27953x2_3 : Sum (page 27953) 64 32 (-33803) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27953x3_4 : Sum (page 27953) 96 32 24051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27953x4_5 : Sum (page 27953) 128 13 (-6248) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27953x3_5 : Sum (page 27953) 96 45 17803 := join (a:=96) (n:=32) (m:=13) (z:=24051) (w:=(-6248)) p27953x3_4 p27953x4_5
private theorem p27953x2_5 : Sum (page 27953) 64 77 (-16000) := join (a:=64) (n:=32) (m:=45) (z:=(-33803)) (w:=17803) p27953x2_3 p27953x3_5
private theorem p27953x0_5 : Sum (page 27953) 0 141 (-9673) := join (a:=0) (n:=64) (m:=77) (z:=6327) (w:=(-16000)) p27953x0_2 p27953x2_5
private theorem r27953 : Mixed 27953 27954 := rect_one (certify (K:=247) (blocks:=141) (s:=(-700)) (t:=(-9673)) (by decide +kernel) s27953x0_2 p27953x0_5 (by decide +kernel))
private theorem g27953 : Mixed 27954 27961 := from_sparse (skip_interval (n:=7) (w:=0x209202018100a02) (by decide +kernel))
private theorem s27961x0_1 : Sum (candidate 27961) 1 192 (-732) := checked (by decide +kernel)
private theorem s27961x1_2 : Sum (candidate 27961) 193 55 23 := checked (by decide +kernel)
private theorem s27961x0_2 : Sum (candidate 27961) 1 247 (-709) := join (a:=1) (n:=192) (m:=55) (z:=(-732)) (w:=23) s27961x0_1 s27961x1_2
private theorem p27961x0_1 : Sum (page 27961) 0 32 32902 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27961x1_2 : Sum (page 27961) 32 32 (-26502) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27961x0_2 : Sum (page 27961) 0 64 6400 := join (a:=0) (n:=32) (m:=32) (z:=32902) (w:=(-26502)) p27961x0_1 p27961x1_2
private theorem p27961x2_3 : Sum (page 27961) 64 32 (-33864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27961x3_4 : Sum (page 27961) 96 32 24054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27961x4_5 : Sum (page 27961) 128 13 (-6254) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27961x3_5 : Sum (page 27961) 96 45 17800 := join (a:=96) (n:=32) (m:=13) (z:=24054) (w:=(-6254)) p27961x3_4 p27961x4_5
private theorem p27961x2_5 : Sum (page 27961) 64 77 (-16064) := join (a:=64) (n:=32) (m:=45) (z:=(-33864)) (w:=17800) p27961x2_3 p27961x3_5
private theorem p27961x0_5 : Sum (page 27961) 0 141 (-9664) := join (a:=0) (n:=64) (m:=77) (z:=6400) (w:=(-16064)) p27961x0_2 p27961x2_5
private theorem r27961 : Mixed 27961 27962 := rect_one (certify (K:=247) (blocks:=141) (s:=(-709)) (t:=(-9664)) (by decide +kernel) s27961x0_2 p27961x0_5 (by decide +kernel))
private theorem g27961 : Mixed 27962 27967 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s27967x0_1 : Sum (candidate 27967) 1 192 (-655) := checked (by decide +kernel)
private theorem s27967x1_2 : Sum (candidate 27967) 193 55 20 := checked (by decide +kernel)
private theorem s27967x0_2 : Sum (candidate 27967) 1 247 (-635) := join (a:=1) (n:=192) (m:=55) (z:=(-655)) (w:=20) s27967x0_1 s27967x1_2
private theorem p27967x0_1 : Sum (page 27967) 0 32 32923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27967x1_2 : Sum (page 27967) 32 32 (-26538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27967x0_2 : Sum (page 27967) 0 64 6385 := join (a:=0) (n:=32) (m:=32) (z:=32923) (w:=(-26538)) p27967x0_1 p27967x1_2
private theorem p27967x2_3 : Sum (page 27967) 64 32 (-33869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27967x3_4 : Sum (page 27967) 96 32 24046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27967x4_5 : Sum (page 27967) 128 13 (-6300) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27967x3_5 : Sum (page 27967) 96 45 17746 := join (a:=96) (n:=32) (m:=13) (z:=24046) (w:=(-6300)) p27967x3_4 p27967x4_5
private theorem p27967x2_5 : Sum (page 27967) 64 77 (-16123) := join (a:=64) (n:=32) (m:=45) (z:=(-33869)) (w:=17746) p27967x2_3 p27967x3_5
private theorem p27967x0_5 : Sum (page 27967) 0 141 (-9738) := join (a:=0) (n:=64) (m:=77) (z:=6385) (w:=(-16123)) p27967x0_2 p27967x2_5
private theorem r27967 : Mixed 27967 27968 := rect_one (certify (K:=247) (blocks:=141) (s:=(-635)) (t:=(-9738)) (by decide +kernel) s27967x0_2 p27967x0_5 (by decide +kernel))
private theorem g27967 : Mixed 27968 27983 := from_sparse (skip_interval (n:=15) (w:=0x8120418808ca08018081604298080640) (by decide +kernel))
private theorem s27983x0_1 : Sum (candidate 27983) 1 192 (-653) := checked (by decide +kernel)
private theorem s27983x1_2 : Sum (candidate 27983) 193 55 81 := checked (by decide +kernel)
private theorem s27983x0_2 : Sum (candidate 27983) 1 247 (-572) := join (a:=1) (n:=192) (m:=55) (z:=(-653)) (w:=81) s27983x0_1 s27983x1_2
private theorem p27983x0_1 : Sum (page 27983) 0 32 32893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27983x1_2 : Sum (page 27983) 32 32 (-26498) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27983x0_2 : Sum (page 27983) 0 64 6395 := join (a:=0) (n:=32) (m:=32) (z:=32893) (w:=(-26498)) p27983x0_1 p27983x1_2
private theorem p27983x2_3 : Sum (page 27983) 64 32 (-33886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27983x3_4 : Sum (page 27983) 96 32 23953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27983x4_5 : Sum (page 27983) 128 13 (-6263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27983x3_5 : Sum (page 27983) 96 45 17690 := join (a:=96) (n:=32) (m:=13) (z:=23953) (w:=(-6263)) p27983x3_4 p27983x4_5
private theorem p27983x2_5 : Sum (page 27983) 64 77 (-16196) := join (a:=64) (n:=32) (m:=45) (z:=(-33886)) (w:=17690) p27983x2_3 p27983x3_5
private theorem p27983x0_5 : Sum (page 27983) 0 141 (-9801) := join (a:=0) (n:=64) (m:=77) (z:=6395) (w:=(-16196)) p27983x0_2 p27983x2_5
private theorem r27983 : Mixed 27983 27984 := rect_one (certify (K:=247) (blocks:=141) (s:=(-572)) (t:=(-9801)) (by decide +kernel) s27983x0_2 p27983x0_5 (by decide +kernel))
private theorem g27983 : Mixed 27984 27997 := from_sparse (skip_interval (n:=13) (w:=0x40280806080b8081a04018080a10) (by decide +kernel))
private theorem s27997x0_1 : Sum (candidate 27997) 1 192 (-573) := checked (by decide +kernel)
private theorem s27997x1_2 : Sum (candidate 27997) 193 55 48 := checked (by decide +kernel)
private theorem s27997x0_2 : Sum (candidate 27997) 1 247 (-525) := join (a:=1) (n:=192) (m:=55) (z:=(-573)) (w:=48) s27997x0_1 s27997x1_2
private theorem p27997x0_1 : Sum (page 27997) 0 32 32901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27997x1_2 : Sum (page 27997) 32 32 (-26614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27997x0_2 : Sum (page 27997) 0 64 6287 := join (a:=0) (n:=32) (m:=32) (z:=32901) (w:=(-26614)) p27997x0_1 p27997x1_2
private theorem p27997x2_3 : Sum (page 27997) 64 32 (-33821) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27997x3_4 : Sum (page 27997) 96 32 23935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27997x4_5 : Sum (page 27997) 128 13 (-6249) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27997x3_5 : Sum (page 27997) 96 45 17686 := join (a:=96) (n:=32) (m:=13) (z:=23935) (w:=(-6249)) p27997x3_4 p27997x4_5
private theorem p27997x2_5 : Sum (page 27997) 64 77 (-16135) := join (a:=64) (n:=32) (m:=45) (z:=(-33821)) (w:=17686) p27997x2_3 p27997x3_5
private theorem p27997x0_5 : Sum (page 27997) 0 141 (-9848) := join (a:=0) (n:=64) (m:=77) (z:=6287) (w:=(-16135)) p27997x0_2 p27997x2_5
private theorem r27997 : Mixed 27997 27998 := rect_one (certify (K:=247) (blocks:=141) (s:=(-525)) (t:=(-9848)) (by decide +kernel) s27997x0_2 p27997x0_5 (by decide +kernel))
private theorem g27997 : Mixed 27998 28001 := from_sparse (skip_interval (n:=3) (w:=0x803602) (by decide +kernel))
private theorem s28001x0_1 : Sum (candidate 28001) 1 192 (-606) := checked (by decide +kernel)
private theorem s28001x1_2 : Sum (candidate 28001) 193 55 56 := checked (by decide +kernel)
private theorem s28001x0_2 : Sum (candidate 28001) 1 247 (-550) := join (a:=1) (n:=192) (m:=55) (z:=(-606)) (w:=56) s28001x0_1 s28001x1_2
private theorem p28001x0_1 : Sum (page 28001) 0 32 32889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28001x1_2 : Sum (page 28001) 32 32 (-26539) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28001x0_2 : Sum (page 28001) 0 64 6350 := join (a:=0) (n:=32) (m:=32) (z:=32889) (w:=(-26539)) p28001x0_1 p28001x1_2
private theorem p28001x2_3 : Sum (page 28001) 64 32 (-33871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28001x3_4 : Sum (page 28001) 96 32 23954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28001x4_5 : Sum (page 28001) 128 13 (-6256) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28001x3_5 : Sum (page 28001) 96 45 17698 := join (a:=96) (n:=32) (m:=13) (z:=23954) (w:=(-6256)) p28001x3_4 p28001x4_5
private theorem p28001x2_5 : Sum (page 28001) 64 77 (-16173) := join (a:=64) (n:=32) (m:=45) (z:=(-33871)) (w:=17698) p28001x2_3 p28001x3_5
private theorem p28001x0_5 : Sum (page 28001) 0 141 (-9823) := join (a:=0) (n:=64) (m:=77) (z:=6350) (w:=(-16173)) p28001x0_2 p28001x2_5
private theorem r28001 : Mixed 28001 28002 := rect_one (certify (K:=247) (blocks:=141) (s:=(-550)) (t:=(-9823)) (by decide +kernel) s28001x0_2 p28001x0_5 (by decide +kernel))
private theorem g28001 : Mixed 28002 28019 := from_sparse (skip_interval (n:=17) (w:=0x2048400a02368100602128200e02018105202) (by decide +kernel))
private theorem s28019x0_1 : Sum (candidate 28019) 1 192 (-818) := checked (by decide +kernel)
private theorem s28019x1_2 : Sum (candidate 28019) 193 55 30 := checked (by decide +kernel)
private theorem s28019x0_2 : Sum (candidate 28019) 1 247 (-788) := join (a:=1) (n:=192) (m:=55) (z:=(-818)) (w:=30) s28019x0_1 s28019x1_2
private theorem p28019x0_1 : Sum (page 28019) 0 32 32827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28019x1_2 : Sum (page 28019) 32 32 (-26499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28019x0_2 : Sum (page 28019) 0 64 6328 := join (a:=0) (n:=32) (m:=32) (z:=32827) (w:=(-26499)) p28019x0_1 p28019x1_2
private theorem p28019x2_3 : Sum (page 28019) 64 32 (-33726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28019x3_4 : Sum (page 28019) 96 32 24056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28019x4_5 : Sum (page 28019) 128 13 (-6243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28019x3_5 : Sum (page 28019) 96 45 17813 := join (a:=96) (n:=32) (m:=13) (z:=24056) (w:=(-6243)) p28019x3_4 p28019x4_5
private theorem p28019x2_5 : Sum (page 28019) 64 77 (-15913) := join (a:=64) (n:=32) (m:=45) (z:=(-33726)) (w:=17813) p28019x2_3 p28019x3_5
private theorem p28019x0_5 : Sum (page 28019) 0 141 (-9585) := join (a:=0) (n:=64) (m:=77) (z:=6328) (w:=(-15913)) p28019x0_2 p28019x2_5
private theorem r28019 : Mixed 28019 28020 := rect_one (certify (K:=247) (blocks:=141) (s:=(-788)) (t:=(-9585)) (by decide +kernel) s28019x0_2 p28019x0_5 (by decide +kernel))
private theorem g28019 : Mixed 28020 28027 := from_sparse (skip_interval (n:=7) (w:=0x83208018080e04) (by decide +kernel))
private theorem s28027x0_1 : Sum (candidate 28027) 1 192 (-801) := checked (by decide +kernel)
private theorem s28027x1_2 : Sum (candidate 28027) 193 56 (-13) := checked (by decide +kernel)
private theorem s28027x0_2 : Sum (candidate 28027) 1 248 (-814) := join (a:=1) (n:=192) (m:=56) (z:=(-801)) (w:=(-13)) s28027x0_1 s28027x1_2
private theorem p28027x0_1 : Sum (page 28027) 0 32 32897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28027x1_2 : Sum (page 28027) 32 32 (-26523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28027x0_2 : Sum (page 28027) 0 64 6374 := join (a:=0) (n:=32) (m:=32) (z:=32897) (w:=(-26523)) p28027x0_1 p28027x1_2
private theorem p28027x2_3 : Sum (page 28027) 64 32 (-33775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28027x3_4 : Sum (page 28027) 96 32 24036 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28027x4_5 : Sum (page 28027) 128 12 (-10452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28027x3_5 : Sum (page 28027) 96 44 13584 := join (a:=96) (n:=32) (m:=12) (z:=24036) (w:=(-10452)) p28027x3_4 p28027x4_5
private theorem p28027x2_5 : Sum (page 28027) 64 76 (-20191) := join (a:=64) (n:=32) (m:=44) (z:=(-33775)) (w:=13584) p28027x2_3 p28027x3_5
private theorem p28027x0_5 : Sum (page 28027) 0 140 (-13817) := join (a:=0) (n:=64) (m:=76) (z:=6374) (w:=(-20191)) p28027x0_2 p28027x2_5
private theorem r28027 : Mixed 28027 28028 := rect_one (certify (K:=248) (blocks:=140) (s:=(-814)) (t:=(-13817)) (by decide +kernel) s28027x0_2 p28027x0_5 (by decide +kernel))
private theorem g28027 : Mixed 28028 28031 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s28031x0_1 : Sum (candidate 28031) 1 192 (-778) := checked (by decide +kernel)
private theorem s28031x1_2 : Sum (candidate 28031) 193 56 5 := checked (by decide +kernel)
private theorem s28031x0_2 : Sum (candidate 28031) 1 248 (-773) := join (a:=1) (n:=192) (m:=56) (z:=(-778)) (w:=5) s28031x0_1 s28031x1_2
private theorem p28031x0_1 : Sum (page 28031) 0 32 32865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28031x1_2 : Sum (page 28031) 32 32 (-26490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28031x0_2 : Sum (page 28031) 0 64 6375 := join (a:=0) (n:=32) (m:=32) (z:=32865) (w:=(-26490)) p28031x0_1 p28031x1_2
private theorem p28031x2_3 : Sum (page 28031) 64 32 (-33812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28031x3_4 : Sum (page 28031) 96 32 24035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28031x4_5 : Sum (page 28031) 128 12 (-10456) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28031x3_5 : Sum (page 28031) 96 44 13579 := join (a:=96) (n:=32) (m:=12) (z:=24035) (w:=(-10456)) p28031x3_4 p28031x4_5
private theorem p28031x2_5 : Sum (page 28031) 64 76 (-20233) := join (a:=64) (n:=32) (m:=44) (z:=(-33812)) (w:=13579) p28031x2_3 p28031x3_5
private theorem p28031x0_5 : Sum (page 28031) 0 140 (-13858) := join (a:=0) (n:=64) (m:=76) (z:=6375) (w:=(-20233)) p28031x0_2 p28031x2_5
private theorem r28031 : Mixed 28031 28032 := rect_one (certify (K:=248) (blocks:=140) (s:=(-773)) (t:=(-13858)) (by decide +kernel) s28031x0_2 p28031x0_5 (by decide +kernel))
private theorem g28031 : Mixed 28032 28051 := from_sparse (skip_interval (n:=19) (w:=0x80e10018080a040e8080608058086a0404808c280) (by decide +kernel))
private theorem s28051x0_1 : Sum (candidate 28051) 1 192 (-649) := checked (by decide +kernel)
private theorem s28051x1_2 : Sum (candidate 28051) 193 56 (-44) := checked (by decide +kernel)
private theorem s28051x0_2 : Sum (candidate 28051) 1 248 (-693) := join (a:=1) (n:=192) (m:=56) (z:=(-649)) (w:=(-44)) s28051x0_1 s28051x1_2
private theorem p28051x0_1 : Sum (page 28051) 0 32 32849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28051x1_2 : Sum (page 28051) 32 32 (-26477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28051x0_2 : Sum (page 28051) 0 64 6372 := join (a:=0) (n:=32) (m:=32) (z:=32849) (w:=(-26477)) p28051x0_1 p28051x1_2
private theorem p28051x2_3 : Sum (page 28051) 64 32 (-33851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28051x3_4 : Sum (page 28051) 96 32 23970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28051x4_5 : Sum (page 28051) 128 12 (-10429) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28051x3_5 : Sum (page 28051) 96 44 13541 := join (a:=96) (n:=32) (m:=12) (z:=23970) (w:=(-10429)) p28051x3_4 p28051x4_5
private theorem p28051x2_5 : Sum (page 28051) 64 76 (-20310) := join (a:=64) (n:=32) (m:=44) (z:=(-33851)) (w:=13541) p28051x2_3 p28051x3_5
private theorem p28051x0_5 : Sum (page 28051) 0 140 (-13938) := join (a:=0) (n:=64) (m:=76) (z:=6372) (w:=(-20310)) p28051x0_2 p28051x2_5
private theorem r28051 : Mixed 28051 28052 := rect_one (certify (K:=248) (blocks:=140) (s:=(-693)) (t:=(-13938)) (by decide +kernel) s28051x0_2 p28051x0_5 (by decide +kernel))
private theorem g28051 : Mixed 28052 28057 := from_sparse (skip_interval (n:=5) (w:=0x8028083604) (by decide +kernel))
private theorem s28057x0_1 : Sum (candidate 28057) 1 192 (-596) := checked (by decide +kernel)
private theorem s28057x1_2 : Sum (candidate 28057) 193 56 (-67) := checked (by decide +kernel)
private theorem s28057x0_2 : Sum (candidate 28057) 1 248 (-663) := join (a:=1) (n:=192) (m:=56) (z:=(-596)) (w:=(-67)) s28057x0_1 s28057x1_2
private theorem p28057x0_1 : Sum (page 28057) 0 32 32852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28057x1_2 : Sum (page 28057) 32 32 (-26476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28057x0_2 : Sum (page 28057) 0 64 6376 := join (a:=0) (n:=32) (m:=32) (z:=32852) (w:=(-26476)) p28057x0_1 p28057x1_2
private theorem p28057x2_3 : Sum (page 28057) 64 32 (-33838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28057x3_4 : Sum (page 28057) 96 32 23919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28057x4_5 : Sum (page 28057) 128 12 (-10425) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28057x3_5 : Sum (page 28057) 96 44 13494 := join (a:=96) (n:=32) (m:=12) (z:=23919) (w:=(-10425)) p28057x3_4 p28057x4_5
private theorem p28057x2_5 : Sum (page 28057) 64 76 (-20344) := join (a:=64) (n:=32) (m:=44) (z:=(-33838)) (w:=13494) p28057x2_3 p28057x3_5
private theorem p28057x0_5 : Sum (page 28057) 0 140 (-13968) := join (a:=0) (n:=64) (m:=76) (z:=6376) (w:=(-20344)) p28057x0_2 p28057x2_5
private theorem r28057 : Mixed 28057 28058 := rect_one (certify (K:=248) (blocks:=140) (s:=(-663)) (t:=(-13968)) (by decide +kernel) s28057x0_2 p28057x0_5 (by decide +kernel))
private theorem g28057 : Mixed 28058 28069 := from_sparse (skip_interval (n:=11) (w:=0x101a02018800e02058100602) (by decide +kernel))
private theorem s28069x0_1 : Sum (candidate 28069) 1 192 (-639) := checked (by decide +kernel)
private theorem s28069x1_2 : Sum (candidate 28069) 193 56 (-90) := checked (by decide +kernel)
private theorem s28069x0_2 : Sum (candidate 28069) 1 248 (-729) := join (a:=1) (n:=192) (m:=56) (z:=(-639)) (w:=(-90)) s28069x0_1 s28069x1_2
private theorem p28069x0_1 : Sum (page 28069) 0 32 32798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28069x1_2 : Sum (page 28069) 32 32 (-26415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28069x0_2 : Sum (page 28069) 0 64 6383 := join (a:=0) (n:=32) (m:=32) (z:=32798) (w:=(-26415)) p28069x0_1 p28069x1_2
private theorem p28069x2_3 : Sum (page 28069) 64 32 (-33786) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28069x3_4 : Sum (page 28069) 96 32 23933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28069x4_5 : Sum (page 28069) 128 12 (-10432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28069x3_5 : Sum (page 28069) 96 44 13501 := join (a:=96) (n:=32) (m:=12) (z:=23933) (w:=(-10432)) p28069x3_4 p28069x4_5
private theorem p28069x2_5 : Sum (page 28069) 64 76 (-20285) := join (a:=64) (n:=32) (m:=44) (z:=(-33786)) (w:=13501) p28069x2_3 p28069x3_5
private theorem p28069x0_5 : Sum (page 28069) 0 140 (-13902) := join (a:=0) (n:=64) (m:=76) (z:=6383) (w:=(-20285)) p28069x0_2 p28069x2_5
private theorem r28069 : Mixed 28069 28070 := rect_one (certify (K:=248) (blocks:=140) (s:=(-729)) (t:=(-13902)) (by decide +kernel) s28069x0_2 p28069x0_5 (by decide +kernel))
private theorem g28069 : Mixed 28070 28081 := from_sparse (skip_interval (n:=11) (w:=0x405602018103202218201202) (by decide +kernel))
private theorem s28081x0_1 : Sum (candidate 28081) 1 192 (-541) := checked (by decide +kernel)
private theorem s28081x1_2 : Sum (candidate 28081) 193 56 (-152) := checked (by decide +kernel)
private theorem s28081x0_2 : Sum (candidate 28081) 1 248 (-693) := join (a:=1) (n:=192) (m:=56) (z:=(-541)) (w:=(-152)) s28081x0_1 s28081x1_2
private theorem p28081x0_1 : Sum (page 28081) 0 32 32802 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28081x1_2 : Sum (page 28081) 32 32 (-26418) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28081x0_2 : Sum (page 28081) 0 64 6384 := join (a:=0) (n:=32) (m:=32) (z:=32802) (w:=(-26418)) p28081x0_1 p28081x1_2
private theorem p28081x2_3 : Sum (page 28081) 64 32 (-33687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28081x3_4 : Sum (page 28081) 96 32 23827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28081x4_5 : Sum (page 28081) 128 12 (-10462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28081x3_5 : Sum (page 28081) 96 44 13365 := join (a:=96) (n:=32) (m:=12) (z:=23827) (w:=(-10462)) p28081x3_4 p28081x4_5
private theorem p28081x2_5 : Sum (page 28081) 64 76 (-20322) := join (a:=64) (n:=32) (m:=44) (z:=(-33687)) (w:=13365) p28081x2_3 p28081x3_5
private theorem p28081x0_5 : Sum (page 28081) 0 140 (-13938) := join (a:=0) (n:=64) (m:=76) (z:=6384) (w:=(-20322)) p28081x0_2 p28081x2_5
private theorem r28081 : Mixed 28081 28082 := rect_one (certify (K:=248) (blocks:=140) (s:=(-693)) (t:=(-13938)) (by decide +kernel) s28081x0_2 p28081x0_5 (by decide +kernel))
private theorem g28081 : Mixed 28082 28087 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s28087x0_1 : Sum (candidate 28087) 1 192 (-572) := checked (by decide +kernel)
private theorem s28087x1_2 : Sum (candidate 28087) 193 56 (-156) := checked (by decide +kernel)
private theorem s28087x0_2 : Sum (candidate 28087) 1 248 (-728) := join (a:=1) (n:=192) (m:=56) (z:=(-572)) (w:=(-156)) s28087x0_1 s28087x1_2
private theorem p28087x0_1 : Sum (page 28087) 0 32 32763 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28087x1_2 : Sum (page 28087) 32 32 (-26381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28087x0_2 : Sum (page 28087) 0 64 6382 := join (a:=0) (n:=32) (m:=32) (z:=32763) (w:=(-26381)) p28087x0_1 p28087x1_2
private theorem p28087x2_3 : Sum (page 28087) 64 32 (-33699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28087x3_4 : Sum (page 28087) 96 32 23865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28087x4_5 : Sum (page 28087) 128 12 (-10451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28087x3_5 : Sum (page 28087) 96 44 13414 := join (a:=96) (n:=32) (m:=12) (z:=23865) (w:=(-10451)) p28087x3_4 p28087x4_5
private theorem p28087x2_5 : Sum (page 28087) 64 76 (-20285) := join (a:=64) (n:=32) (m:=44) (z:=(-33699)) (w:=13414) p28087x2_3 p28087x3_5
private theorem p28087x0_5 : Sum (page 28087) 0 140 (-13903) := join (a:=0) (n:=64) (m:=76) (z:=6382) (w:=(-20285)) p28087x0_2 p28087x2_5
private theorem r28087 : Mixed 28087 28088 := rect_one (certify (K:=248) (blocks:=140) (s:=(-728)) (t:=(-13903)) (by decide +kernel) s28087x0_2 p28087x0_5 (by decide +kernel))
private theorem g28087 : Mixed 28088 28097 := from_sparse (skip_interval (n:=9) (w:=0x40018081a04038081208) (by decide +kernel))
private theorem s28097x0_1 : Sum (candidate 28097) 1 192 (-623) := checked (by decide +kernel)
private theorem s28097x1_2 : Sum (candidate 28097) 193 56 (-122) := checked (by decide +kernel)
private theorem s28097x0_2 : Sum (candidate 28097) 1 248 (-745) := join (a:=1) (n:=192) (m:=56) (z:=(-623)) (w:=(-122)) s28097x0_1 s28097x1_2
private theorem p28097x0_1 : Sum (page 28097) 0 32 32758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28097x1_2 : Sum (page 28097) 32 32 (-26452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28097x0_2 : Sum (page 28097) 0 64 6306 := join (a:=0) (n:=32) (m:=32) (z:=32758) (w:=(-26452)) p28097x0_1 p28097x1_2
private theorem p28097x2_3 : Sum (page 28097) 64 32 (-33689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28097x3_4 : Sum (page 28097) 96 32 23942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28097x4_5 : Sum (page 28097) 128 12 (-10445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28097x3_5 : Sum (page 28097) 96 44 13497 := join (a:=96) (n:=32) (m:=12) (z:=23942) (w:=(-10445)) p28097x3_4 p28097x4_5
private theorem p28097x2_5 : Sum (page 28097) 64 76 (-20192) := join (a:=64) (n:=32) (m:=44) (z:=(-33689)) (w:=13497) p28097x2_3 p28097x3_5
private theorem p28097x0_5 : Sum (page 28097) 0 140 (-13886) := join (a:=0) (n:=64) (m:=76) (z:=6306) (w:=(-20192)) p28097x0_2 p28097x2_5
private theorem r28097 : Mixed 28097 28098 := rect_one (certify (K:=248) (blocks:=140) (s:=(-745)) (t:=(-13886)) (by decide +kernel) s28097x0_2 p28097x0_5 (by decide +kernel))
private theorem g28097 : Mixed 28098 28099 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s28099x0_1 : Sum (candidate 28099) 1 192 (-642) := checked (by decide +kernel)
private theorem s28099x1_2 : Sum (candidate 28099) 193 56 (-128) := checked (by decide +kernel)
private theorem s28099x0_2 : Sum (candidate 28099) 1 248 (-770) := join (a:=1) (n:=192) (m:=56) (z:=(-642)) (w:=(-128)) s28099x0_1 s28099x1_2
private theorem p28099x0_1 : Sum (page 28099) 0 32 32766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28099x1_2 : Sum (page 28099) 32 32 (-26459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28099x0_2 : Sum (page 28099) 0 64 6307 := join (a:=0) (n:=32) (m:=32) (z:=32766) (w:=(-26459)) p28099x0_1 p28099x1_2
private theorem p28099x2_3 : Sum (page 28099) 64 32 (-33723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28099x3_4 : Sum (page 28099) 96 32 23969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28099x4_5 : Sum (page 28099) 128 12 (-10414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28099x3_5 : Sum (page 28099) 96 44 13555 := join (a:=96) (n:=32) (m:=12) (z:=23969) (w:=(-10414)) p28099x3_4 p28099x4_5
private theorem p28099x2_5 : Sum (page 28099) 64 76 (-20168) := join (a:=64) (n:=32) (m:=44) (z:=(-33723)) (w:=13555) p28099x2_3 p28099x3_5
private theorem p28099x0_5 : Sum (page 28099) 0 140 (-13861) := join (a:=0) (n:=64) (m:=76) (z:=6307) (w:=(-20168)) p28099x0_2 p28099x2_5
private theorem r28099 : Mixed 28099 28100 := rect_one (certify (K:=248) (blocks:=140) (s:=(-770)) (t:=(-13861)) (by decide +kernel) s28099x0_2 p28099x0_5 (by decide +kernel))
private theorem g28099 : Mixed 28100 28109 := from_sparse (skip_interval (n:=9) (w:=0x4288080a084e8080604) (by decide +kernel))
private theorem s28109x0_1 : Sum (candidate 28109) 1 192 (-716) := checked (by decide +kernel)
private theorem s28109x1_2 : Sum (candidate 28109) 193 56 (-55) := checked (by decide +kernel)
private theorem s28109x0_2 : Sum (candidate 28109) 1 248 (-771) := join (a:=1) (n:=192) (m:=56) (z:=(-716)) (w:=(-55)) s28109x0_1 s28109x1_2
private theorem p28109x0_1 : Sum (page 28109) 0 32 32731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28109x1_2 : Sum (page 28109) 32 32 (-26424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28109x0_2 : Sum (page 28109) 0 64 6307 := join (a:=0) (n:=32) (m:=32) (z:=32731) (w:=(-26424)) p28109x0_1 p28109x1_2
private theorem p28109x2_3 : Sum (page 28109) 64 32 (-33685) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28109x3_4 : Sum (page 28109) 96 32 23949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28109x4_5 : Sum (page 28109) 128 12 (-10431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28109x3_5 : Sum (page 28109) 96 44 13518 := join (a:=96) (n:=32) (m:=12) (z:=23949) (w:=(-10431)) p28109x3_4 p28109x4_5
private theorem p28109x2_5 : Sum (page 28109) 64 76 (-20167) := join (a:=64) (n:=32) (m:=44) (z:=(-33685)) (w:=13518) p28109x2_3 p28109x3_5
private theorem p28109x0_5 : Sum (page 28109) 0 140 (-13860) := join (a:=0) (n:=64) (m:=76) (z:=6307) (w:=(-20167)) p28109x0_2 p28109x2_5
private theorem r28109 : Mixed 28109 28110 := rect_one (certify (K:=248) (blocks:=140) (s:=(-771)) (t:=(-13860)) (by decide +kernel) s28109x0_2 p28109x0_5 (by decide +kernel))
private theorem g28109 : Mixed 28110 28111 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s28111x0_1 : Sum (candidate 28111) 1 192 (-731) := checked (by decide +kernel)
private theorem s28111x1_2 : Sum (candidate 28111) 193 56 (-68) := checked (by decide +kernel)
private theorem s28111x0_2 : Sum (candidate 28111) 1 248 (-799) := join (a:=1) (n:=192) (m:=56) (z:=(-731)) (w:=(-68)) s28111x0_1 s28111x1_2
private theorem p28111x0_1 : Sum (page 28111) 0 32 32720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28111x1_2 : Sum (page 28111) 32 32 (-26371) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28111x0_2 : Sum (page 28111) 0 64 6349 := join (a:=0) (n:=32) (m:=32) (z:=32720) (w:=(-26371)) p28111x0_1 p28111x1_2
private theorem p28111x2_3 : Sum (page 28111) 64 32 (-33700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28111x3_4 : Sum (page 28111) 96 32 23944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28111x4_5 : Sum (page 28111) 128 12 (-10425) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28111x3_5 : Sum (page 28111) 96 44 13519 := join (a:=96) (n:=32) (m:=12) (z:=23944) (w:=(-10425)) p28111x3_4 p28111x4_5
private theorem p28111x2_5 : Sum (page 28111) 64 76 (-20181) := join (a:=64) (n:=32) (m:=44) (z:=(-33700)) (w:=13519) p28111x2_3 p28111x3_5
private theorem p28111x0_5 : Sum (page 28111) 0 140 (-13832) := join (a:=0) (n:=64) (m:=76) (z:=6349) (w:=(-20181)) p28111x0_2 p28111x2_5
private theorem r28111 : Mixed 28111 28112 := rect_one (certify (K:=248) (blocks:=140) (s:=(-799)) (t:=(-13832)) (by decide +kernel) s28111x0_2 p28111x0_5 (by decide +kernel))
private theorem g28111 : Mixed 28112 28123 := from_sparse (skip_interval (n:=11) (w:=0x87a08018083e04028080610) (by decide +kernel))
private theorem s28123x0_1 : Sum (candidate 28123) 1 192 (-742) := checked (by decide +kernel)
private theorem s28123x1_2 : Sum (candidate 28123) 193 56 (-37) := checked (by decide +kernel)
private theorem s28123x0_2 : Sum (candidate 28123) 1 248 (-779) := join (a:=1) (n:=192) (m:=56) (z:=(-742)) (w:=(-37)) s28123x0_1 s28123x1_2
private theorem p28123x0_1 : Sum (page 28123) 0 32 32752 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28123x1_2 : Sum (page 28123) 32 32 (-26331) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28123x0_2 : Sum (page 28123) 0 64 6421 := join (a:=0) (n:=32) (m:=32) (z:=32752) (w:=(-26331)) p28123x0_1 p28123x1_2
private theorem p28123x2_3 : Sum (page 28123) 64 32 (-33781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28123x3_4 : Sum (page 28123) 96 32 23927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28123x4_5 : Sum (page 28123) 128 12 (-10419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28123x3_5 : Sum (page 28123) 96 44 13508 := join (a:=96) (n:=32) (m:=12) (z:=23927) (w:=(-10419)) p28123x3_4 p28123x4_5
private theorem p28123x2_5 : Sum (page 28123) 64 76 (-20273) := join (a:=64) (n:=32) (m:=44) (z:=(-33781)) (w:=13508) p28123x2_3 p28123x3_5
private theorem p28123x0_5 : Sum (page 28123) 0 140 (-13852) := join (a:=0) (n:=64) (m:=76) (z:=6421) (w:=(-20273)) p28123x0_2 p28123x2_5
private theorem r28123 : Mixed 28123 28124 := rect_one (certify (K:=248) (blocks:=140) (s:=(-779)) (t:=(-13852)) (by decide +kernel) s28123x0_2 p28123x0_5 (by decide +kernel))
private theorem g28123 : Mixed 28124 28151 := from_sparse (skip_interval (n:=27) (w:=0x80604038080a1004808d604098080608028080e04018082e20058081204) (by decide +kernel))
private theorem s28151x0_1 : Sum (candidate 28151) 1 192 (-583) := checked (by decide +kernel)
private theorem s28151x1_2 : Sum (candidate 28151) 193 55 (-65) := checked (by decide +kernel)
private theorem s28151x0_2 : Sum (candidate 28151) 1 247 (-648) := join (a:=1) (n:=192) (m:=55) (z:=(-583)) (w:=(-65)) s28151x0_1 s28151x1_2
private theorem p28151x0_1 : Sum (page 28151) 0 32 32714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28151x1_2 : Sum (page 28151) 32 32 (-26379) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28151x0_2 : Sum (page 28151) 0 64 6335 := join (a:=0) (n:=32) (m:=32) (z:=32714) (w:=(-26379)) p28151x0_1 p28151x1_2
private theorem p28151x2_3 : Sum (page 28151) 64 32 (-33668) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28151x3_4 : Sum (page 28151) 96 32 23820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28151x4_5 : Sum (page 28151) 128 12 (-10411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28151x3_5 : Sum (page 28151) 96 44 13409 := join (a:=96) (n:=32) (m:=12) (z:=23820) (w:=(-10411)) p28151x3_4 p28151x4_5
private theorem p28151x2_5 : Sum (page 28151) 64 76 (-20259) := join (a:=64) (n:=32) (m:=44) (z:=(-33668)) (w:=13409) p28151x2_3 p28151x3_5
private theorem p28151x0_5 : Sum (page 28151) 0 140 (-13924) := join (a:=0) (n:=64) (m:=76) (z:=6335) (w:=(-20259)) p28151x0_2 p28151x2_5
private theorem r28151 : Mixed 28151 28152 := rect_one (certify (K:=247) (blocks:=140) (s:=(-648)) (t:=(-13924)) (by decide +kernel) s28151x0_2 p28151x0_5 (by decide +kernel))
private theorem g28151 : Mixed 28152 28163 := from_sparse (skip_interval (n:=11) (w:=0x836370e8084a04018085e08) (by decide +kernel))
private theorem s28163x0_1 : Sum (candidate 28163) 1 192 (-667) := checked (by decide +kernel)
private theorem s28163x1_2 : Sum (candidate 28163) 193 55 (-92) := checked (by decide +kernel)
private theorem s28163x0_2 : Sum (candidate 28163) 1 247 (-759) := join (a:=1) (n:=192) (m:=55) (z:=(-667)) (w:=(-92)) s28163x0_1 s28163x1_2
private theorem p28163x0_1 : Sum (page 28163) 0 32 32652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28163x1_2 : Sum (page 28163) 32 32 (-26342) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28163x0_2 : Sum (page 28163) 0 64 6310 := join (a:=0) (n:=32) (m:=32) (z:=32652) (w:=(-26342)) p28163x0_1 p28163x1_2
private theorem p28163x2_3 : Sum (page 28163) 64 32 (-33568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28163x3_4 : Sum (page 28163) 96 32 23820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28163x4_5 : Sum (page 28163) 128 12 (-10375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28163x3_5 : Sum (page 28163) 96 44 13445 := join (a:=96) (n:=32) (m:=12) (z:=23820) (w:=(-10375)) p28163x3_4 p28163x4_5
private theorem p28163x2_5 : Sum (page 28163) 64 76 (-20123) := join (a:=64) (n:=32) (m:=44) (z:=(-33568)) (w:=13445) p28163x2_3 p28163x3_5
private theorem p28163x0_5 : Sum (page 28163) 0 140 (-13813) := join (a:=0) (n:=64) (m:=76) (z:=6310) (w:=(-20123)) p28163x0_2 p28163x2_5
private theorem r28163 : Mixed 28163 28164 := rect_one (certify (K:=247) (blocks:=140) (s:=(-759)) (t:=(-13813)) (by decide +kernel) s28163x0_2 p28163x0_5 (by decide +kernel))
private theorem g28163 : Mixed 28164 28181 := from_sparse (skip_interval (n:=17) (w:=0x40480826100c8080604058082208018080a04) (by decide +kernel))
private theorem s28181x0_1 : Sum (candidate 28181) 1 192 (-670) := checked (by decide +kernel)
private theorem s28181x1_2 : Sum (candidate 28181) 193 55 (-74) := checked (by decide +kernel)
private theorem s28181x0_2 : Sum (candidate 28181) 1 247 (-744) := join (a:=1) (n:=192) (m:=55) (z:=(-670)) (w:=(-74)) s28181x0_1 s28181x1_2
private theorem p28181x0_1 : Sum (page 28181) 0 32 32672 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28181x1_2 : Sum (page 28181) 32 32 (-26414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28181x0_2 : Sum (page 28181) 0 64 6258 := join (a:=0) (n:=32) (m:=32) (z:=32672) (w:=(-26414)) p28181x0_1 p28181x1_2
private theorem p28181x2_3 : Sum (page 28181) 64 32 (-33536) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28181x3_4 : Sum (page 28181) 96 32 23856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28181x4_5 : Sum (page 28181) 128 12 (-10406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28181x3_5 : Sum (page 28181) 96 44 13450 := join (a:=96) (n:=32) (m:=12) (z:=23856) (w:=(-10406)) p28181x3_4 p28181x4_5
private theorem p28181x2_5 : Sum (page 28181) 64 76 (-20086) := join (a:=64) (n:=32) (m:=44) (z:=(-33536)) (w:=13450) p28181x2_3 p28181x3_5
private theorem p28181x0_5 : Sum (page 28181) 0 140 (-13828) := join (a:=0) (n:=64) (m:=76) (z:=6258) (w:=(-20086)) p28181x0_2 p28181x2_5
private theorem r28181 : Mixed 28181 28182 := rect_one (certify (K:=247) (blocks:=140) (s:=(-744)) (t:=(-13828)) (by decide +kernel) s28181x0_2 p28181x0_5 (by decide +kernel))
private theorem g28181 : Mixed 28182 28183 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s28183x0_1 : Sum (candidate 28183) 1 192 (-690) := checked (by decide +kernel)
private theorem s28183x1_2 : Sum (candidate 28183) 193 55 (-89) := checked (by decide +kernel)
private theorem s28183x0_2 : Sum (candidate 28183) 1 247 (-779) := join (a:=1) (n:=192) (m:=55) (z:=(-690)) (w:=(-89)) s28183x0_1 s28183x1_2
private theorem p28183x0_1 : Sum (page 28183) 0 32 32679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28183x1_2 : Sum (page 28183) 32 32 (-26388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28183x0_2 : Sum (page 28183) 0 64 6291 := join (a:=0) (n:=32) (m:=32) (z:=32679) (w:=(-26388)) p28183x0_1 p28183x1_2
private theorem p28183x2_3 : Sum (page 28183) 64 32 (-33531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28183x3_4 : Sum (page 28183) 96 32 23862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28183x4_5 : Sum (page 28183) 128 12 (-10415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28183x3_5 : Sum (page 28183) 96 44 13447 := join (a:=96) (n:=32) (m:=12) (z:=23862) (w:=(-10415)) p28183x3_4 p28183x4_5
private theorem p28183x2_5 : Sum (page 28183) 64 76 (-20084) := join (a:=64) (n:=32) (m:=44) (z:=(-33531)) (w:=13447) p28183x2_3 p28183x3_5
private theorem p28183x0_5 : Sum (page 28183) 0 140 (-13793) := join (a:=0) (n:=64) (m:=76) (z:=6291) (w:=(-20084)) p28183x0_2 p28183x2_5
private theorem r28183 : Mixed 28183 28184 := rect_one (certify (K:=247) (blocks:=140) (s:=(-779)) (t:=(-13793)) (by decide +kernel) s28183x0_2 p28183x0_5 (by decide +kernel))
private theorem g28183 : Mixed 28184 28201 := from_sparse (skip_interval (n:=17) (w:=0x851808120402808f220018080e04238080608) (by decide +kernel))
private theorem s28201x0_1 : Sum (candidate 28201) 1 192 (-706) := checked (by decide +kernel)
private theorem s28201x1_2 : Sum (candidate 28201) 193 55 (-110) := checked (by decide +kernel)
private theorem s28201x0_2 : Sum (candidate 28201) 1 247 (-816) := join (a:=1) (n:=192) (m:=55) (z:=(-706)) (w:=(-110)) s28201x0_1 s28201x1_2
private theorem p28201x0_1 : Sum (page 28201) 0 32 32612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28201x1_2 : Sum (page 28201) 32 32 (-26238) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28201x0_2 : Sum (page 28201) 0 64 6374 := join (a:=0) (n:=32) (m:=32) (z:=32612) (w:=(-26238)) p28201x0_1 p28201x1_2
private theorem p28201x2_3 : Sum (page 28201) 64 32 (-33609) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28201x3_4 : Sum (page 28201) 96 32 23870 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28201x4_5 : Sum (page 28201) 128 12 (-10391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28201x3_5 : Sum (page 28201) 96 44 13479 := join (a:=96) (n:=32) (m:=12) (z:=23870) (w:=(-10391)) p28201x3_4 p28201x4_5
private theorem p28201x2_5 : Sum (page 28201) 64 76 (-20130) := join (a:=64) (n:=32) (m:=44) (z:=(-33609)) (w:=13479) p28201x2_3 p28201x3_5
private theorem p28201x0_5 : Sum (page 28201) 0 140 (-13756) := join (a:=0) (n:=64) (m:=76) (z:=6374) (w:=(-20130)) p28201x0_2 p28201x2_5
private theorem r28201 : Mixed 28201 28202 := rect_one (certify (K:=247) (blocks:=140) (s:=(-816)) (t:=(-13756)) (by decide +kernel) s28201x0_2 p28201x0_5 (by decide +kernel))
private theorem g28201 : Mixed 28202 28211 := from_sparse (skip_interval (n:=9) (w:=0x2018408602028100602) (by decide +kernel))
private theorem s28211x0_1 : Sum (candidate 28211) 1 192 (-560) := checked (by decide +kernel)
private theorem s28211x1_2 : Sum (candidate 28211) 193 55 (-195) := checked (by decide +kernel)
private theorem s28211x0_2 : Sum (candidate 28211) 1 247 (-755) := join (a:=1) (n:=192) (m:=55) (z:=(-560)) (w:=(-195)) s28211x0_1 s28211x1_2
private theorem p28211x0_1 : Sum (page 28211) 0 32 32627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28211x1_2 : Sum (page 28211) 32 32 (-26300) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28211x0_2 : Sum (page 28211) 0 64 6327 := join (a:=0) (n:=32) (m:=32) (z:=32627) (w:=(-26300)) p28211x0_1 p28211x1_2
private theorem p28211x2_3 : Sum (page 28211) 64 32 (-33608) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28211x3_4 : Sum (page 28211) 96 32 23845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28211x4_5 : Sum (page 28211) 128 12 (-10381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28211x3_5 : Sum (page 28211) 96 44 13464 := join (a:=96) (n:=32) (m:=12) (z:=23845) (w:=(-10381)) p28211x3_4 p28211x4_5
private theorem p28211x2_5 : Sum (page 28211) 64 76 (-20144) := join (a:=64) (n:=32) (m:=44) (z:=(-33608)) (w:=13464) p28211x2_3 p28211x3_5
private theorem p28211x0_5 : Sum (page 28211) 0 140 (-13817) := join (a:=0) (n:=64) (m:=76) (z:=6327) (w:=(-20144)) p28211x0_2 p28211x2_5
private theorem r28211 : Mixed 28211 28212 := rect_one (certify (K:=247) (blocks:=140) (s:=(-755)) (t:=(-13817)) (by decide +kernel) s28211x0_2 p28211x0_5 (by decide +kernel))
private theorem g28211 : Mixed 28212 28219 := from_sparse (skip_interval (n:=7) (w:=0x80e080d808b204) (by decide +kernel))
private theorem s28219x0_1 : Sum (candidate 28219) 1 192 (-610) := checked (by decide +kernel)
private theorem s28219x1_2 : Sum (candidate 28219) 193 55 (-213) := checked (by decide +kernel)
private theorem s28219x0_2 : Sum (candidate 28219) 1 247 (-823) := join (a:=1) (n:=192) (m:=55) (z:=(-610)) (w:=(-213)) s28219x0_1 s28219x1_2
private theorem p28219x0_1 : Sum (page 28219) 0 32 32625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28219x1_2 : Sum (page 28219) 32 32 (-26350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28219x0_2 : Sum (page 28219) 0 64 6275 := join (a:=0) (n:=32) (m:=32) (z:=32625) (w:=(-26350)) p28219x0_1 p28219x1_2
private theorem p28219x2_3 : Sum (page 28219) 64 32 (-33526) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28219x3_4 : Sum (page 28219) 96 32 23890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28219x4_5 : Sum (page 28219) 128 12 (-10388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28219x3_5 : Sum (page 28219) 96 44 13502 := join (a:=96) (n:=32) (m:=12) (z:=23890) (w:=(-10388)) p28219x3_4 p28219x4_5
private theorem p28219x2_5 : Sum (page 28219) 64 76 (-20024) := join (a:=64) (n:=32) (m:=44) (z:=(-33526)) (w:=13502) p28219x2_3 p28219x3_5
private theorem p28219x0_5 : Sum (page 28219) 0 140 (-13749) := join (a:=0) (n:=64) (m:=76) (z:=6275) (w:=(-20024)) p28219x0_2 p28219x2_5
private theorem r28219 : Mixed 28219 28220 := rect_one (certify (K:=247) (blocks:=140) (s:=(-823)) (t:=(-13749)) (by decide +kernel) s28219x0_2 p28219x0_5 (by decide +kernel))
private theorem g28219 : Mixed 28220 28229 := from_sparse (skip_interval (n:=9) (w:=0x4018083240538080604) (by decide +kernel))
private theorem s28229x0_1 : Sum (candidate 28229) 1 192 (-613) := checked (by decide +kernel)
private theorem s28229x1_2 : Sum (candidate 28229) 193 55 (-167) := checked (by decide +kernel)
private theorem s28229x0_2 : Sum (candidate 28229) 1 247 (-780) := join (a:=1) (n:=192) (m:=55) (z:=(-613)) (w:=(-167)) s28229x0_1 s28229x1_2
private theorem p28229x0_1 : Sum (page 28229) 0 32 32644 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28229x1_2 : Sum (page 28229) 32 32 (-26264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28229x0_2 : Sum (page 28229) 0 64 6380 := join (a:=0) (n:=32) (m:=32) (z:=32644) (w:=(-26264)) p28229x0_1 p28229x1_2
private theorem p28229x2_3 : Sum (page 28229) 64 32 (-33584) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28229x3_4 : Sum (page 28229) 96 32 23805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28229x4_5 : Sum (page 28229) 128 12 (-10393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28229x3_5 : Sum (page 28229) 96 44 13412 := join (a:=96) (n:=32) (m:=12) (z:=23805) (w:=(-10393)) p28229x3_4 p28229x4_5
private theorem p28229x2_5 : Sum (page 28229) 64 76 (-20172) := join (a:=64) (n:=32) (m:=44) (z:=(-33584)) (w:=13412) p28229x2_3 p28229x3_5
private theorem p28229x0_5 : Sum (page 28229) 0 140 (-13792) := join (a:=0) (n:=64) (m:=76) (z:=6380) (w:=(-20172)) p28229x0_2 p28229x2_5
private theorem r28229 : Mixed 28229 28230 := rect_one (certify (K:=247) (blocks:=140) (s:=(-780)) (t:=(-13792)) (by decide +kernel) s28229x0_2 p28229x0_5 (by decide +kernel))
private theorem g28229 : Mixed 28230 28277 := from_sparse (skip_interval (n:=47) (w:=0x100602188402202288102e020282006021d8100e02018800a02098101202068205e02018107a020f8400602058100a02048200e02) (by decide +kernel))
private theorem s28277x0_1 : Sum (candidate 28277) 1 192 (-585) := checked (by decide +kernel)
private theorem s28277x1_2 : Sum (candidate 28277) 193 54 (-79) := checked (by decide +kernel)
private theorem s28277x0_2 : Sum (candidate 28277) 1 246 (-664) := join (a:=1) (n:=192) (m:=54) (z:=(-585)) (w:=(-79)) s28277x0_1 s28277x1_2
private theorem p28277x0_1 : Sum (page 28277) 0 32 32541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28277x1_2 : Sum (page 28277) 32 32 (-26270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28277x0_2 : Sum (page 28277) 0 64 6271 := join (a:=0) (n:=32) (m:=32) (z:=32541) (w:=(-26270)) p28277x0_1 p28277x1_2
private theorem p28277x2_3 : Sum (page 28277) 64 32 (-33581) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28277x3_4 : Sum (page 28277) 96 32 23793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28277x4_5 : Sum (page 28277) 128 12 (-10332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28277x3_5 : Sum (page 28277) 96 44 13461 := join (a:=96) (n:=32) (m:=12) (z:=23793) (w:=(-10332)) p28277x3_4 p28277x4_5
private theorem p28277x2_5 : Sum (page 28277) 64 76 (-20120) := join (a:=64) (n:=32) (m:=44) (z:=(-33581)) (w:=13461) p28277x2_3 p28277x3_5
private theorem p28277x0_5 : Sum (page 28277) 0 140 (-13849) := join (a:=0) (n:=64) (m:=76) (z:=6271) (w:=(-20120)) p28277x0_2 p28277x2_5
private theorem r28277 : Mixed 28277 28278 := rect_one (certify (K:=246) (blocks:=140) (s:=(-664)) (t:=(-13849)) (by decide +kernel) s28277x0_2 p28277x0_5 (by decide +kernel))
private theorem g28277 : Mixed 28278 28279 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s28279x0_1 : Sum (candidate 28279) 1 192 (-523) := checked (by decide +kernel)
private theorem s28279x1_2 : Sum (candidate 28279) 193 54 (-109) := checked (by decide +kernel)
private theorem s28279x0_2 : Sum (candidate 28279) 1 246 (-632) := join (a:=1) (n:=192) (m:=54) (z:=(-523)) (w:=(-109)) s28279x0_1 s28279x1_2
private theorem p28279x0_1 : Sum (page 28279) 0 32 32514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28279x1_2 : Sum (page 28279) 32 32 (-26239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28279x0_2 : Sum (page 28279) 0 64 6275 := join (a:=0) (n:=32) (m:=32) (z:=32514) (w:=(-26239)) p28279x0_1 p28279x1_2
private theorem p28279x2_3 : Sum (page 28279) 64 32 (-33572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28279x3_4 : Sum (page 28279) 96 32 23746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28279x4_5 : Sum (page 28279) 128 12 (-10330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28279x3_5 : Sum (page 28279) 96 44 13416 := join (a:=96) (n:=32) (m:=12) (z:=23746) (w:=(-10330)) p28279x3_4 p28279x4_5
private theorem p28279x2_5 : Sum (page 28279) 64 76 (-20156) := join (a:=64) (n:=32) (m:=44) (z:=(-33572)) (w:=13416) p28279x2_3 p28279x3_5
private theorem p28279x0_5 : Sum (page 28279) 0 140 (-13881) := join (a:=0) (n:=64) (m:=76) (z:=6275) (w:=(-20156)) p28279x0_2 p28279x2_5
private theorem r28279 : Mixed 28279 28280 := rect_one (certify (K:=246) (blocks:=140) (s:=(-632)) (t:=(-13881)) (by decide +kernel) s28279x0_2 p28279x0_5 (by decide +kernel))
private theorem g28279 : Mixed 28280 28283 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s28283x0_1 : Sum (candidate 28283) 1 192 (-559) := checked (by decide +kernel)
private theorem s28283x1_2 : Sum (candidate 28283) 193 54 (-162) := checked (by decide +kernel)
private theorem s28283x0_2 : Sum (candidate 28283) 1 246 (-721) := join (a:=1) (n:=192) (m:=54) (z:=(-559)) (w:=(-162)) s28283x0_1 s28283x1_2
private theorem p28283x0_1 : Sum (page 28283) 0 32 32575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28283x1_2 : Sum (page 28283) 32 32 (-26311) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28283x0_2 : Sum (page 28283) 0 64 6264 := join (a:=0) (n:=32) (m:=32) (z:=32575) (w:=(-26311)) p28283x0_1 p28283x1_2
private theorem p28283x2_3 : Sum (page 28283) 64 32 (-33512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28283x3_4 : Sum (page 28283) 96 32 23794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28283x4_5 : Sum (page 28283) 128 12 (-10338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28283x3_5 : Sum (page 28283) 96 44 13456 := join (a:=96) (n:=32) (m:=12) (z:=23794) (w:=(-10338)) p28283x3_4 p28283x4_5
private theorem p28283x2_5 : Sum (page 28283) 64 76 (-20056) := join (a:=64) (n:=32) (m:=44) (z:=(-33512)) (w:=13456) p28283x2_3 p28283x3_5
private theorem p28283x0_5 : Sum (page 28283) 0 140 (-13792) := join (a:=0) (n:=64) (m:=76) (z:=6264) (w:=(-20056)) p28283x0_2 p28283x2_5
private theorem r28283 : Mixed 28283 28284 := rect_one (certify (K:=246) (blocks:=140) (s:=(-721)) (t:=(-13792)) (by decide +kernel) s28283x0_2 p28283x0_5 (by decide +kernel))
private theorem g28283 : Mixed 28284 28289 := from_sparse (skip_interval (n:=5) (w:=0x80048080a04) (by decide +kernel))
private theorem s28289x0_1 : Sum (candidate 28289) 1 192 (-638) := checked (by decide +kernel)
private theorem s28289x1_2 : Sum (candidate 28289) 193 54 (-148) := checked (by decide +kernel)
private theorem s28289x0_2 : Sum (candidate 28289) 1 246 (-786) := join (a:=1) (n:=192) (m:=54) (z:=(-638)) (w:=(-148)) s28289x0_1 s28289x1_2
private theorem p28289x0_1 : Sum (page 28289) 0 32 32620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28289x1_2 : Sum (page 28289) 32 32 (-26261) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28289x0_2 : Sum (page 28289) 0 64 6359 := join (a:=0) (n:=32) (m:=32) (z:=32620) (w:=(-26261)) p28289x0_1 p28289x1_2
private theorem p28289x2_3 : Sum (page 28289) 64 32 (-33496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28289x3_4 : Sum (page 28289) 96 32 23774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28289x4_5 : Sum (page 28289) 128 12 (-10364) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28289x3_5 : Sum (page 28289) 96 44 13410 := join (a:=96) (n:=32) (m:=12) (z:=23774) (w:=(-10364)) p28289x3_4 p28289x4_5
private theorem p28289x2_5 : Sum (page 28289) 64 76 (-20086) := join (a:=64) (n:=32) (m:=44) (z:=(-33496)) (w:=13410) p28289x2_3 p28289x3_5
private theorem p28289x0_5 : Sum (page 28289) 0 140 (-13727) := join (a:=0) (n:=64) (m:=76) (z:=6359) (w:=(-20086)) p28289x0_2 p28289x2_5
private theorem r28289 : Mixed 28289 28290 := rect_one (certify (K:=246) (blocks:=140) (s:=(-786)) (t:=(-13727)) (by decide +kernel) s28289x0_2 p28289x0_5 (by decide +kernel))
private theorem g28289 : Mixed 28290 28297 := from_sparse (skip_interval (n:=7) (w:=0x200a02018102602) (by decide +kernel))
private theorem s28297x0_1 : Sum (candidate 28297) 1 192 (-692) := checked (by decide +kernel)
private theorem s28297x1_2 : Sum (candidate 28297) 193 54 (-160) := checked (by decide +kernel)
private theorem s28297x0_2 : Sum (candidate 28297) 1 246 (-852) := join (a:=1) (n:=192) (m:=54) (z:=(-692)) (w:=(-160)) s28297x0_1 s28297x1_2
private theorem p28297x0_1 : Sum (page 28297) 0 32 32516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28297x1_2 : Sum (page 28297) 32 32 (-26147) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28297x0_2 : Sum (page 28297) 0 64 6369 := join (a:=0) (n:=32) (m:=32) (z:=32516) (w:=(-26147)) p28297x0_1 p28297x1_2
private theorem p28297x2_3 : Sum (page 28297) 64 32 (-33432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28297x3_4 : Sum (page 28297) 96 32 23792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28297x4_5 : Sum (page 28297) 128 12 (-10390) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28297x3_5 : Sum (page 28297) 96 44 13402 := join (a:=96) (n:=32) (m:=12) (z:=23792) (w:=(-10390)) p28297x3_4 p28297x4_5
private theorem p28297x2_5 : Sum (page 28297) 64 76 (-20030) := join (a:=64) (n:=32) (m:=44) (z:=(-33432)) (w:=13402) p28297x2_3 p28297x3_5
private theorem p28297x0_5 : Sum (page 28297) 0 140 (-13661) := join (a:=0) (n:=64) (m:=76) (z:=6369) (w:=(-20030)) p28297x0_2 p28297x2_5
private theorem r28297 : Mixed 28297 28298 := rect_one (certify (K:=246) (blocks:=140) (s:=(-852)) (t:=(-13661)) (by decide +kernel) s28297x0_2 p28297x0_5 (by decide +kernel))
private theorem g28297 : Mixed 28298 28307 := from_sparse (skip_interval (n:=9) (w:=0x2048401602038100602) (by decide +kernel))
private theorem s28307x0_1 : Sum (candidate 28307) 1 192 (-681) := checked (by decide +kernel)
private theorem s28307x1_2 : Sum (candidate 28307) 193 54 (-114) := checked (by decide +kernel)
private theorem s28307x0_2 : Sum (candidate 28307) 1 246 (-795) := join (a:=1) (n:=192) (m:=54) (z:=(-681)) (w:=(-114)) s28307x0_1 s28307x1_2
private theorem p28307x0_1 : Sum (page 28307) 0 32 32517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28307x1_2 : Sum (page 28307) 32 32 (-26208) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28307x0_2 : Sum (page 28307) 0 64 6309 := join (a:=0) (n:=32) (m:=32) (z:=32517) (w:=(-26208)) p28307x0_1 p28307x1_2
private theorem p28307x2_3 : Sum (page 28307) 64 32 (-33432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28307x3_4 : Sum (page 28307) 96 32 23786 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28307x4_5 : Sum (page 28307) 128 12 (-10381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28307x3_5 : Sum (page 28307) 96 44 13405 := join (a:=96) (n:=32) (m:=12) (z:=23786) (w:=(-10381)) p28307x3_4 p28307x4_5
private theorem p28307x2_5 : Sum (page 28307) 64 76 (-20027) := join (a:=64) (n:=32) (m:=44) (z:=(-33432)) (w:=13405) p28307x2_3 p28307x3_5
private theorem p28307x0_5 : Sum (page 28307) 0 140 (-13718) := join (a:=0) (n:=64) (m:=76) (z:=6309) (w:=(-20027)) p28307x0_2 p28307x2_5
private theorem r28307 : Mixed 28307 28308 := rect_one (certify (K:=246) (blocks:=140) (s:=(-795)) (t:=(-13718)) (by decide +kernel) s28307x0_2 p28307x0_5 (by decide +kernel))
private theorem g28307 : Mixed 28308 28309 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s28309x0_1 : Sum (candidate 28309) 1 192 (-684) := checked (by decide +kernel)
private theorem s28309x1_2 : Sum (candidate 28309) 193 54 (-126) := checked (by decide +kernel)
private theorem s28309x0_2 : Sum (candidate 28309) 1 246 (-810) := join (a:=1) (n:=192) (m:=54) (z:=(-684)) (w:=(-126)) s28309x0_1 s28309x1_2
private theorem p28309x0_1 : Sum (page 28309) 0 32 32546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28309x1_2 : Sum (page 28309) 32 32 (-26188) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28309x0_2 : Sum (page 28309) 0 64 6358 := join (a:=0) (n:=32) (m:=32) (z:=32546) (w:=(-26188)) p28309x0_1 p28309x1_2
private theorem p28309x2_3 : Sum (page 28309) 64 32 (-33454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28309x3_4 : Sum (page 28309) 96 32 23768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28309x4_5 : Sum (page 28309) 128 12 (-10375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28309x3_5 : Sum (page 28309) 96 44 13393 := join (a:=96) (n:=32) (m:=12) (z:=23768) (w:=(-10375)) p28309x3_4 p28309x4_5
private theorem p28309x2_5 : Sum (page 28309) 64 76 (-20061) := join (a:=64) (n:=32) (m:=44) (z:=(-33454)) (w:=13393) p28309x2_3 p28309x3_5
private theorem p28309x0_5 : Sum (page 28309) 0 140 (-13703) := join (a:=0) (n:=64) (m:=76) (z:=6358) (w:=(-20061)) p28309x0_2 p28309x2_5
private theorem r28309 : Mixed 28309 28310 := rect_one (certify (K:=246) (blocks:=140) (s:=(-810)) (t:=(-13703)) (by decide +kernel) s28309x0_2 p28309x0_5 (by decide +kernel))
private theorem g28309 : Mixed 28310 28319 := from_sparse (skip_interval (n:=9) (w:=0x2018100a020b8200602) (by decide +kernel))
private theorem s28319x0_1 : Sum (candidate 28319) 1 192 (-678) := checked (by decide +kernel)
private theorem s28319x1_2 : Sum (candidate 28319) 193 54 (-95) := checked (by decide +kernel)
private theorem s28319x0_2 : Sum (candidate 28319) 1 246 (-773) := join (a:=1) (n:=192) (m:=54) (z:=(-678)) (w:=(-95)) s28319x0_1 s28319x1_2
private theorem p28319x0_1 : Sum (page 28319) 0 32 32530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28319x1_2 : Sum (page 28319) 32 32 (-26237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28319x0_2 : Sum (page 28319) 0 64 6293 := join (a:=0) (n:=32) (m:=32) (z:=32530) (w:=(-26237)) p28319x0_1 p28319x1_2
private theorem p28319x2_3 : Sum (page 28319) 64 32 (-33414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28319x3_4 : Sum (page 28319) 96 32 23731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28319x4_5 : Sum (page 28319) 128 12 (-10350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28319x3_5 : Sum (page 28319) 96 44 13381 := join (a:=96) (n:=32) (m:=12) (z:=23731) (w:=(-10350)) p28319x3_4 p28319x4_5
private theorem p28319x2_5 : Sum (page 28319) 64 76 (-20033) := join (a:=64) (n:=32) (m:=44) (z:=(-33414)) (w:=13381) p28319x2_3 p28319x3_5
private theorem p28319x0_5 : Sum (page 28319) 0 140 (-13740) := join (a:=0) (n:=64) (m:=76) (z:=6293) (w:=(-20033)) p28319x0_2 p28319x2_5
private theorem r28319 : Mixed 28319 28320 := rect_one (certify (K:=246) (blocks:=140) (s:=(-773)) (t:=(-13740)) (by decide +kernel) s28319x0_2 p28319x0_5 (by decide +kernel))
private theorem g28319 : Mixed 28320 28349 := from_sparse (skip_interval (n:=29) (w:=0x4018080a08038081204088085610018083a041480806080680832040d808fe20) (by decide +kernel))
private theorem s28349x0_1 : Sum (candidate 28349) 1 192 (-597) := checked (by decide +kernel)
private theorem s28349x1_2 : Sum (candidate 28349) 193 54 (-162) := checked (by decide +kernel)
private theorem s28349x0_2 : Sum (candidate 28349) 1 246 (-759) := join (a:=1) (n:=192) (m:=54) (z:=(-597)) (w:=(-162)) s28349x0_1 s28349x1_2
private theorem p28349x0_1 : Sum (page 28349) 0 32 32456 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28349x1_2 : Sum (page 28349) 32 32 (-26131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28349x0_2 : Sum (page 28349) 0 64 6325 := join (a:=0) (n:=32) (m:=32) (z:=32456) (w:=(-26131)) p28349x0_1 p28349x1_2
private theorem p28349x2_3 : Sum (page 28349) 64 32 (-33397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28349x3_4 : Sum (page 28349) 96 32 23670 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28349x4_5 : Sum (page 28349) 128 12 (-10352) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28349x3_5 : Sum (page 28349) 96 44 13318 := join (a:=96) (n:=32) (m:=12) (z:=23670) (w:=(-10352)) p28349x3_4 p28349x4_5
private theorem p28349x2_5 : Sum (page 28349) 64 76 (-20079) := join (a:=64) (n:=32) (m:=44) (z:=(-33397)) (w:=13318) p28349x2_3 p28349x3_5
private theorem p28349x0_5 : Sum (page 28349) 0 140 (-13754) := join (a:=0) (n:=64) (m:=76) (z:=6325) (w:=(-20079)) p28349x0_2 p28349x2_5
private theorem r28349 : Mixed 28349 28350 := rect_one (certify (K:=246) (blocks:=140) (s:=(-759)) (t:=(-13754)) (by decide +kernel) s28349x0_2 p28349x0_5 (by decide +kernel))
private theorem g28349 : Mixed 28350 28351 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s28351x0_1 : Sum (candidate 28351) 1 192 (-608) := checked (by decide +kernel)
private theorem s28351x1_2 : Sum (candidate 28351) 193 54 (-170) := checked (by decide +kernel)
private theorem s28351x0_2 : Sum (candidate 28351) 1 246 (-778) := join (a:=1) (n:=192) (m:=54) (z:=(-608)) (w:=(-170)) s28351x0_1 s28351x1_2
private theorem p28351x0_1 : Sum (page 28351) 0 32 32479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28351x1_2 : Sum (page 28351) 32 32 (-26132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28351x0_2 : Sum (page 28351) 0 64 6347 := join (a:=0) (n:=32) (m:=32) (z:=32479) (w:=(-26132)) p28351x0_1 p28351x1_2
private theorem p28351x2_3 : Sum (page 28351) 64 32 (-33389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28351x3_4 : Sum (page 28351) 96 32 23638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28351x4_5 : Sum (page 28351) 128 12 (-10331) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28351x3_5 : Sum (page 28351) 96 44 13307 := join (a:=96) (n:=32) (m:=12) (z:=23638) (w:=(-10331)) p28351x3_4 p28351x4_5
private theorem p28351x2_5 : Sum (page 28351) 64 76 (-20082) := join (a:=64) (n:=32) (m:=44) (z:=(-33389)) (w:=13307) p28351x2_3 p28351x3_5
private theorem p28351x0_5 : Sum (page 28351) 0 140 (-13735) := join (a:=0) (n:=64) (m:=76) (z:=6347) (w:=(-20082)) p28351x0_2 p28351x2_5
private theorem r28351 : Mixed 28351 28352 := rect_one (certify (K:=246) (blocks:=140) (s:=(-778)) (t:=(-13735)) (by decide +kernel) s28351x0_2 p28351x0_5 (by decide +kernel))
private theorem g28351 : Mixed 28352 28387 := from_sparse (skip_interval (n:=35) (w:=0x80a2001808ca040680836083e8082204018081610098080604388089e08048080e04028080640) (by decide +kernel))
private theorem s28387x0_1 : Sum (candidate 28387) 1 192 (-643) := checked (by decide +kernel)
private theorem s28387x1_2 : Sum (candidate 28387) 193 53 (-129) := checked (by decide +kernel)
private theorem s28387x0_2 : Sum (candidate 28387) 1 245 (-772) := join (a:=1) (n:=192) (m:=53) (z:=(-643)) (w:=(-129)) s28387x0_1 s28387x1_2
private theorem p28387x0_1 : Sum (page 28387) 0 32 32451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28387x1_2 : Sum (page 28387) 32 32 (-26202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28387x0_2 : Sum (page 28387) 0 64 6249 := join (a:=0) (n:=32) (m:=32) (z:=32451) (w:=(-26202)) p28387x0_1 p28387x1_2
private theorem p28387x2_3 : Sum (page 28387) 64 32 (-33377) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28387x3_4 : Sum (page 28387) 96 32 23742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28387x4_5 : Sum (page 28387) 128 12 (-10296) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28387x3_5 : Sum (page 28387) 96 44 13446 := join (a:=96) (n:=32) (m:=12) (z:=23742) (w:=(-10296)) p28387x3_4 p28387x4_5
private theorem p28387x2_5 : Sum (page 28387) 64 76 (-19931) := join (a:=64) (n:=32) (m:=44) (z:=(-33377)) (w:=13446) p28387x2_3 p28387x3_5
private theorem p28387x0_5 : Sum (page 28387) 0 140 (-13682) := join (a:=0) (n:=64) (m:=76) (z:=6249) (w:=(-19931)) p28387x0_2 p28387x2_5
private theorem r28387 : Mixed 28387 28388 := rect_one (certify (K:=245) (blocks:=140) (s:=(-772)) (t:=(-13682)) (by decide +kernel) s28387x0_2 p28387x0_5 (by decide +kernel))
private theorem g28387 : Mixed 28388 28393 := from_sparse (skip_interval (n:=5) (w:=0x8058080604) (by decide +kernel))
private theorem s28393x0_1 : Sum (candidate 28393) 1 192 (-702) := checked (by decide +kernel)
private theorem s28393x1_2 : Sum (candidate 28393) 193 53 (-143) := checked (by decide +kernel)
private theorem s28393x0_2 : Sum (candidate 28393) 1 245 (-845) := join (a:=1) (n:=192) (m:=53) (z:=(-702)) (w:=(-143)) s28393x0_1 s28393x1_2
private theorem p28393x0_1 : Sum (page 28393) 0 32 32394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28393x1_2 : Sum (page 28393) 32 32 (-26018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28393x0_2 : Sum (page 28393) 0 64 6376 := join (a:=0) (n:=32) (m:=32) (z:=32394) (w:=(-26018)) p28393x0_1 p28393x1_2
private theorem p28393x2_3 : Sum (page 28393) 64 32 (-33382) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28393x3_4 : Sum (page 28393) 96 32 23689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28393x4_5 : Sum (page 28393) 128 12 (-10292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28393x3_5 : Sum (page 28393) 96 44 13397 := join (a:=96) (n:=32) (m:=12) (z:=23689) (w:=(-10292)) p28393x3_4 p28393x4_5
private theorem p28393x2_5 : Sum (page 28393) 64 76 (-19985) := join (a:=64) (n:=32) (m:=44) (z:=(-33382)) (w:=13397) p28393x2_3 p28393x3_5
private theorem p28393x0_5 : Sum (page 28393) 0 140 (-13609) := join (a:=0) (n:=64) (m:=76) (z:=6376) (w:=(-19985)) p28393x0_2 p28393x2_5
private theorem r28393 : Mixed 28393 28394 := rect_one (certify (K:=245) (blocks:=140) (s:=(-845)) (t:=(-13609)) (by decide +kernel) s28393x0_2 p28393x0_5 (by decide +kernel))
private theorem g28393 : Mixed 28394 28403 := from_sparse (skip_interval (n:=9) (w:=0x2018400e02248101202) (by decide +kernel))
private theorem s28403x0_1 : Sum (candidate 28403) 1 192 (-573) := checked (by decide +kernel)
private theorem s28403x1_2 : Sum (candidate 28403) 193 53 (-172) := checked (by decide +kernel)
private theorem s28403x0_2 : Sum (candidate 28403) 1 245 (-745) := join (a:=1) (n:=192) (m:=53) (z:=(-573)) (w:=(-172)) s28403x0_1 s28403x1_2
private theorem p28403x0_1 : Sum (page 28403) 0 32 32406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28403x1_2 : Sum (page 28403) 32 32 (-26031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28403x0_2 : Sum (page 28403) 0 64 6375 := join (a:=0) (n:=32) (m:=32) (z:=32406) (w:=(-26031)) p28403x0_1 p28403x1_2
private theorem p28403x2_3 : Sum (page 28403) 64 32 (-33403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28403x3_4 : Sum (page 28403) 96 32 23664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28403x4_5 : Sum (page 28403) 128 12 (-10345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28403x3_5 : Sum (page 28403) 96 44 13319 := join (a:=96) (n:=32) (m:=12) (z:=23664) (w:=(-10345)) p28403x3_4 p28403x4_5
private theorem p28403x2_5 : Sum (page 28403) 64 76 (-20084) := join (a:=64) (n:=32) (m:=44) (z:=(-33403)) (w:=13319) p28403x2_3 p28403x3_5
private theorem p28403x0_5 : Sum (page 28403) 0 140 (-13709) := join (a:=0) (n:=64) (m:=76) (z:=6375) (w:=(-20084)) p28403x0_2 p28403x2_5
private theorem r28403 : Mixed 28403 28404 := rect_one (certify (K:=245) (blocks:=140) (s:=(-745)) (t:=(-13709)) (by decide +kernel) s28403x0_2 p28403x0_5 (by decide +kernel))
private theorem g28403 : Mixed 28404 28409 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s28409x0_1 : Sum (candidate 28409) 1 192 (-496) := checked (by decide +kernel)
private theorem s28409x1_2 : Sum (candidate 28409) 193 53 (-135) := checked (by decide +kernel)
private theorem s28409x0_2 : Sum (candidate 28409) 1 245 (-631) := join (a:=1) (n:=192) (m:=53) (z:=(-496)) (w:=(-135)) s28409x0_1 s28409x1_2
private theorem p28409x0_1 : Sum (page 28409) 0 32 32390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28409x1_2 : Sum (page 28409) 32 32 (-26120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28409x0_2 : Sum (page 28409) 0 64 6270 := join (a:=0) (n:=32) (m:=32) (z:=32390) (w:=(-26120)) p28409x0_1 p28409x1_2
private theorem p28409x2_3 : Sum (page 28409) 64 32 (-33363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28409x3_4 : Sum (page 28409) 96 32 23620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28409x4_5 : Sum (page 28409) 128 12 (-10350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28409x3_5 : Sum (page 28409) 96 44 13270 := join (a:=96) (n:=32) (m:=12) (z:=23620) (w:=(-10350)) p28409x3_4 p28409x4_5
private theorem p28409x2_5 : Sum (page 28409) 64 76 (-20093) := join (a:=64) (n:=32) (m:=44) (z:=(-33363)) (w:=13270) p28409x2_3 p28409x3_5
private theorem p28409x0_5 : Sum (page 28409) 0 140 (-13823) := join (a:=0) (n:=64) (m:=76) (z:=6270) (w:=(-20093)) p28409x0_2 p28409x2_5
private theorem r28409 : Mixed 28409 28410 := rect_one (certify (K:=245) (blocks:=140) (s:=(-631)) (t:=(-13823)) (by decide +kernel) s28409x0_2 p28409x0_5 (by decide +kernel))
private theorem g28409 : Mixed 28410 28411 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s28411x0_1 : Sum (candidate 28411) 1 192 (-476) := checked (by decide +kernel)
private theorem s28411x1_2 : Sum (candidate 28411) 193 53 (-140) := checked (by decide +kernel)
private theorem s28411x0_2 : Sum (candidate 28411) 1 245 (-616) := join (a:=1) (n:=192) (m:=53) (z:=(-476)) (w:=(-140)) s28411x0_1 s28411x1_2
private theorem p28411x0_1 : Sum (page 28411) 0 32 32394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28411x1_2 : Sum (page 28411) 32 32 (-26138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28411x0_2 : Sum (page 28411) 0 64 6256 := join (a:=0) (n:=32) (m:=32) (z:=32394) (w:=(-26138)) p28411x0_1 p28411x1_2
private theorem p28411x2_3 : Sum (page 28411) 64 32 (-33349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28411x3_4 : Sum (page 28411) 96 32 23606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28411x4_5 : Sum (page 28411) 128 12 (-10351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28411x3_5 : Sum (page 28411) 96 44 13255 := join (a:=96) (n:=32) (m:=12) (z:=23606) (w:=(-10351)) p28411x3_4 p28411x4_5
private theorem p28411x2_5 : Sum (page 28411) 64 76 (-20094) := join (a:=64) (n:=32) (m:=44) (z:=(-33349)) (w:=13255) p28411x2_3 p28411x3_5
private theorem p28411x0_5 : Sum (page 28411) 0 140 (-13838) := join (a:=0) (n:=64) (m:=76) (z:=6256) (w:=(-20094)) p28411x0_2 p28411x2_5
private theorem r28411 : Mixed 28411 28412 := rect_one (certify (K:=245) (blocks:=140) (s:=(-616)) (t:=(-13838)) (by decide +kernel) s28411x0_2 p28411x0_5 (by decide +kernel))
private theorem g28411 : Mixed 28412 28429 := from_sparse (skip_interval (n:=17) (w:=0x403808060815808c204018093a6f028081204) (by decide +kernel))
private theorem s28429x0_1 : Sum (candidate 28429) 1 192 (-515) := checked (by decide +kernel)
private theorem s28429x1_2 : Sum (candidate 28429) 193 55 (-383) := checked (by decide +kernel)
private theorem s28429x0_2 : Sum (candidate 28429) 1 247 (-898) := join (a:=1) (n:=192) (m:=55) (z:=(-515)) (w:=(-383)) s28429x0_1 s28429x1_2
private theorem p28429x0_1 : Sum (page 28429) 0 32 32370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28429x1_2 : Sum (page 28429) 32 32 (-26168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28429x0_2 : Sum (page 28429) 0 64 6202 := join (a:=0) (n:=32) (m:=32) (z:=32370) (w:=(-26168)) p28429x0_1 p28429x1_2
private theorem p28429x2_3 : Sum (page 28429) 64 32 (-33251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28429x3_4 : Sum (page 28429) 96 32 23636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28429x4_5 : Sum (page 28429) 128 11 (-20635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28429x3_5 : Sum (page 28429) 96 43 3001 := join (a:=96) (n:=32) (m:=11) (z:=23636) (w:=(-20635)) p28429x3_4 p28429x4_5
private theorem p28429x2_5 : Sum (page 28429) 64 75 (-30250) := join (a:=64) (n:=32) (m:=43) (z:=(-33251)) (w:=3001) p28429x2_3 p28429x3_5
private theorem p28429x0_5 : Sum (page 28429) 0 139 (-24048) := join (a:=0) (n:=64) (m:=75) (z:=6202) (w:=(-30250)) p28429x0_2 p28429x2_5
private theorem r28429 : Mixed 28429 28430 := rect_one (certify (K:=247) (blocks:=139) (s:=(-898)) (t:=(-24048)) (by decide +kernel) s28429x0_2 p28429x0_5 (by decide +kernel))
private theorem g28429 : Mixed 28430 28433 := from_sparse (skip_interval (n:=3) (w:=0x401a02) (by decide +kernel))
private theorem s28433x0_1 : Sum (candidate 28433) 1 192 (-615) := checked (by decide +kernel)
private theorem s28433x1_2 : Sum (candidate 28433) 193 55 (-369) := checked (by decide +kernel)
private theorem s28433x0_2 : Sum (candidate 28433) 1 247 (-984) := join (a:=1) (n:=192) (m:=55) (z:=(-615)) (w:=(-369)) s28433x0_1 s28433x1_2
private theorem p28433x0_1 : Sum (page 28433) 0 32 32437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28433x1_2 : Sum (page 28433) 32 32 (-26142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28433x0_2 : Sum (page 28433) 0 64 6295 := join (a:=0) (n:=32) (m:=32) (z:=32437) (w:=(-26142)) p28433x0_1 p28433x1_2
private theorem p28433x2_3 : Sum (page 28433) 64 32 (-33273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28433x3_4 : Sum (page 28433) 96 32 23636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28433x4_5 : Sum (page 28433) 128 11 (-20620) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28433x3_5 : Sum (page 28433) 96 43 3016 := join (a:=96) (n:=32) (m:=11) (z:=23636) (w:=(-20620)) p28433x3_4 p28433x4_5
private theorem p28433x2_5 : Sum (page 28433) 64 75 (-30257) := join (a:=64) (n:=32) (m:=43) (z:=(-33273)) (w:=3016) p28433x2_3 p28433x3_5
private theorem p28433x0_5 : Sum (page 28433) 0 139 (-23962) := join (a:=0) (n:=64) (m:=75) (z:=6295) (w:=(-30257)) p28433x0_2 p28433x2_5
private theorem r28433 : Mixed 28433 28434 := rect_one (certify (K:=247) (blocks:=139) (s:=(-984)) (t:=(-23962)) (by decide +kernel) s28433x0_2 p28433x0_5 (by decide +kernel))
private theorem g28433 : Mixed 28434 28439 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s28439x0_1 : Sum (candidate 28439) 1 192 (-499) := checked (by decide +kernel)
private theorem s28439x1_2 : Sum (candidate 28439) 193 55 (-405) := checked (by decide +kernel)
private theorem s28439x0_2 : Sum (candidate 28439) 1 247 (-904) := join (a:=1) (n:=192) (m:=55) (z:=(-499)) (w:=(-405)) s28439x0_1 s28439x1_2
private theorem p28439x0_1 : Sum (page 28439) 0 32 32364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28439x1_2 : Sum (page 28439) 32 32 (-26039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28439x0_2 : Sum (page 28439) 0 64 6325 := join (a:=0) (n:=32) (m:=32) (z:=32364) (w:=(-26039)) p28439x0_1 p28439x1_2
private theorem p28439x2_3 : Sum (page 28439) 64 32 (-33354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28439x3_4 : Sum (page 28439) 96 32 23610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28439x4_5 : Sum (page 28439) 128 11 (-20623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28439x3_5 : Sum (page 28439) 96 43 2987 := join (a:=96) (n:=32) (m:=11) (z:=23610) (w:=(-20623)) p28439x3_4 p28439x4_5
private theorem p28439x2_5 : Sum (page 28439) 64 75 (-30367) := join (a:=64) (n:=32) (m:=43) (z:=(-33354)) (w:=2987) p28439x2_3 p28439x3_5
private theorem p28439x0_5 : Sum (page 28439) 0 139 (-24042) := join (a:=0) (n:=64) (m:=75) (z:=6325) (w:=(-30367)) p28439x0_2 p28439x2_5
private theorem r28439 : Mixed 28439 28440 := rect_one (certify (K:=247) (blocks:=139) (s:=(-904)) (t:=(-24042)) (by decide +kernel) s28439x0_2 p28439x0_5 (by decide +kernel))
private theorem g28439 : Mixed 28440 28447 := from_sparse (skip_interval (n:=7) (w:=0x80a04018080e08) (by decide +kernel))
private theorem s28447x0_1 : Sum (candidate 28447) 1 192 (-600) := checked (by decide +kernel)
private theorem s28447x1_2 : Sum (candidate 28447) 193 54 (-268) := checked (by decide +kernel)
private theorem s28447x0_2 : Sum (candidate 28447) 1 246 (-868) := join (a:=1) (n:=192) (m:=54) (z:=(-600)) (w:=(-268)) s28447x0_1 s28447x1_2
private theorem p28447x0_1 : Sum (page 28447) 0 32 32352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28447x1_2 : Sum (page 28447) 32 32 (-26006) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28447x0_2 : Sum (page 28447) 0 64 6346 := join (a:=0) (n:=32) (m:=32) (z:=32352) (w:=(-26006)) p28447x0_1 p28447x1_2
private theorem p28447x2_3 : Sum (page 28447) 64 32 (-33326) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28447x3_4 : Sum (page 28447) 96 32 23623 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28447x4_5 : Sum (page 28447) 128 11 (-20620) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28447x3_5 : Sum (page 28447) 96 43 3003 := join (a:=96) (n:=32) (m:=11) (z:=23623) (w:=(-20620)) p28447x3_4 p28447x4_5
private theorem p28447x2_5 : Sum (page 28447) 64 75 (-30323) := join (a:=64) (n:=32) (m:=43) (z:=(-33326)) (w:=3003) p28447x2_3 p28447x3_5
private theorem p28447x0_5 : Sum (page 28447) 0 139 (-23977) := join (a:=0) (n:=64) (m:=75) (z:=6346) (w:=(-30323)) p28447x0_2 p28447x2_5
private theorem r28447 : Mixed 28447 28448 := rect_one (certify (K:=246) (blocks:=139) (s:=(-868)) (t:=(-23977)) (by decide +kernel) s28447x0_2 p28447x0_5 (by decide +kernel))
private theorem g28447 : Mixed 28448 28463 := from_sparse (skip_interval (n:=15) (w:=0x806044a8081608018084a040b8081220) (by decide +kernel))
private theorem h0_1 : Mixed 27943 27944 := r27943
private theorem h1_2 : Mixed 27944 27947 := g27943
private theorem h2_3 : Mixed 27947 27948 := r27947
private theorem h1_3 : Mixed 27944 27948 := mixed_join (b:=27947) h1_2 h2_3
private theorem h0_3 : Mixed 27943 27948 := mixed_join (b:=27944) h0_1 h1_3
private theorem h3_4 : Mixed 27948 27953 := g27947
private theorem h4_5 : Mixed 27953 27954 := r27953
private theorem h5_6 : Mixed 27954 27961 := g27953
private theorem h4_6 : Mixed 27953 27961 := mixed_join (b:=27954) h4_5 h5_6
private theorem h3_6 : Mixed 27948 27961 := mixed_join (b:=27953) h3_4 h4_6
private theorem h0_6 : Mixed 27943 27961 := mixed_join (b:=27948) h0_3 h3_6
private theorem h6_7 : Mixed 27961 27962 := r27961
private theorem h7_8 : Mixed 27962 27967 := g27961
private theorem h8_9 : Mixed 27967 27968 := r27967
private theorem h7_9 : Mixed 27962 27968 := mixed_join (b:=27967) h7_8 h8_9
private theorem h6_9 : Mixed 27961 27968 := mixed_join (b:=27962) h6_7 h7_9
private theorem h9_10 : Mixed 27968 27983 := g27967
private theorem h10_11 : Mixed 27983 27984 := r27983
private theorem h11_12 : Mixed 27984 27997 := g27983
private theorem h10_12 : Mixed 27983 27997 := mixed_join (b:=27984) h10_11 h11_12
private theorem h9_12 : Mixed 27968 27997 := mixed_join (b:=27983) h9_10 h10_12
private theorem h6_12 : Mixed 27961 27997 := mixed_join (b:=27968) h6_9 h9_12
private theorem h0_12 : Mixed 27943 27997 := mixed_join (b:=27961) h0_6 h6_12
private theorem h12_13 : Mixed 27997 27998 := r27997
private theorem h13_14 : Mixed 27998 28001 := g27997
private theorem h14_15 : Mixed 28001 28002 := r28001
private theorem h13_15 : Mixed 27998 28002 := mixed_join (b:=28001) h13_14 h14_15
private theorem h12_15 : Mixed 27997 28002 := mixed_join (b:=27998) h12_13 h13_15
private theorem h15_16 : Mixed 28002 28019 := g28001
private theorem h16_17 : Mixed 28019 28020 := r28019
private theorem h17_18 : Mixed 28020 28027 := g28019
private theorem h16_18 : Mixed 28019 28027 := mixed_join (b:=28020) h16_17 h17_18
private theorem h15_18 : Mixed 28002 28027 := mixed_join (b:=28019) h15_16 h16_18
private theorem h12_18 : Mixed 27997 28027 := mixed_join (b:=28002) h12_15 h15_18
private theorem h18_19 : Mixed 28027 28028 := r28027
private theorem h19_20 : Mixed 28028 28031 := g28027
private theorem h20_21 : Mixed 28031 28032 := r28031
private theorem h19_21 : Mixed 28028 28032 := mixed_join (b:=28031) h19_20 h20_21
private theorem h18_21 : Mixed 28027 28032 := mixed_join (b:=28028) h18_19 h19_21
private theorem h21_22 : Mixed 28032 28051 := g28031
private theorem h22_23 : Mixed 28051 28052 := r28051
private theorem h23_24 : Mixed 28052 28057 := g28051
private theorem h22_24 : Mixed 28051 28057 := mixed_join (b:=28052) h22_23 h23_24
private theorem h21_24 : Mixed 28032 28057 := mixed_join (b:=28051) h21_22 h22_24
private theorem h18_24 : Mixed 28027 28057 := mixed_join (b:=28032) h18_21 h21_24
private theorem h12_24 : Mixed 27997 28057 := mixed_join (b:=28027) h12_18 h18_24
private theorem h0_24 : Mixed 27943 28057 := mixed_join (b:=27997) h0_12 h12_24
private theorem h24_25 : Mixed 28057 28058 := r28057
private theorem h25_26 : Mixed 28058 28069 := g28057
private theorem h26_27 : Mixed 28069 28070 := r28069
private theorem h25_27 : Mixed 28058 28070 := mixed_join (b:=28069) h25_26 h26_27
private theorem h24_27 : Mixed 28057 28070 := mixed_join (b:=28058) h24_25 h25_27
private theorem h27_28 : Mixed 28070 28081 := g28069
private theorem h28_29 : Mixed 28081 28082 := r28081
private theorem h29_30 : Mixed 28082 28087 := g28081
private theorem h28_30 : Mixed 28081 28087 := mixed_join (b:=28082) h28_29 h29_30
private theorem h27_30 : Mixed 28070 28087 := mixed_join (b:=28081) h27_28 h28_30
private theorem h24_30 : Mixed 28057 28087 := mixed_join (b:=28070) h24_27 h27_30
private theorem h30_31 : Mixed 28087 28088 := r28087
private theorem h31_32 : Mixed 28088 28097 := g28087
private theorem h32_33 : Mixed 28097 28098 := r28097
private theorem h31_33 : Mixed 28088 28098 := mixed_join (b:=28097) h31_32 h32_33
private theorem h30_33 : Mixed 28087 28098 := mixed_join (b:=28088) h30_31 h31_33
private theorem h33_34 : Mixed 28098 28099 := g28097
private theorem h34_35 : Mixed 28099 28100 := r28099
private theorem h35_36 : Mixed 28100 28109 := g28099
private theorem h34_36 : Mixed 28099 28109 := mixed_join (b:=28100) h34_35 h35_36
private theorem h33_36 : Mixed 28098 28109 := mixed_join (b:=28099) h33_34 h34_36
private theorem h30_36 : Mixed 28087 28109 := mixed_join (b:=28098) h30_33 h33_36
private theorem h24_36 : Mixed 28057 28109 := mixed_join (b:=28087) h24_30 h30_36
private theorem h36_37 : Mixed 28109 28110 := r28109
private theorem h37_38 : Mixed 28110 28111 := g28109
private theorem h38_39 : Mixed 28111 28112 := r28111
private theorem h37_39 : Mixed 28110 28112 := mixed_join (b:=28111) h37_38 h38_39
private theorem h36_39 : Mixed 28109 28112 := mixed_join (b:=28110) h36_37 h37_39
private theorem h39_40 : Mixed 28112 28123 := g28111
private theorem h40_41 : Mixed 28123 28124 := r28123
private theorem h41_42 : Mixed 28124 28151 := g28123
private theorem h40_42 : Mixed 28123 28151 := mixed_join (b:=28124) h40_41 h41_42
private theorem h39_42 : Mixed 28112 28151 := mixed_join (b:=28123) h39_40 h40_42
private theorem h36_42 : Mixed 28109 28151 := mixed_join (b:=28112) h36_39 h39_42
private theorem h42_43 : Mixed 28151 28152 := r28151
private theorem h43_44 : Mixed 28152 28163 := g28151
private theorem h44_45 : Mixed 28163 28164 := r28163
private theorem h43_45 : Mixed 28152 28164 := mixed_join (b:=28163) h43_44 h44_45
private theorem h42_45 : Mixed 28151 28164 := mixed_join (b:=28152) h42_43 h43_45
private theorem h45_46 : Mixed 28164 28181 := g28163
private theorem h46_47 : Mixed 28181 28182 := r28181
private theorem h47_48 : Mixed 28182 28183 := g28181
private theorem h46_48 : Mixed 28181 28183 := mixed_join (b:=28182) h46_47 h47_48
private theorem h45_48 : Mixed 28164 28183 := mixed_join (b:=28181) h45_46 h46_48
private theorem h42_48 : Mixed 28151 28183 := mixed_join (b:=28164) h42_45 h45_48
private theorem h36_48 : Mixed 28109 28183 := mixed_join (b:=28151) h36_42 h42_48
private theorem h24_48 : Mixed 28057 28183 := mixed_join (b:=28109) h24_36 h36_48
private theorem h0_48 : Mixed 27943 28183 := mixed_join (b:=28057) h0_24 h24_48
private theorem h48_49 : Mixed 28183 28184 := r28183
private theorem h49_50 : Mixed 28184 28201 := g28183
private theorem h50_51 : Mixed 28201 28202 := r28201
private theorem h49_51 : Mixed 28184 28202 := mixed_join (b:=28201) h49_50 h50_51
private theorem h48_51 : Mixed 28183 28202 := mixed_join (b:=28184) h48_49 h49_51
private theorem h51_52 : Mixed 28202 28211 := g28201
private theorem h52_53 : Mixed 28211 28212 := r28211
private theorem h53_54 : Mixed 28212 28219 := g28211
private theorem h52_54 : Mixed 28211 28219 := mixed_join (b:=28212) h52_53 h53_54
private theorem h51_54 : Mixed 28202 28219 := mixed_join (b:=28211) h51_52 h52_54
private theorem h48_54 : Mixed 28183 28219 := mixed_join (b:=28202) h48_51 h51_54
private theorem h54_55 : Mixed 28219 28220 := r28219
private theorem h55_56 : Mixed 28220 28229 := g28219
private theorem h56_57 : Mixed 28229 28230 := r28229
private theorem h55_57 : Mixed 28220 28230 := mixed_join (b:=28229) h55_56 h56_57
private theorem h54_57 : Mixed 28219 28230 := mixed_join (b:=28220) h54_55 h55_57
private theorem h57_58 : Mixed 28230 28277 := g28229
private theorem h58_59 : Mixed 28277 28278 := r28277
private theorem h59_60 : Mixed 28278 28279 := g28277
private theorem h58_60 : Mixed 28277 28279 := mixed_join (b:=28278) h58_59 h59_60
private theorem h57_60 : Mixed 28230 28279 := mixed_join (b:=28277) h57_58 h58_60
private theorem h54_60 : Mixed 28219 28279 := mixed_join (b:=28230) h54_57 h57_60
private theorem h48_60 : Mixed 28183 28279 := mixed_join (b:=28219) h48_54 h54_60
private theorem h60_61 : Mixed 28279 28280 := r28279
private theorem h61_62 : Mixed 28280 28283 := g28279
private theorem h62_63 : Mixed 28283 28284 := r28283
private theorem h61_63 : Mixed 28280 28284 := mixed_join (b:=28283) h61_62 h62_63
private theorem h60_63 : Mixed 28279 28284 := mixed_join (b:=28280) h60_61 h61_63
private theorem h63_64 : Mixed 28284 28289 := g28283
private theorem h64_65 : Mixed 28289 28290 := r28289
private theorem h65_66 : Mixed 28290 28297 := g28289
private theorem h64_66 : Mixed 28289 28297 := mixed_join (b:=28290) h64_65 h65_66
private theorem h63_66 : Mixed 28284 28297 := mixed_join (b:=28289) h63_64 h64_66
private theorem h60_66 : Mixed 28279 28297 := mixed_join (b:=28284) h60_63 h63_66
private theorem h66_67 : Mixed 28297 28298 := r28297
private theorem h67_68 : Mixed 28298 28307 := g28297
private theorem h68_69 : Mixed 28307 28308 := r28307
private theorem h67_69 : Mixed 28298 28308 := mixed_join (b:=28307) h67_68 h68_69
private theorem h66_69 : Mixed 28297 28308 := mixed_join (b:=28298) h66_67 h67_69
private theorem h69_70 : Mixed 28308 28309 := g28307
private theorem h70_71 : Mixed 28309 28310 := r28309
private theorem h71_72 : Mixed 28310 28319 := g28309
private theorem h70_72 : Mixed 28309 28319 := mixed_join (b:=28310) h70_71 h71_72
private theorem h69_72 : Mixed 28308 28319 := mixed_join (b:=28309) h69_70 h70_72
private theorem h66_72 : Mixed 28297 28319 := mixed_join (b:=28308) h66_69 h69_72
private theorem h60_72 : Mixed 28279 28319 := mixed_join (b:=28297) h60_66 h66_72
private theorem h48_72 : Mixed 28183 28319 := mixed_join (b:=28279) h48_60 h60_72
private theorem h72_73 : Mixed 28319 28320 := r28319
private theorem h73_74 : Mixed 28320 28349 := g28319
private theorem h74_75 : Mixed 28349 28350 := r28349
private theorem h73_75 : Mixed 28320 28350 := mixed_join (b:=28349) h73_74 h74_75
private theorem h72_75 : Mixed 28319 28350 := mixed_join (b:=28320) h72_73 h73_75
private theorem h75_76 : Mixed 28350 28351 := g28349
private theorem h76_77 : Mixed 28351 28352 := r28351
private theorem h77_78 : Mixed 28352 28387 := g28351
private theorem h76_78 : Mixed 28351 28387 := mixed_join (b:=28352) h76_77 h77_78
private theorem h75_78 : Mixed 28350 28387 := mixed_join (b:=28351) h75_76 h76_78
private theorem h72_78 : Mixed 28319 28387 := mixed_join (b:=28350) h72_75 h75_78
private theorem h78_79 : Mixed 28387 28388 := r28387
private theorem h79_80 : Mixed 28388 28393 := g28387
private theorem h80_81 : Mixed 28393 28394 := r28393
private theorem h79_81 : Mixed 28388 28394 := mixed_join (b:=28393) h79_80 h80_81
private theorem h78_81 : Mixed 28387 28394 := mixed_join (b:=28388) h78_79 h79_81
private theorem h81_82 : Mixed 28394 28403 := g28393
private theorem h82_83 : Mixed 28403 28404 := r28403
private theorem h83_84 : Mixed 28404 28409 := g28403
private theorem h82_84 : Mixed 28403 28409 := mixed_join (b:=28404) h82_83 h83_84
private theorem h81_84 : Mixed 28394 28409 := mixed_join (b:=28403) h81_82 h82_84
private theorem h78_84 : Mixed 28387 28409 := mixed_join (b:=28394) h78_81 h81_84
private theorem h72_84 : Mixed 28319 28409 := mixed_join (b:=28387) h72_78 h78_84
private theorem h84_85 : Mixed 28409 28410 := r28409
private theorem h85_86 : Mixed 28410 28411 := g28409
private theorem h86_87 : Mixed 28411 28412 := r28411
private theorem h85_87 : Mixed 28410 28412 := mixed_join (b:=28411) h85_86 h86_87
private theorem h84_87 : Mixed 28409 28412 := mixed_join (b:=28410) h84_85 h85_87
private theorem h87_88 : Mixed 28412 28429 := g28411
private theorem h88_89 : Mixed 28429 28430 := r28429
private theorem h89_90 : Mixed 28430 28433 := g28429
private theorem h88_90 : Mixed 28429 28433 := mixed_join (b:=28430) h88_89 h89_90
private theorem h87_90 : Mixed 28412 28433 := mixed_join (b:=28429) h87_88 h88_90
private theorem h84_90 : Mixed 28409 28433 := mixed_join (b:=28412) h84_87 h87_90
private theorem h90_91 : Mixed 28433 28434 := r28433
private theorem h91_92 : Mixed 28434 28439 := g28433
private theorem h92_93 : Mixed 28439 28440 := r28439
private theorem h91_93 : Mixed 28434 28440 := mixed_join (b:=28439) h91_92 h92_93
private theorem h90_93 : Mixed 28433 28440 := mixed_join (b:=28434) h90_91 h91_93
private theorem h93_94 : Mixed 28440 28447 := g28439
private theorem h94_95 : Mixed 28447 28448 := r28447
private theorem h95_96 : Mixed 28448 28463 := g28447
private theorem h94_96 : Mixed 28447 28463 := mixed_join (b:=28448) h94_95 h95_96
private theorem h93_96 : Mixed 28440 28463 := mixed_join (b:=28447) h93_94 h94_96
private theorem h90_96 : Mixed 28433 28463 := mixed_join (b:=28440) h90_93 h93_96
private theorem h84_96 : Mixed 28409 28463 := mixed_join (b:=28433) h84_90 h90_96
private theorem h72_96 : Mixed 28319 28463 := mixed_join (b:=28409) h72_84 h84_96
private theorem h48_96 : Mixed 28183 28463 := mixed_join (b:=28319) h48_72 h72_96
private theorem h0_96 : Mixed 27943 28463 := mixed_join (b:=28183) h0_48 h48_96
public theorem rows : Mixed 27943 28463 := h0_96
end ButheNumeric.Rect.RectGroup065
