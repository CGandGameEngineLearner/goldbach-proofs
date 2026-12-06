module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup063
private theorem s26927x0_1 : Sum (candidate 26927) 1 192 (-1262) := checked (by decide +kernel)
private theorem s26927x1_2 : Sum (candidate 26927) 193 61 651 := checked (by decide +kernel)
private theorem s26927x0_2 : Sum (candidate 26927) 1 253 (-611) := join (a:=1) (n:=192) (m:=61) (z:=(-1262)) (w:=651) s26927x0_1 s26927x1_2
private theorem p26927x0_1 : Sum (page 26927) 0 32 34222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26927x1_2 : Sum (page 26927) 32 32 (-27604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26927x0_2 : Sum (page 26927) 0 64 6618 := join (a:=0) (n:=32) (m:=32) (z:=34222) (w:=(-27604)) p26927x0_1 p26927x1_2
private theorem p26927x2_3 : Sum (page 26927) 64 32 (-35154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26927x3_4 : Sum (page 26927) 96 32 25010 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26927x4_5 : Sum (page 26927) 128 15 (-7753) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26927x3_5 : Sum (page 26927) 96 47 17257 := join (a:=96) (n:=32) (m:=15) (z:=25010) (w:=(-7753)) p26927x3_4 p26927x4_5
private theorem p26927x2_5 : Sum (page 26927) 64 79 (-17897) := join (a:=64) (n:=32) (m:=47) (z:=(-35154)) (w:=17257) p26927x2_3 p26927x3_5
private theorem p26927x0_5 : Sum (page 26927) 0 143 (-11279) := join (a:=0) (n:=64) (m:=79) (z:=6618) (w:=(-17897)) p26927x0_2 p26927x2_5
private theorem r26927 : Mixed 26927 26928 := rect_one (certify (K:=253) (blocks:=143) (s:=(-611)) (t:=(-11279)) (by decide +kernel) s26927x0_2 p26927x0_5 (by decide +kernel))
private theorem g26927 : Mixed 26928 26947 := from_sparse (skip_interval (n:=19) (w:=0x80a40018083a04058081208028082e04018080e10) (by decide +kernel))
private theorem s26947x0_1 : Sum (candidate 26947) 1 192 (-1075) := checked (by decide +kernel)
private theorem s26947x1_2 : Sum (candidate 26947) 193 61 488 := checked (by decide +kernel)
private theorem s26947x0_2 : Sum (candidate 26947) 1 253 (-587) := join (a:=1) (n:=192) (m:=61) (z:=(-1075)) (w:=488) s26947x0_1 s26947x1_2
private theorem p26947x0_1 : Sum (page 26947) 0 32 34157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26947x1_2 : Sum (page 26947) 32 32 (-27494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26947x0_2 : Sum (page 26947) 0 64 6663 := join (a:=0) (n:=32) (m:=32) (z:=34157) (w:=(-27494)) p26947x0_1 p26947x1_2
private theorem p26947x2_3 : Sum (page 26947) 64 32 (-35107) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26947x3_4 : Sum (page 26947) 96 32 24957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26947x4_5 : Sum (page 26947) 128 15 (-7816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26947x3_5 : Sum (page 26947) 96 47 17141 := join (a:=96) (n:=32) (m:=15) (z:=24957) (w:=(-7816)) p26947x3_4 p26947x4_5
private theorem p26947x2_5 : Sum (page 26947) 64 79 (-17966) := join (a:=64) (n:=32) (m:=47) (z:=(-35107)) (w:=17141) p26947x2_3 p26947x3_5
private theorem p26947x0_5 : Sum (page 26947) 0 143 (-11303) := join (a:=0) (n:=64) (m:=79) (z:=6663) (w:=(-17966)) p26947x0_2 p26947x2_5
private theorem r26947 : Mixed 26947 26948 := rect_one (certify (K:=253) (blocks:=143) (s:=(-587)) (t:=(-11303)) (by decide +kernel) s26947x0_2 p26947x0_5 (by decide +kernel))
private theorem g26947 : Mixed 26948 26951 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s26951x0_1 : Sum (candidate 26951) 1 192 (-1047) := checked (by decide +kernel)
private theorem s26951x1_2 : Sum (candidate 26951) 193 61 491 := checked (by decide +kernel)
private theorem s26951x0_2 : Sum (candidate 26951) 1 253 (-556) := join (a:=1) (n:=192) (m:=61) (z:=(-1047)) (w:=491) s26951x0_1 s26951x1_2
private theorem p26951x0_1 : Sum (page 26951) 0 32 34150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26951x1_2 : Sum (page 26951) 32 32 (-27538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26951x0_2 : Sum (page 26951) 0 64 6612 := join (a:=0) (n:=32) (m:=32) (z:=34150) (w:=(-27538)) p26951x0_1 p26951x1_2
private theorem p26951x2_3 : Sum (page 26951) 64 32 (-35114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26951x3_4 : Sum (page 26951) 96 32 24956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26951x4_5 : Sum (page 26951) 128 15 (-7788) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26951x3_5 : Sum (page 26951) 96 47 17168 := join (a:=96) (n:=32) (m:=15) (z:=24956) (w:=(-7788)) p26951x3_4 p26951x4_5
private theorem p26951x2_5 : Sum (page 26951) 64 79 (-17946) := join (a:=64) (n:=32) (m:=47) (z:=(-35114)) (w:=17168) p26951x2_3 p26951x3_5
private theorem p26951x0_5 : Sum (page 26951) 0 143 (-11334) := join (a:=0) (n:=64) (m:=79) (z:=6612) (w:=(-17946)) p26951x0_2 p26951x2_5
private theorem r26951 : Mixed 26951 26952 := rect_one (certify (K:=253) (blocks:=143) (s:=(-556)) (t:=(-11334)) (by decide +kernel) s26951x0_2 p26951x0_5 (by decide +kernel))
private theorem g26951 : Mixed 26952 26953 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s26953x0_1 : Sum (candidate 26953) 1 192 (-965) := checked (by decide +kernel)
private theorem s26953x1_2 : Sum (candidate 26953) 193 61 468 := checked (by decide +kernel)
private theorem s26953x0_2 : Sum (candidate 26953) 1 253 (-497) := join (a:=1) (n:=192) (m:=61) (z:=(-965)) (w:=468) s26953x0_1 s26953x1_2
private theorem p26953x0_1 : Sum (page 26953) 0 32 34195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26953x1_2 : Sum (page 26953) 32 32 (-27567) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26953x0_2 : Sum (page 26953) 0 64 6628 := join (a:=0) (n:=32) (m:=32) (z:=34195) (w:=(-27567)) p26953x0_1 p26953x1_2
private theorem p26953x2_3 : Sum (page 26953) 64 32 (-35134) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26953x3_4 : Sum (page 26953) 96 32 24920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26953x4_5 : Sum (page 26953) 128 15 (-7807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26953x3_5 : Sum (page 26953) 96 47 17113 := join (a:=96) (n:=32) (m:=15) (z:=24920) (w:=(-7807)) p26953x3_4 p26953x4_5
private theorem p26953x2_5 : Sum (page 26953) 64 79 (-18021) := join (a:=64) (n:=32) (m:=47) (z:=(-35134)) (w:=17113) p26953x2_3 p26953x3_5
private theorem p26953x0_5 : Sum (page 26953) 0 143 (-11393) := join (a:=0) (n:=64) (m:=79) (z:=6628) (w:=(-18021)) p26953x0_2 p26953x2_5
private theorem r26953 : Mixed 26953 26954 := rect_one (certify (K:=253) (blocks:=143) (s:=(-497)) (t:=(-11393)) (by decide +kernel) s26953x0_2 p26953x0_5 (by decide +kernel))
private theorem g26953 : Mixed 26954 26959 := from_sparse (skip_interval (n:=5) (w:=0x2038101202) (by decide +kernel))
private theorem s26959x0_1 : Sum (candidate 26959) 1 192 (-950) := checked (by decide +kernel)
private theorem s26959x1_2 : Sum (candidate 26959) 193 61 522 := checked (by decide +kernel)
private theorem s26959x0_2 : Sum (candidate 26959) 1 253 (-428) := join (a:=1) (n:=192) (m:=61) (z:=(-950)) (w:=522) s26959x0_1 s26959x1_2
private theorem p26959x0_1 : Sum (page 26959) 0 32 34149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26959x1_2 : Sum (page 26959) 32 32 (-27484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26959x0_2 : Sum (page 26959) 0 64 6665 := join (a:=0) (n:=32) (m:=32) (z:=34149) (w:=(-27484)) p26959x0_1 p26959x1_2
private theorem p26959x2_3 : Sum (page 26959) 64 32 (-35199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26959x3_4 : Sum (page 26959) 96 32 24868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26959x4_5 : Sum (page 26959) 128 15 (-7796) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26959x3_5 : Sum (page 26959) 96 47 17072 := join (a:=96) (n:=32) (m:=15) (z:=24868) (w:=(-7796)) p26959x3_4 p26959x4_5
private theorem p26959x2_5 : Sum (page 26959) 64 79 (-18127) := join (a:=64) (n:=32) (m:=47) (z:=(-35199)) (w:=17072) p26959x2_3 p26959x3_5
private theorem p26959x0_5 : Sum (page 26959) 0 143 (-11462) := join (a:=0) (n:=64) (m:=79) (z:=6665) (w:=(-18127)) p26959x0_2 p26959x2_5
private theorem r26959 : Mixed 26959 26960 := rect_one (certify (K:=253) (blocks:=143) (s:=(-428)) (t:=(-11462)) (by decide +kernel) s26959x0_2 p26959x0_5 (by decide +kernel))
private theorem g26959 : Mixed 26960 26981 := from_sparse (skip_interval (n:=21) (w:=0x4018086a200c8084a04038092a08018080a041d8080610) (by decide +kernel))
private theorem s26981x0_1 : Sum (candidate 26981) 1 192 (-1045) := checked (by decide +kernel)
private theorem s26981x1_2 : Sum (candidate 26981) 193 61 579 := checked (by decide +kernel)
private theorem s26981x0_2 : Sum (candidate 26981) 1 253 (-466) := join (a:=1) (n:=192) (m:=61) (z:=(-1045)) (w:=579) s26981x0_1 s26981x1_2
private theorem p26981x0_1 : Sum (page 26981) 0 32 34138 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26981x1_2 : Sum (page 26981) 32 32 (-27524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26981x0_2 : Sum (page 26981) 0 64 6614 := join (a:=0) (n:=32) (m:=32) (z:=34138) (w:=(-27524)) p26981x0_1 p26981x1_2
private theorem p26981x2_3 : Sum (page 26981) 64 32 (-35135) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26981x3_4 : Sum (page 26981) 96 32 24855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26981x4_5 : Sum (page 26981) 128 15 (-7758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26981x3_5 : Sum (page 26981) 96 47 17097 := join (a:=96) (n:=32) (m:=15) (z:=24855) (w:=(-7758)) p26981x3_4 p26981x4_5
private theorem p26981x2_5 : Sum (page 26981) 64 79 (-18038) := join (a:=64) (n:=32) (m:=47) (z:=(-35135)) (w:=17097) p26981x2_3 p26981x3_5
private theorem p26981x0_5 : Sum (page 26981) 0 143 (-11424) := join (a:=0) (n:=64) (m:=79) (z:=6614) (w:=(-18038)) p26981x0_2 p26981x2_5
private theorem r26981 : Mixed 26981 26982 := rect_one (certify (K:=253) (blocks:=143) (s:=(-466)) (t:=(-11424)) (by decide +kernel) s26981x0_2 p26981x0_5 (by decide +kernel))
private theorem g26981 : Mixed 26982 26987 := from_sparse (skip_interval (n:=5) (w:=0x201820f202) (by decide +kernel))
private theorem s26987x0_1 : Sum (candidate 26987) 1 192 (-988) := checked (by decide +kernel)
private theorem s26987x1_2 : Sum (candidate 26987) 193 61 503 := checked (by decide +kernel)
private theorem s26987x0_2 : Sum (candidate 26987) 1 253 (-485) := join (a:=1) (n:=192) (m:=61) (z:=(-988)) (w:=503) s26987x0_1 s26987x1_2
private theorem p26987x0_1 : Sum (page 26987) 0 32 34049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26987x1_2 : Sum (page 26987) 32 32 (-27505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26987x0_2 : Sum (page 26987) 0 64 6544 := join (a:=0) (n:=32) (m:=32) (z:=34049) (w:=(-27505)) p26987x0_1 p26987x1_2
private theorem p26987x2_3 : Sum (page 26987) 64 32 (-35027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26987x3_4 : Sum (page 26987) 96 32 24858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26987x4_5 : Sum (page 26987) 128 15 (-7780) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26987x3_5 : Sum (page 26987) 96 47 17078 := join (a:=96) (n:=32) (m:=15) (z:=24858) (w:=(-7780)) p26987x3_4 p26987x4_5
private theorem p26987x2_5 : Sum (page 26987) 64 79 (-17949) := join (a:=64) (n:=32) (m:=47) (z:=(-35027)) (w:=17078) p26987x2_3 p26987x3_5
private theorem p26987x0_5 : Sum (page 26987) 0 143 (-11405) := join (a:=0) (n:=64) (m:=79) (z:=6544) (w:=(-17949)) p26987x0_2 p26987x2_5
private theorem r26987 : Mixed 26987 26988 := rect_one (certify (K:=253) (blocks:=143) (s:=(-485)) (t:=(-11405)) (by decide +kernel) s26987x0_2 p26987x0_5 (by decide +kernel))
private theorem g26987 : Mixed 26988 26993 := from_sparse (skip_interval (n:=5) (w:=0x10048091204) (by decide +kernel))
private theorem s26993x0_1 : Sum (candidate 26993) 1 192 (-1070) := checked (by decide +kernel)
private theorem s26993x1_2 : Sum (candidate 26993) 193 60 510 := checked (by decide +kernel)
private theorem s26993x0_2 : Sum (candidate 26993) 1 252 (-560) := join (a:=1) (n:=192) (m:=60) (z:=(-1070)) (w:=510) s26993x0_1 s26993x1_2
private theorem p26993x0_1 : Sum (page 26993) 0 32 34116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26993x1_2 : Sum (page 26993) 32 32 (-27455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26993x0_2 : Sum (page 26993) 0 64 6661 := join (a:=0) (n:=32) (m:=32) (z:=34116) (w:=(-27455)) p26993x0_1 p26993x1_2
private theorem p26993x2_3 : Sum (page 26993) 64 32 (-35029) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26993x3_4 : Sum (page 26993) 96 32 24889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26993x4_5 : Sum (page 26993) 128 15 (-7804) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26993x3_5 : Sum (page 26993) 96 47 17085 := join (a:=96) (n:=32) (m:=15) (z:=24889) (w:=(-7804)) p26993x3_4 p26993x4_5
private theorem p26993x2_5 : Sum (page 26993) 64 79 (-17944) := join (a:=64) (n:=32) (m:=47) (z:=(-35029)) (w:=17085) p26993x2_3 p26993x3_5
private theorem p26993x0_5 : Sum (page 26993) 0 143 (-11283) := join (a:=0) (n:=64) (m:=79) (z:=6661) (w:=(-17944)) p26993x0_2 p26993x2_5
private theorem r26993 : Mixed 26993 26994 := rect_one (certify (K:=252) (blocks:=143) (s:=(-560)) (t:=(-11283)) (by decide +kernel) s26993x0_2 p26993x0_5 (by decide +kernel))
private theorem g26993 : Mixed 26994 27011 := from_sparse (skip_interval (n:=17) (w:=0x204a00e202028100602068206202018100a02) (by decide +kernel))
private theorem s27011x0_1 : Sum (candidate 27011) 1 192 (-1212) := checked (by decide +kernel)
private theorem s27011x1_2 : Sum (candidate 27011) 193 60 601 := checked (by decide +kernel)
private theorem s27011x0_2 : Sum (candidate 27011) 1 252 (-611) := join (a:=1) (n:=192) (m:=60) (z:=(-1212)) (w:=601) s27011x0_1 s27011x1_2
private theorem p27011x0_1 : Sum (page 27011) 0 32 34061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27011x1_2 : Sum (page 27011) 32 32 (-27429) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27011x0_2 : Sum (page 27011) 0 64 6632 := join (a:=0) (n:=32) (m:=32) (z:=34061) (w:=(-27429)) p27011x0_1 p27011x1_2
private theorem p27011x2_3 : Sum (page 27011) 64 32 (-35050) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27011x3_4 : Sum (page 27011) 96 32 24936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27011x4_5 : Sum (page 27011) 128 15 (-7750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27011x3_5 : Sum (page 27011) 96 47 17186 := join (a:=96) (n:=32) (m:=15) (z:=24936) (w:=(-7750)) p27011x3_4 p27011x4_5
private theorem p27011x2_5 : Sum (page 27011) 64 79 (-17864) := join (a:=64) (n:=32) (m:=47) (z:=(-35050)) (w:=17186) p27011x2_3 p27011x3_5
private theorem p27011x0_5 : Sum (page 27011) 0 143 (-11232) := join (a:=0) (n:=64) (m:=79) (z:=6632) (w:=(-17864)) p27011x0_2 p27011x2_5
private theorem r27011 : Mixed 27011 27012 := rect_one (certify (K:=252) (blocks:=143) (s:=(-611)) (t:=(-11232)) (by decide +kernel) s27011x0_2 p27011x0_5 (by decide +kernel))
private theorem g27011 : Mixed 27012 27017 := from_sparse (skip_interval (n:=5) (w:=0x8018080e04) (by decide +kernel))
private theorem s27017x0_1 : Sum (candidate 27017) 1 192 (-1181) := checked (by decide +kernel)
private theorem s27017x1_2 : Sum (candidate 27017) 193 60 645 := checked (by decide +kernel)
private theorem s27017x0_2 : Sum (candidate 27017) 1 252 (-536) := join (a:=1) (n:=192) (m:=60) (z:=(-1181)) (w:=645) s27017x0_1 s27017x1_2
private theorem p27017x0_1 : Sum (page 27017) 0 32 34130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27017x1_2 : Sum (page 27017) 32 32 (-27517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27017x0_2 : Sum (page 27017) 0 64 6613 := join (a:=0) (n:=32) (m:=32) (z:=34130) (w:=(-27517)) p27017x0_1 p27017x1_2
private theorem p27017x2_3 : Sum (page 27017) 64 32 (-35121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27017x3_4 : Sum (page 27017) 96 32 24945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27017x4_5 : Sum (page 27017) 128 15 (-7744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27017x3_5 : Sum (page 27017) 96 47 17201 := join (a:=96) (n:=32) (m:=15) (z:=24945) (w:=(-7744)) p27017x3_4 p27017x4_5
private theorem p27017x2_5 : Sum (page 27017) 64 79 (-17920) := join (a:=64) (n:=32) (m:=47) (z:=(-35121)) (w:=17201) p27017x2_3 p27017x3_5
private theorem p27017x0_5 : Sum (page 27017) 0 143 (-11307) := join (a:=0) (n:=64) (m:=79) (z:=6613) (w:=(-17920)) p27017x0_2 p27017x2_5
private theorem r27017 : Mixed 27017 27018 := rect_one (certify (K:=252) (blocks:=143) (s:=(-536)) (t:=(-11307)) (by decide +kernel) s27017x0_2 p27017x0_5 (by decide +kernel))
private theorem g27017 : Mixed 27018 27031 := from_sparse (skip_interval (n:=13) (w:=0x24b81036020c8407a02018105202) (by decide +kernel))
private theorem s27031x0_1 : Sum (candidate 27031) 1 192 (-1084) := checked (by decide +kernel)
private theorem s27031x1_2 : Sum (candidate 27031) 193 60 544 := checked (by decide +kernel)
private theorem s27031x0_2 : Sum (candidate 27031) 1 252 (-540) := join (a:=1) (n:=192) (m:=60) (z:=(-1084)) (w:=544) s27031x0_1 s27031x1_2
private theorem p27031x0_1 : Sum (page 27031) 0 32 34087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27031x1_2 : Sum (page 27031) 32 32 (-27448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27031x0_2 : Sum (page 27031) 0 64 6639 := join (a:=0) (n:=32) (m:=32) (z:=34087) (w:=(-27448)) p27031x0_1 p27031x1_2
private theorem p27031x2_3 : Sum (page 27031) 64 32 (-35077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27031x3_4 : Sum (page 27031) 96 32 24884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27031x4_5 : Sum (page 27031) 128 15 (-7749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27031x3_5 : Sum (page 27031) 96 47 17135 := join (a:=96) (n:=32) (m:=15) (z:=24884) (w:=(-7749)) p27031x3_4 p27031x4_5
private theorem p27031x2_5 : Sum (page 27031) 64 79 (-17942) := join (a:=64) (n:=32) (m:=47) (z:=(-35077)) (w:=17135) p27031x2_3 p27031x3_5
private theorem p27031x0_5 : Sum (page 27031) 0 143 (-11303) := join (a:=0) (n:=64) (m:=79) (z:=6639) (w:=(-17942)) p27031x0_2 p27031x2_5
private theorem r27031 : Mixed 27031 27032 := rect_one (certify (K:=252) (blocks:=143) (s:=(-540)) (t:=(-11303)) (by decide +kernel) s27031x0_2 p27031x0_5 (by decide +kernel))
private theorem g27031 : Mixed 27032 27043 := from_sparse (skip_interval (n:=11) (w:=0x80e20018082604028080608) (by decide +kernel))
private theorem s27043x0_1 : Sum (candidate 27043) 1 192 (-1078) := checked (by decide +kernel)
private theorem s27043x1_2 : Sum (candidate 27043) 193 60 575 := checked (by decide +kernel)
private theorem s27043x0_2 : Sum (candidate 27043) 1 252 (-503) := join (a:=1) (n:=192) (m:=60) (z:=(-1078)) (w:=575) s27043x0_1 s27043x1_2
private theorem p27043x0_1 : Sum (page 27043) 0 32 34029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27043x1_2 : Sum (page 27043) 32 32 (-27419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27043x0_2 : Sum (page 27043) 0 64 6610 := join (a:=0) (n:=32) (m:=32) (z:=34029) (w:=(-27419)) p27043x0_1 p27043x1_2
private theorem p27043x2_3 : Sum (page 27043) 64 32 (-35002) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27043x3_4 : Sum (page 27043) 96 32 24835 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27043x4_5 : Sum (page 27043) 128 15 (-7783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27043x3_5 : Sum (page 27043) 96 47 17052 := join (a:=96) (n:=32) (m:=15) (z:=24835) (w:=(-7783)) p27043x3_4 p27043x4_5
private theorem p27043x2_5 : Sum (page 27043) 64 79 (-17950) := join (a:=64) (n:=32) (m:=47) (z:=(-35002)) (w:=17052) p27043x2_3 p27043x3_5
private theorem p27043x0_5 : Sum (page 27043) 0 143 (-11340) := join (a:=0) (n:=64) (m:=79) (z:=6610) (w:=(-17950)) p27043x0_2 p27043x2_5
private theorem r27043 : Mixed 27043 27044 := rect_one (certify (K:=252) (blocks:=143) (s:=(-503)) (t:=(-11340)) (by decide +kernel) s27043x0_2 p27043x0_5 (by decide +kernel))
private theorem g27043 : Mixed 27044 27059 := from_sparse (skip_interval (n:=15) (w:=0x80610028081a04018081608088081204) (by decide +kernel))
private theorem s27059x0_1 : Sum (candidate 27059) 1 192 (-992) := checked (by decide +kernel)
private theorem s27059x1_2 : Sum (candidate 27059) 193 60 529 := checked (by decide +kernel)
private theorem s27059x0_2 : Sum (candidate 27059) 1 252 (-463) := join (a:=1) (n:=192) (m:=60) (z:=(-992)) (w:=529) s27059x0_1 s27059x1_2
private theorem p27059x0_1 : Sum (page 27059) 0 32 34011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27059x1_2 : Sum (page 27059) 32 32 (-27447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27059x0_2 : Sum (page 27059) 0 64 6564 := join (a:=0) (n:=32) (m:=32) (z:=34011) (w:=(-27447)) p27059x0_1 p27059x1_2
private theorem p27059x2_3 : Sum (page 27059) 64 32 (-34950) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27059x3_4 : Sum (page 27059) 96 32 24785 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27059x4_5 : Sum (page 27059) 128 15 (-7779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27059x3_5 : Sum (page 27059) 96 47 17006 := join (a:=96) (n:=32) (m:=15) (z:=24785) (w:=(-7779)) p27059x3_4 p27059x4_5
private theorem p27059x2_5 : Sum (page 27059) 64 79 (-17944) := join (a:=64) (n:=32) (m:=47) (z:=(-34950)) (w:=17006) p27059x2_3 p27059x3_5
private theorem p27059x0_5 : Sum (page 27059) 0 143 (-11380) := join (a:=0) (n:=64) (m:=79) (z:=6564) (w:=(-17944)) p27059x0_2 p27059x2_5
private theorem r27059 : Mixed 27059 27060 := rect_one (certify (K:=252) (blocks:=143) (s:=(-463)) (t:=(-11380)) (by decide +kernel) s27059x0_2 p27059x0_5 (by decide +kernel))
private theorem g27059 : Mixed 27060 27061 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s27061x0_1 : Sum (candidate 27061) 1 192 (-1013) := checked (by decide +kernel)
private theorem s27061x1_2 : Sum (candidate 27061) 193 60 561 := checked (by decide +kernel)
private theorem s27061x0_2 : Sum (candidate 27061) 1 252 (-452) := join (a:=1) (n:=192) (m:=60) (z:=(-1013)) (w:=561) s27061x0_1 s27061x1_2
private theorem p27061x0_1 : Sum (page 27061) 0 32 34034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27061x1_2 : Sum (page 27061) 32 32 (-27428) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27061x0_2 : Sum (page 27061) 0 64 6606 := join (a:=0) (n:=32) (m:=32) (z:=34034) (w:=(-27428)) p27061x0_1 p27061x1_2
private theorem p27061x2_3 : Sum (page 27061) 64 32 (-34955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27061x3_4 : Sum (page 27061) 96 32 24751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27061x4_5 : Sum (page 27061) 128 15 (-7793) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27061x3_5 : Sum (page 27061) 96 47 16958 := join (a:=96) (n:=32) (m:=15) (z:=24751) (w:=(-7793)) p27061x3_4 p27061x4_5
private theorem p27061x2_5 : Sum (page 27061) 64 79 (-17997) := join (a:=64) (n:=32) (m:=47) (z:=(-34955)) (w:=16958) p27061x2_3 p27061x3_5
private theorem p27061x0_5 : Sum (page 27061) 0 143 (-11391) := join (a:=0) (n:=64) (m:=79) (z:=6606) (w:=(-17997)) p27061x0_2 p27061x2_5
private theorem r27061 : Mixed 27061 27062 := rect_one (certify (K:=252) (blocks:=143) (s:=(-452)) (t:=(-11391)) (by decide +kernel) s27061x0_2 p27061x0_5 (by decide +kernel))
private theorem g27061 : Mixed 27062 27067 := from_sparse (skip_interval (n:=5) (w:=0x2028201202) (by decide +kernel))
private theorem s27067x0_1 : Sum (candidate 27067) 1 192 (-996) := checked (by decide +kernel)
private theorem s27067x1_2 : Sum (candidate 27067) 193 60 531 := checked (by decide +kernel)
private theorem s27067x0_2 : Sum (candidate 27067) 1 252 (-465) := join (a:=1) (n:=192) (m:=60) (z:=(-996)) (w:=531) s27067x0_1 s27067x1_2
private theorem p27067x0_1 : Sum (page 27067) 0 32 34005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27067x1_2 : Sum (page 27067) 32 32 (-27429) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27067x0_2 : Sum (page 27067) 0 64 6576 := join (a:=0) (n:=32) (m:=32) (z:=34005) (w:=(-27429)) p27067x0_1 p27067x1_2
private theorem p27067x2_3 : Sum (page 27067) 64 32 (-34954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27067x3_4 : Sum (page 27067) 96 32 24746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27067x4_5 : Sum (page 27067) 128 15 (-7746) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27067x3_5 : Sum (page 27067) 96 47 17000 := join (a:=96) (n:=32) (m:=15) (z:=24746) (w:=(-7746)) p27067x3_4 p27067x4_5
private theorem p27067x2_5 : Sum (page 27067) 64 79 (-17954) := join (a:=64) (n:=32) (m:=47) (z:=(-34954)) (w:=17000) p27067x2_3 p27067x3_5
private theorem p27067x0_5 : Sum (page 27067) 0 143 (-11378) := join (a:=0) (n:=64) (m:=79) (z:=6576) (w:=(-17954)) p27067x0_2 p27067x2_5
private theorem r27067 : Mixed 27067 27068 := rect_one (certify (K:=252) (blocks:=143) (s:=(-465)) (t:=(-11378)) (by decide +kernel) s27067x0_2 p27067x0_5 (by decide +kernel))
private theorem g27067 : Mixed 27068 27073 := from_sparse (skip_interval (n:=5) (w:=0x40058080604) (by decide +kernel))
private theorem s27073x0_1 : Sum (candidate 27073) 1 192 (-974) := checked (by decide +kernel)
private theorem s27073x1_2 : Sum (candidate 27073) 193 60 516 := checked (by decide +kernel)
private theorem s27073x0_2 : Sum (candidate 27073) 1 252 (-458) := join (a:=1) (n:=192) (m:=60) (z:=(-974)) (w:=516) s27073x0_1 s27073x1_2
private theorem p27073x0_1 : Sum (page 27073) 0 32 33985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27073x1_2 : Sum (page 27073) 32 32 (-27361) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27073x0_2 : Sum (page 27073) 0 64 6624 := join (a:=0) (n:=32) (m:=32) (z:=33985) (w:=(-27361)) p27073x0_1 p27073x1_2
private theorem p27073x2_3 : Sum (page 27073) 64 32 (-35026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27073x3_4 : Sum (page 27073) 96 32 24768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27073x4_5 : Sum (page 27073) 128 15 (-7751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27073x3_5 : Sum (page 27073) 96 47 17017 := join (a:=96) (n:=32) (m:=15) (z:=24768) (w:=(-7751)) p27073x3_4 p27073x4_5
private theorem p27073x2_5 : Sum (page 27073) 64 79 (-18009) := join (a:=64) (n:=32) (m:=47) (z:=(-35026)) (w:=17017) p27073x2_3 p27073x3_5
private theorem p27073x0_5 : Sum (page 27073) 0 143 (-11385) := join (a:=0) (n:=64) (m:=79) (z:=6624) (w:=(-18009)) p27073x0_2 p27073x2_5
private theorem r27073 : Mixed 27073 27074 := rect_one (certify (K:=252) (blocks:=143) (s:=(-458)) (t:=(-11385)) (by decide +kernel) s27073x0_2 p27073x0_5 (by decide +kernel))
private theorem g27073 : Mixed 27074 27077 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s27077x0_1 : Sum (candidate 27077) 1 192 (-975) := checked (by decide +kernel)
private theorem s27077x1_2 : Sum (candidate 27077) 193 60 500 := checked (by decide +kernel)
private theorem s27077x0_2 : Sum (candidate 27077) 1 252 (-475) := join (a:=1) (n:=192) (m:=60) (z:=(-975)) (w:=500) s27077x0_1 s27077x1_2
private theorem p27077x0_1 : Sum (page 27077) 0 32 34008 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27077x1_2 : Sum (page 27077) 32 32 (-27400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27077x0_2 : Sum (page 27077) 0 64 6608 := join (a:=0) (n:=32) (m:=32) (z:=34008) (w:=(-27400)) p27077x0_1 p27077x1_2
private theorem p27077x2_3 : Sum (page 27077) 64 32 (-35024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27077x3_4 : Sum (page 27077) 96 32 24824 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27077x4_5 : Sum (page 27077) 128 15 (-7776) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27077x3_5 : Sum (page 27077) 96 47 17048 := join (a:=96) (n:=32) (m:=15) (z:=24824) (w:=(-7776)) p27077x3_4 p27077x4_5
private theorem p27077x2_5 : Sum (page 27077) 64 79 (-17976) := join (a:=64) (n:=32) (m:=47) (z:=(-35024)) (w:=17048) p27077x2_3 p27077x3_5
private theorem p27077x0_5 : Sum (page 27077) 0 143 (-11368) := join (a:=0) (n:=64) (m:=79) (z:=6608) (w:=(-17976)) p27077x0_2 p27077x2_5
private theorem r27077 : Mixed 27077 27078 := rect_one (certify (K:=252) (blocks:=143) (s:=(-475)) (t:=(-11368)) (by decide +kernel) s27077x0_2 p27077x0_5 (by decide +kernel))
private theorem g27077 : Mixed 27078 27091 := from_sparse (skip_interval (n:=13) (w:=0x2338400602028100e020d8201a02) (by decide +kernel))
private theorem s27091x0_1 : Sum (candidate 27091) 1 192 (-899) := checked (by decide +kernel)
private theorem s27091x1_2 : Sum (candidate 27091) 193 60 448 := checked (by decide +kernel)
private theorem s27091x0_2 : Sum (candidate 27091) 1 252 (-451) := join (a:=1) (n:=192) (m:=60) (z:=(-899)) (w:=448) s27091x0_1 s27091x1_2
private theorem p27091x0_1 : Sum (page 27091) 0 32 33967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27091x1_2 : Sum (page 27091) 32 32 (-27466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27091x0_2 : Sum (page 27091) 0 64 6501 := join (a:=0) (n:=32) (m:=32) (z:=33967) (w:=(-27466)) p27091x0_1 p27091x1_2
private theorem p27091x2_3 : Sum (page 27091) 64 32 (-35027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27091x3_4 : Sum (page 27091) 96 32 24888 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27091x4_5 : Sum (page 27091) 128 15 (-7754) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27091x3_5 : Sum (page 27091) 96 47 17134 := join (a:=96) (n:=32) (m:=15) (z:=24888) (w:=(-7754)) p27091x3_4 p27091x4_5
private theorem p27091x2_5 : Sum (page 27091) 64 79 (-17893) := join (a:=64) (n:=32) (m:=47) (z:=(-35027)) (w:=17134) p27091x2_3 p27091x3_5
private theorem p27091x0_5 : Sum (page 27091) 0 143 (-11392) := join (a:=0) (n:=64) (m:=79) (z:=6501) (w:=(-17893)) p27091x0_2 p27091x2_5
private theorem r27091 : Mixed 27091 27092 := rect_one (certify (K:=252) (blocks:=143) (s:=(-451)) (t:=(-11392)) (by decide +kernel) s27091x0_2 p27091x0_5 (by decide +kernel))
private theorem g27091 : Mixed 27092 27103 := from_sparse (skip_interval (n:=11) (w:=0x85204048089e08028080604) (by decide +kernel))
private theorem s27103x0_1 : Sum (candidate 27103) 1 192 (-964) := checked (by decide +kernel)
private theorem s27103x1_2 : Sum (candidate 27103) 193 59 446 := checked (by decide +kernel)
private theorem s27103x0_2 : Sum (candidate 27103) 1 251 (-518) := join (a:=1) (n:=192) (m:=59) (z:=(-964)) (w:=446) s27103x0_1 s27103x1_2
private theorem p27103x0_1 : Sum (page 27103) 0 32 33991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27103x1_2 : Sum (page 27103) 32 32 (-27362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27103x0_2 : Sum (page 27103) 0 64 6629 := join (a:=0) (n:=32) (m:=32) (z:=33991) (w:=(-27362)) p27103x0_1 p27103x1_2
private theorem p27103x2_3 : Sum (page 27103) 64 32 (-34944) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27103x3_4 : Sum (page 27103) 96 32 24816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27103x4_5 : Sum (page 27103) 128 15 (-7779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27103x3_5 : Sum (page 27103) 96 47 17037 := join (a:=96) (n:=32) (m:=15) (z:=24816) (w:=(-7779)) p27103x3_4 p27103x4_5
private theorem p27103x2_5 : Sum (page 27103) 64 79 (-17907) := join (a:=64) (n:=32) (m:=47) (z:=(-34944)) (w:=17037) p27103x2_3 p27103x3_5
private theorem p27103x0_5 : Sum (page 27103) 0 143 (-11278) := join (a:=0) (n:=64) (m:=79) (z:=6629) (w:=(-17907)) p27103x0_2 p27103x2_5
private theorem r27103 : Mixed 27103 27104 := rect_one (certify (K:=251) (blocks:=143) (s:=(-518)) (t:=(-11278)) (by decide +kernel) s27103x0_2 p27103x0_5 (by decide +kernel))
private theorem g27103 : Mixed 27104 27107 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s27107x0_1 : Sum (candidate 27107) 1 192 (-1022) := checked (by decide +kernel)
private theorem s27107x1_2 : Sum (candidate 27107) 193 59 460 := checked (by decide +kernel)
private theorem s27107x0_2 : Sum (candidate 27107) 1 251 (-562) := join (a:=1) (n:=192) (m:=59) (z:=(-1022)) (w:=460) s27107x0_1 s27107x1_2
private theorem p27107x0_1 : Sum (page 27107) 0 32 33968 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27107x1_2 : Sum (page 27107) 32 32 (-27328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27107x0_2 : Sum (page 27107) 0 64 6640 := join (a:=0) (n:=32) (m:=32) (z:=33968) (w:=(-27328)) p27107x0_1 p27107x1_2
private theorem p27107x2_3 : Sum (page 27107) 64 32 (-34933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27107x3_4 : Sum (page 27107) 96 32 24802 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27107x4_5 : Sum (page 27107) 128 15 (-7743) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27107x3_5 : Sum (page 27107) 96 47 17059 := join (a:=96) (n:=32) (m:=15) (z:=24802) (w:=(-7743)) p27107x3_4 p27107x4_5
private theorem p27107x2_5 : Sum (page 27107) 64 79 (-17874) := join (a:=64) (n:=32) (m:=47) (z:=(-34933)) (w:=17059) p27107x2_3 p27107x3_5
private theorem p27107x0_5 : Sum (page 27107) 0 143 (-11234) := join (a:=0) (n:=64) (m:=79) (z:=6640) (w:=(-17874)) p27107x0_2 p27107x2_5
private theorem r27107 : Mixed 27107 27108 := rect_one (certify (K:=251) (blocks:=143) (s:=(-562)) (t:=(-11234)) (by decide +kernel) s27107x0_2 p27107x0_5 (by decide +kernel))
private theorem g27107 : Mixed 27108 27109 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s27109x0_1 : Sum (candidate 27109) 1 192 (-1047) := checked (by decide +kernel)
private theorem s27109x1_2 : Sum (candidate 27109) 193 59 509 := checked (by decide +kernel)
private theorem s27109x0_2 : Sum (candidate 27109) 1 251 (-538) := join (a:=1) (n:=192) (m:=59) (z:=(-1047)) (w:=509) s27109x0_1 s27109x1_2
private theorem p27109x0_1 : Sum (page 27109) 0 32 33927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27109x1_2 : Sum (page 27109) 32 32 (-27281) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27109x0_2 : Sum (page 27109) 0 64 6646 := join (a:=0) (n:=32) (m:=32) (z:=33927) (w:=(-27281)) p27109x0_1 p27109x1_2
private theorem p27109x2_3 : Sum (page 27109) 64 32 (-34992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27109x3_4 : Sum (page 27109) 96 32 24827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27109x4_5 : Sum (page 27109) 128 15 (-7739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27109x3_5 : Sum (page 27109) 96 47 17088 := join (a:=96) (n:=32) (m:=15) (z:=24827) (w:=(-7739)) p27109x3_4 p27109x4_5
private theorem p27109x2_5 : Sum (page 27109) 64 79 (-17904) := join (a:=64) (n:=32) (m:=47) (z:=(-34992)) (w:=17088) p27109x2_3 p27109x3_5
private theorem p27109x0_5 : Sum (page 27109) 0 143 (-11258) := join (a:=0) (n:=64) (m:=79) (z:=6646) (w:=(-17904)) p27109x0_2 p27109x2_5
private theorem r27109 : Mixed 27109 27110 := rect_one (certify (K:=251) (blocks:=143) (s:=(-538)) (t:=(-11258)) (by decide +kernel) s27109x0_2 p27109x0_5 (by decide +kernel))
private theorem g27109 : Mixed 27110 27127 := from_sparse (skip_interval (n:=17) (w:=0x23e8100602128405e02048100a02098200602) (by decide +kernel))
private theorem s27127x0_1 : Sum (candidate 27127) 1 192 (-1047) := checked (by decide +kernel)
private theorem s27127x1_2 : Sum (candidate 27127) 193 59 490 := checked (by decide +kernel)
private theorem s27127x0_2 : Sum (candidate 27127) 1 251 (-557) := join (a:=1) (n:=192) (m:=59) (z:=(-1047)) (w:=490) s27127x0_1 s27127x1_2
private theorem p27127x0_1 : Sum (page 27127) 0 32 33903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27127x1_2 : Sum (page 27127) 32 32 (-27375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27127x0_2 : Sum (page 27127) 0 64 6528 := join (a:=0) (n:=32) (m:=32) (z:=33903) (w:=(-27375)) p27127x0_1 p27127x1_2
private theorem p27127x2_3 : Sum (page 27127) 64 32 (-34863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27127x3_4 : Sum (page 27127) 96 32 24800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27127x4_5 : Sum (page 27127) 128 15 (-7704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27127x3_5 : Sum (page 27127) 96 47 17096 := join (a:=96) (n:=32) (m:=15) (z:=24800) (w:=(-7704)) p27127x3_4 p27127x4_5
private theorem p27127x2_5 : Sum (page 27127) 64 79 (-17767) := join (a:=64) (n:=32) (m:=47) (z:=(-34863)) (w:=17096) p27127x2_3 p27127x3_5
private theorem p27127x0_5 : Sum (page 27127) 0 143 (-11239) := join (a:=0) (n:=64) (m:=79) (z:=6528) (w:=(-17767)) p27127x0_2 p27127x2_5
private theorem r27127 : Mixed 27127 27128 := rect_one (certify (K:=251) (blocks:=143) (s:=(-557)) (t:=(-11239)) (by decide +kernel) s27127x0_2 p27127x0_5 (by decide +kernel))
private theorem g27127 : Mixed 27128 27143 := from_sparse (skip_interval (n:=15) (w:=0x80604038081635288085604068080608) (by decide +kernel))
private theorem s27143x0_1 : Sum (candidate 27143) 1 192 (-805) := checked (by decide +kernel)
private theorem s27143x1_2 : Sum (candidate 27143) 193 59 468 := checked (by decide +kernel)
private theorem s27143x0_2 : Sum (candidate 27143) 1 251 (-337) := join (a:=1) (n:=192) (m:=59) (z:=(-805)) (w:=468) s27143x0_1 s27143x1_2
private theorem p27143x0_1 : Sum (page 27143) 0 32 33947 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27143x1_2 : Sum (page 27143) 32 32 (-27376) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27143x0_2 : Sum (page 27143) 0 64 6571 := join (a:=0) (n:=32) (m:=32) (z:=33947) (w:=(-27376)) p27143x0_1 p27143x1_2
private theorem p27143x2_3 : Sum (page 27143) 64 32 (-34941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27143x3_4 : Sum (page 27143) 96 32 24660 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27143x4_5 : Sum (page 27143) 128 15 (-7749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27143x3_5 : Sum (page 27143) 96 47 16911 := join (a:=96) (n:=32) (m:=15) (z:=24660) (w:=(-7749)) p27143x3_4 p27143x4_5
private theorem p27143x2_5 : Sum (page 27143) 64 79 (-18030) := join (a:=64) (n:=32) (m:=47) (z:=(-34941)) (w:=16911) p27143x2_3 p27143x3_5
private theorem p27143x0_5 : Sum (page 27143) 0 143 (-11459) := join (a:=0) (n:=64) (m:=79) (z:=6571) (w:=(-18030)) p27143x0_2 p27143x2_5
private theorem r27143 : Mixed 27143 27144 := rect_one (certify (K:=251) (blocks:=143) (s:=(-337)) (t:=(-11459)) (by decide +kernel) s27143x0_2 p27143x0_5 (by decide +kernel))
private theorem g27143 : Mixed 27144 27179 := from_sparse (skip_interval (n:=35) (w:=0x806080c8083a0404808ca200380806040b8093a08018081a04028081210098082204018080a08) (by decide +kernel))
private theorem s27179x0_1 : Sum (candidate 27179) 1 192 (-1034) := checked (by decide +kernel)
private theorem s27179x1_2 : Sum (candidate 27179) 193 59 417 := checked (by decide +kernel)
private theorem s27179x0_2 : Sum (candidate 27179) 1 251 (-617) := join (a:=1) (n:=192) (m:=59) (z:=(-1034)) (w:=417) s27179x0_1 s27179x1_2
private theorem p27179x0_1 : Sum (page 27179) 0 32 33916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27179x1_2 : Sum (page 27179) 32 32 (-27325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27179x0_2 : Sum (page 27179) 0 64 6591 := join (a:=0) (n:=32) (m:=32) (z:=33916) (w:=(-27325)) p27179x0_1 p27179x1_2
private theorem p27179x2_3 : Sum (page 27179) 64 32 (-34809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27179x3_4 : Sum (page 27179) 96 32 24762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27179x4_5 : Sum (page 27179) 128 15 (-7723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27179x3_5 : Sum (page 27179) 96 47 17039 := join (a:=96) (n:=32) (m:=15) (z:=24762) (w:=(-7723)) p27179x3_4 p27179x4_5
private theorem p27179x2_5 : Sum (page 27179) 64 79 (-17770) := join (a:=64) (n:=32) (m:=47) (z:=(-34809)) (w:=17039) p27179x2_3 p27179x3_5
private theorem p27179x0_5 : Sum (page 27179) 0 143 (-11179) := join (a:=0) (n:=64) (m:=79) (z:=6591) (w:=(-17770)) p27179x0_2 p27179x2_5
private theorem r27179 : Mixed 27179 27180 := rect_one (certify (K:=251) (blocks:=143) (s:=(-617)) (t:=(-11179)) (by decide +kernel) s27179x0_2 p27179x0_5 (by decide +kernel))
private theorem g27179 : Mixed 27180 27191 := from_sparse (skip_interval (n:=11) (w:=0x836040f8080a10018080e04) (by decide +kernel))
private theorem s27191x0_1 : Sum (candidate 27191) 1 192 (-1064) := checked (by decide +kernel)
private theorem s27191x1_2 : Sum (candidate 27191) 193 59 513 := checked (by decide +kernel)
private theorem s27191x0_2 : Sum (candidate 27191) 1 251 (-551) := join (a:=1) (n:=192) (m:=59) (z:=(-1064)) (w:=513) s27191x0_1 s27191x1_2
private theorem p27191x0_1 : Sum (page 27191) 0 32 33848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27191x1_2 : Sum (page 27191) 32 32 (-27254) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27191x0_2 : Sum (page 27191) 0 64 6594 := join (a:=0) (n:=32) (m:=32) (z:=33848) (w:=(-27254)) p27191x0_1 p27191x1_2
private theorem p27191x2_3 : Sum (page 27191) 64 32 (-34899) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27191x3_4 : Sum (page 27191) 96 32 24766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27191x4_5 : Sum (page 27191) 128 15 (-7706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27191x3_5 : Sum (page 27191) 96 47 17060 := join (a:=96) (n:=32) (m:=15) (z:=24766) (w:=(-7706)) p27191x3_4 p27191x4_5
private theorem p27191x2_5 : Sum (page 27191) 64 79 (-17839) := join (a:=64) (n:=32) (m:=47) (z:=(-34899)) (w:=17060) p27191x2_3 p27191x3_5
private theorem p27191x0_5 : Sum (page 27191) 0 143 (-11245) := join (a:=0) (n:=64) (m:=79) (z:=6594) (w:=(-17839)) p27191x0_2 p27191x2_5
private theorem r27191 : Mixed 27191 27192 := rect_one (certify (K:=251) (blocks:=143) (s:=(-551)) (t:=(-11245)) (by decide +kernel) s27191x0_2 p27191x0_5 (by decide +kernel))
private theorem g27191 : Mixed 27192 27197 := from_sparse (skip_interval (n:=5) (w:=0x4018088e08) (by decide +kernel))
private theorem s27197x0_1 : Sum (candidate 27197) 1 192 (-1012) := checked (by decide +kernel)
private theorem s27197x1_2 : Sum (candidate 27197) 193 59 502 := checked (by decide +kernel)
private theorem s27197x0_2 : Sum (candidate 27197) 1 251 (-510) := join (a:=1) (n:=192) (m:=59) (z:=(-1012)) (w:=502) s27197x0_1 s27197x1_2
private theorem p27197x0_1 : Sum (page 27197) 0 32 33831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27197x1_2 : Sum (page 27197) 32 32 (-27312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27197x0_2 : Sum (page 27197) 0 64 6519 := join (a:=0) (n:=32) (m:=32) (z:=33831) (w:=(-27312)) p27197x0_1 p27197x1_2
private theorem p27197x2_3 : Sum (page 27197) 64 32 (-34833) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27197x3_4 : Sum (page 27197) 96 32 24735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27197x4_5 : Sum (page 27197) 128 15 (-7707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27197x3_5 : Sum (page 27197) 96 47 17028 := join (a:=96) (n:=32) (m:=15) (z:=24735) (w:=(-7707)) p27197x3_4 p27197x4_5
private theorem p27197x2_5 : Sum (page 27197) 64 79 (-17805) := join (a:=64) (n:=32) (m:=47) (z:=(-34833)) (w:=17028) p27197x2_3 p27197x3_5
private theorem p27197x0_5 : Sum (page 27197) 0 143 (-11286) := join (a:=0) (n:=64) (m:=79) (z:=6519) (w:=(-17805)) p27197x0_2 p27197x2_5
private theorem r27197 : Mixed 27197 27198 := rect_one (certify (K:=251) (blocks:=143) (s:=(-510)) (t:=(-11286)) (by decide +kernel) s27197x0_2 p27197x0_5 (by decide +kernel))
private theorem g27197 : Mixed 27198 27211 := from_sparse (skip_interval (n:=13) (w:=0x2038201202028101602019007602) (by decide +kernel))
private theorem s27211x0_1 : Sum (candidate 27211) 1 192 (-792) := checked (by decide +kernel)
private theorem s27211x1_2 : Sum (candidate 27211) 193 58 370 := checked (by decide +kernel)
private theorem s27211x0_2 : Sum (candidate 27211) 1 250 (-422) := join (a:=1) (n:=192) (m:=58) (z:=(-792)) (w:=370) s27211x0_1 s27211x1_2
private theorem p27211x0_1 : Sum (page 27211) 0 32 33821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27211x1_2 : Sum (page 27211) 32 32 (-27280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27211x0_2 : Sum (page 27211) 0 64 6541 := join (a:=0) (n:=32) (m:=32) (z:=33821) (w:=(-27280)) p27211x0_1 p27211x1_2
private theorem p27211x2_3 : Sum (page 27211) 64 32 (-34818) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27211x3_4 : Sum (page 27211) 96 32 24662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27211x4_5 : Sum (page 27211) 128 15 (-7712) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27211x3_5 : Sum (page 27211) 96 47 16950 := join (a:=96) (n:=32) (m:=15) (z:=24662) (w:=(-7712)) p27211x3_4 p27211x4_5
private theorem p27211x2_5 : Sum (page 27211) 64 79 (-17868) := join (a:=64) (n:=32) (m:=47) (z:=(-34818)) (w:=16950) p27211x2_3 p27211x3_5
private theorem p27211x0_5 : Sum (page 27211) 0 143 (-11327) := join (a:=0) (n:=64) (m:=79) (z:=6541) (w:=(-17868)) p27211x0_2 p27211x2_5
private theorem r27211 : Mixed 27211 27212 := rect_one (certify (K:=250) (blocks:=143) (s:=(-422)) (t:=(-11327)) (by decide +kernel) s27211x0_2 p27211x0_5 (by decide +kernel))
private theorem g27211 : Mixed 27212 27239 := from_sparse (skip_interval (n:=27) (w:=0x8060402808e220018089204098081208038094604018082210028080604) (by decide +kernel))
private theorem s27239x0_1 : Sum (candidate 27239) 1 192 (-924) := checked (by decide +kernel)
private theorem s27239x1_2 : Sum (candidate 27239) 193 58 419 := checked (by decide +kernel)
private theorem s27239x0_2 : Sum (candidate 27239) 1 250 (-505) := join (a:=1) (n:=192) (m:=58) (z:=(-924)) (w:=419) s27239x0_1 s27239x1_2
private theorem p27239x0_1 : Sum (page 27239) 0 32 33866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27239x1_2 : Sum (page 27239) 32 32 (-27310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27239x0_2 : Sum (page 27239) 0 64 6556 := join (a:=0) (n:=32) (m:=32) (z:=33866) (w:=(-27310)) p27239x0_1 p27239x1_2
private theorem p27239x2_3 : Sum (page 27239) 64 32 (-34816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27239x3_4 : Sum (page 27239) 96 32 24698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27239x4_5 : Sum (page 27239) 128 15 (-7682) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27239x3_5 : Sum (page 27239) 96 47 17016 := join (a:=96) (n:=32) (m:=15) (z:=24698) (w:=(-7682)) p27239x3_4 p27239x4_5
private theorem p27239x2_5 : Sum (page 27239) 64 79 (-17800) := join (a:=64) (n:=32) (m:=47) (z:=(-34816)) (w:=17016) p27239x2_3 p27239x3_5
private theorem p27239x0_5 : Sum (page 27239) 0 143 (-11244) := join (a:=0) (n:=64) (m:=79) (z:=6556) (w:=(-17800)) p27239x0_2 p27239x2_5
private theorem r27239 : Mixed 27239 27240 := rect_one (certify (K:=250) (blocks:=143) (s:=(-505)) (t:=(-11244)) (by decide +kernel) s27239x0_2 p27239x0_5 (by decide +kernel))
private theorem g27239 : Mixed 27240 27241 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s27241x0_1 : Sum (candidate 27241) 1 192 (-926) := checked (by decide +kernel)
private theorem s27241x1_2 : Sum (candidate 27241) 193 60 320 := checked (by decide +kernel)
private theorem s27241x0_2 : Sum (candidate 27241) 1 252 (-606) := join (a:=1) (n:=192) (m:=60) (z:=(-926)) (w:=320) s27241x0_1 s27241x1_2
private theorem p27241x0_1 : Sum (page 27241) 0 32 33821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27241x1_2 : Sum (page 27241) 32 32 (-27282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27241x0_2 : Sum (page 27241) 0 64 6539 := join (a:=0) (n:=32) (m:=32) (z:=33821) (w:=(-27282)) p27241x0_1 p27241x1_2
private theorem p27241x2_3 : Sum (page 27241) 64 32 (-34789) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27241x3_4 : Sum (page 27241) 96 32 24693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27241x4_5 : Sum (page 27241) 128 14 (-7932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27241x3_5 : Sum (page 27241) 96 46 16761 := join (a:=96) (n:=32) (m:=14) (z:=24693) (w:=(-7932)) p27241x3_4 p27241x4_5
private theorem p27241x2_5 : Sum (page 27241) 64 78 (-18028) := join (a:=64) (n:=32) (m:=46) (z:=(-34789)) (w:=16761) p27241x2_3 p27241x3_5
private theorem p27241x0_5 : Sum (page 27241) 0 142 (-11489) := join (a:=0) (n:=64) (m:=78) (z:=6539) (w:=(-18028)) p27241x0_2 p27241x2_5
private theorem r27241 : Mixed 27241 27242 := rect_one (certify (K:=252) (blocks:=142) (s:=(-606)) (t:=(-11489)) (by decide +kernel) s27241x0_2 p27241x0_5 (by decide +kernel))
private theorem g27241 : Mixed 27242 27253 := from_sparse (skip_interval (n:=11) (w:=0x100e02018401602028103602) (by decide +kernel))
private theorem s27253x0_1 : Sum (candidate 27253) 1 192 (-912) := checked (by decide +kernel)
private theorem s27253x1_2 : Sum (candidate 27253) 193 60 327 := checked (by decide +kernel)
private theorem s27253x0_2 : Sum (candidate 27253) 1 252 (-585) := join (a:=1) (n:=192) (m:=60) (z:=(-912)) (w:=327) s27253x0_1 s27253x1_2
private theorem p27253x0_1 : Sum (page 27253) 0 32 33806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27253x1_2 : Sum (page 27253) 32 32 (-27204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27253x0_2 : Sum (page 27253) 0 64 6602 := join (a:=0) (n:=32) (m:=32) (z:=33806) (w:=(-27204)) p27253x0_1 p27253x1_2
private theorem p27253x2_3 : Sum (page 27253) 64 32 (-34808) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27253x3_4 : Sum (page 27253) 96 32 24662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27253x4_5 : Sum (page 27253) 128 14 (-7966) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27253x3_5 : Sum (page 27253) 96 46 16696 := join (a:=96) (n:=32) (m:=14) (z:=24662) (w:=(-7966)) p27253x3_4 p27253x4_5
private theorem p27253x2_5 : Sum (page 27253) 64 78 (-18112) := join (a:=64) (n:=32) (m:=46) (z:=(-34808)) (w:=16696) p27253x2_3 p27253x3_5
private theorem p27253x0_5 : Sum (page 27253) 0 142 (-11510) := join (a:=0) (n:=64) (m:=78) (z:=6602) (w:=(-18112)) p27253x0_2 p27253x2_5
private theorem r27253 : Mixed 27253 27254 := rect_one (certify (K:=252) (blocks:=142) (s:=(-585)) (t:=(-11510)) (by decide +kernel) s27253x0_2 p27253x0_5 (by decide +kernel))
private theorem g27253 : Mixed 27254 27259 := from_sparse (skip_interval (n:=5) (w:=0x2308200602) (by decide +kernel))
private theorem s27259x0_1 : Sum (candidate 27259) 1 192 (-860) := checked (by decide +kernel)
private theorem s27259x1_2 : Sum (candidate 27259) 193 60 292 := checked (by decide +kernel)
private theorem s27259x0_2 : Sum (candidate 27259) 1 252 (-568) := join (a:=1) (n:=192) (m:=60) (z:=(-860)) (w:=292) s27259x0_1 s27259x1_2
private theorem p27259x0_1 : Sum (page 27259) 0 32 33782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27259x1_2 : Sum (page 27259) 32 32 (-27204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27259x0_2 : Sum (page 27259) 0 64 6578 := join (a:=0) (n:=32) (m:=32) (z:=33782) (w:=(-27204)) p27259x0_1 p27259x1_2
private theorem p27259x2_3 : Sum (page 27259) 64 32 (-34760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27259x3_4 : Sum (page 27259) 96 32 24646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27259x4_5 : Sum (page 27259) 128 14 (-7991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27259x3_5 : Sum (page 27259) 96 46 16655 := join (a:=96) (n:=32) (m:=14) (z:=24646) (w:=(-7991)) p27259x3_4 p27259x4_5
private theorem p27259x2_5 : Sum (page 27259) 64 78 (-18105) := join (a:=64) (n:=32) (m:=46) (z:=(-34760)) (w:=16655) p27259x2_3 p27259x3_5
private theorem p27259x0_5 : Sum (page 27259) 0 142 (-11527) := join (a:=0) (n:=64) (m:=78) (z:=6578) (w:=(-18105)) p27259x0_2 p27259x2_5
private theorem r27259 : Mixed 27259 27260 := rect_one (certify (K:=252) (blocks:=142) (s:=(-568)) (t:=(-11527)) (by decide +kernel) s27259x0_2 p27259x0_5 (by decide +kernel))
private theorem g27259 : Mixed 27260 27271 := from_sparse (skip_interval (n:=11) (w:=0x81604018080a80448081204) (by decide +kernel))
private theorem s27271x0_1 : Sum (candidate 27271) 1 192 (-1006) := checked (by decide +kernel)
private theorem s27271x1_2 : Sum (candidate 27271) 193 60 322 := checked (by decide +kernel)
private theorem s27271x0_2 : Sum (candidate 27271) 1 252 (-684) := join (a:=1) (n:=192) (m:=60) (z:=(-1006)) (w:=322) s27271x0_1 s27271x1_2
private theorem p27271x0_1 : Sum (page 27271) 0 32 33720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27271x1_2 : Sum (page 27271) 32 32 (-27210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27271x0_2 : Sum (page 27271) 0 64 6510 := join (a:=0) (n:=32) (m:=32) (z:=33720) (w:=(-27210)) p27271x0_1 p27271x1_2
private theorem p27271x2_3 : Sum (page 27271) 64 32 (-34689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27271x3_4 : Sum (page 27271) 96 32 24697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27271x4_5 : Sum (page 27271) 128 14 (-7929) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27271x3_5 : Sum (page 27271) 96 46 16768 := join (a:=96) (n:=32) (m:=14) (z:=24697) (w:=(-7929)) p27271x3_4 p27271x4_5
private theorem p27271x2_5 : Sum (page 27271) 64 78 (-17921) := join (a:=64) (n:=32) (m:=46) (z:=(-34689)) (w:=16768) p27271x2_3 p27271x3_5
private theorem p27271x0_5 : Sum (page 27271) 0 142 (-11411) := join (a:=0) (n:=64) (m:=78) (z:=6510) (w:=(-17921)) p27271x0_2 p27271x2_5
private theorem r27271 : Mixed 27271 27272 := rect_one (certify (K:=252) (blocks:=142) (s:=(-684)) (t:=(-11411)) (by decide +kernel) s27271x0_2 p27271x0_5 (by decide +kernel))
private theorem g27271 : Mixed 27272 27277 := from_sparse (skip_interval (n:=5) (w:=0x40c8080608) (by decide +kernel))
private theorem s27277x0_1 : Sum (candidate 27277) 1 192 (-1002) := checked (by decide +kernel)
private theorem s27277x1_2 : Sum (candidate 27277) 193 60 351 := checked (by decide +kernel)
private theorem s27277x0_2 : Sum (candidate 27277) 1 252 (-651) := join (a:=1) (n:=192) (m:=60) (z:=(-1002)) (w:=351) s27277x0_1 s27277x1_2
private theorem p27277x0_1 : Sum (page 27277) 0 32 33777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27277x1_2 : Sum (page 27277) 32 32 (-27197) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27277x0_2 : Sum (page 27277) 0 64 6580 := join (a:=0) (n:=32) (m:=32) (z:=33777) (w:=(-27197)) p27277x0_1 p27277x1_2
private theorem p27277x2_3 : Sum (page 27277) 64 32 (-34742) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27277x3_4 : Sum (page 27277) 96 32 24677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27277x4_5 : Sum (page 27277) 128 14 (-7959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27277x3_5 : Sum (page 27277) 96 46 16718 := join (a:=96) (n:=32) (m:=14) (z:=24677) (w:=(-7959)) p27277x3_4 p27277x4_5
private theorem p27277x2_5 : Sum (page 27277) 64 78 (-18024) := join (a:=64) (n:=32) (m:=46) (z:=(-34742)) (w:=16718) p27277x2_3 p27277x3_5
private theorem p27277x0_5 : Sum (page 27277) 0 142 (-11444) := join (a:=0) (n:=64) (m:=78) (z:=6580) (w:=(-18024)) p27277x0_2 p27277x2_5
private theorem r27277 : Mixed 27277 27278 := rect_one (certify (K:=252) (blocks:=142) (s:=(-651)) (t:=(-11444)) (by decide +kernel) s27277x0_2 p27277x0_5 (by decide +kernel))
private theorem g27277 : Mixed 27278 27281 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s27281x0_1 : Sum (candidate 27281) 1 192 (-969) := checked (by decide +kernel)
private theorem s27281x1_2 : Sum (candidate 27281) 193 60 350 := checked (by decide +kernel)
private theorem s27281x0_2 : Sum (candidate 27281) 1 252 (-619) := join (a:=1) (n:=192) (m:=60) (z:=(-969)) (w:=350) s27281x0_1 s27281x1_2
private theorem p27281x0_1 : Sum (page 27281) 0 32 33744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27281x1_2 : Sum (page 27281) 32 32 (-27149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27281x0_2 : Sum (page 27281) 0 64 6595 := join (a:=0) (n:=32) (m:=32) (z:=33744) (w:=(-27149)) p27281x0_1 p27281x1_2
private theorem p27281x2_3 : Sum (page 27281) 64 32 (-34737) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27281x3_4 : Sum (page 27281) 96 32 24631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27281x4_5 : Sum (page 27281) 128 14 (-7965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27281x3_5 : Sum (page 27281) 96 46 16666 := join (a:=96) (n:=32) (m:=14) (z:=24631) (w:=(-7965)) p27281x3_4 p27281x4_5
private theorem p27281x2_5 : Sum (page 27281) 64 78 (-18071) := join (a:=64) (n:=32) (m:=46) (z:=(-34737)) (w:=16666) p27281x2_3 p27281x3_5
private theorem p27281x0_5 : Sum (page 27281) 0 142 (-11476) := join (a:=0) (n:=64) (m:=78) (z:=6595) (w:=(-18071)) p27281x0_2 p27281x2_5
private theorem r27281 : Mixed 27281 27282 := rect_one (certify (K:=252) (blocks:=142) (s:=(-619)) (t:=(-11476)) (by decide +kernel) s27281x0_2 p27281x0_5 (by decide +kernel))
private theorem g27281 : Mixed 27282 27283 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s27283x0_1 : Sum (candidate 27283) 1 192 (-926) := checked (by decide +kernel)
private theorem s27283x1_2 : Sum (candidate 27283) 193 60 358 := checked (by decide +kernel)
private theorem s27283x0_2 : Sum (candidate 27283) 1 252 (-568) := join (a:=1) (n:=192) (m:=60) (z:=(-926)) (w:=358) s27283x0_1 s27283x1_2
private theorem p27283x0_1 : Sum (page 27283) 0 32 33770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27283x1_2 : Sum (page 27283) 32 32 (-27216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27283x0_2 : Sum (page 27283) 0 64 6554 := join (a:=0) (n:=32) (m:=32) (z:=33770) (w:=(-27216)) p27283x0_1 p27283x1_2
private theorem p27283x2_3 : Sum (page 27283) 64 32 (-34736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27283x3_4 : Sum (page 27283) 96 32 24621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27283x4_5 : Sum (page 27283) 128 14 (-7966) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27283x3_5 : Sum (page 27283) 96 46 16655 := join (a:=96) (n:=32) (m:=14) (z:=24621) (w:=(-7966)) p27283x3_4 p27283x4_5
private theorem p27283x2_5 : Sum (page 27283) 64 78 (-18081) := join (a:=64) (n:=32) (m:=46) (z:=(-34736)) (w:=16655) p27283x2_3 p27283x3_5
private theorem p27283x0_5 : Sum (page 27283) 0 142 (-11527) := join (a:=0) (n:=64) (m:=78) (z:=6554) (w:=(-18081)) p27283x0_2 p27283x2_5
private theorem r27283 : Mixed 27283 27284 := rect_one (certify (K:=252) (blocks:=142) (s:=(-568)) (t:=(-11527)) (by decide +kernel) s27283x0_2 p27283x0_5 (by decide +kernel))
private theorem g27283 : Mixed 27284 27299 := from_sparse (skip_interval (n:=15) (w:=0x8a220028086204018083a08068080604) (by decide +kernel))
private theorem s27299x0_1 : Sum (candidate 27299) 1 192 (-967) := checked (by decide +kernel)
private theorem s27299x1_2 : Sum (candidate 27299) 193 59 387 := checked (by decide +kernel)
private theorem s27299x0_2 : Sum (candidate 27299) 1 251 (-580) := join (a:=1) (n:=192) (m:=59) (z:=(-967)) (w:=387) s27299x0_1 s27299x1_2
private theorem p27299x0_1 : Sum (page 27299) 0 32 33709 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27299x1_2 : Sum (page 27299) 32 32 (-27107) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27299x0_2 : Sum (page 27299) 0 64 6602 := join (a:=0) (n:=32) (m:=32) (z:=33709) (w:=(-27107)) p27299x0_1 p27299x1_2
private theorem p27299x2_3 : Sum (page 27299) 64 32 (-34739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27299x3_4 : Sum (page 27299) 96 32 24582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27299x4_5 : Sum (page 27299) 128 14 (-7912) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27299x3_5 : Sum (page 27299) 96 46 16670 := join (a:=96) (n:=32) (m:=14) (z:=24582) (w:=(-7912)) p27299x3_4 p27299x4_5
private theorem p27299x2_5 : Sum (page 27299) 64 78 (-18069) := join (a:=64) (n:=32) (m:=46) (z:=(-34739)) (w:=16670) p27299x2_3 p27299x3_5
private theorem p27299x0_5 : Sum (page 27299) 0 142 (-11467) := join (a:=0) (n:=64) (m:=78) (z:=6602) (w:=(-18069)) p27299x0_2 p27299x2_5
private theorem r27299 : Mixed 27299 27300 := rect_one (certify (K:=251) (blocks:=142) (s:=(-580)) (t:=(-11467)) (by decide +kernel) s27299x0_2 p27299x0_5 (by decide +kernel))
private theorem g27299 : Mixed 27300 27329 := from_sparse (skip_interval (n:=29) (w:=0x400180832042c80806080880876040480816100f8080604038080a08018082e04) (by decide +kernel))
private theorem s27329x0_1 : Sum (candidate 27329) 1 192 (-936) := checked (by decide +kernel)
private theorem s27329x1_2 : Sum (candidate 27329) 193 59 320 := checked (by decide +kernel)
private theorem s27329x0_2 : Sum (candidate 27329) 1 251 (-616) := join (a:=1) (n:=192) (m:=59) (z:=(-936)) (w:=320) s27329x0_1 s27329x1_2
private theorem p27329x0_1 : Sum (page 27329) 0 32 33650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27329x1_2 : Sum (page 27329) 32 32 (-27112) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27329x0_2 : Sum (page 27329) 0 64 6538 := join (a:=0) (n:=32) (m:=32) (z:=33650) (w:=(-27112)) p27329x0_1 p27329x1_2
private theorem p27329x2_3 : Sum (page 27329) 64 32 (-34651) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27329x3_4 : Sum (page 27329) 96 32 24608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27329x4_5 : Sum (page 27329) 128 14 (-7926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27329x3_5 : Sum (page 27329) 96 46 16682 := join (a:=96) (n:=32) (m:=14) (z:=24608) (w:=(-7926)) p27329x3_4 p27329x4_5
private theorem p27329x2_5 : Sum (page 27329) 64 78 (-17969) := join (a:=64) (n:=32) (m:=46) (z:=(-34651)) (w:=16682) p27329x2_3 p27329x3_5
private theorem p27329x0_5 : Sum (page 27329) 0 142 (-11431) := join (a:=0) (n:=64) (m:=78) (z:=6538) (w:=(-17969)) p27329x0_2 p27329x2_5
private theorem r27329 : Mixed 27329 27330 := rect_one (certify (K:=251) (blocks:=142) (s:=(-616)) (t:=(-11431)) (by decide +kernel) s27329x0_2 p27329x0_5 (by decide +kernel))
private theorem g27329 : Mixed 27330 27337 := from_sparse (skip_interval (n:=7) (w:=0x200a02048112e02) (by decide +kernel))
private theorem s27337x0_1 : Sum (candidate 27337) 1 192 (-861) := checked (by decide +kernel)
private theorem s27337x1_2 : Sum (candidate 27337) 193 59 220 := checked (by decide +kernel)
private theorem s27337x0_2 : Sum (candidate 27337) 1 251 (-641) := join (a:=1) (n:=192) (m:=59) (z:=(-861)) (w:=220) s27337x0_1 s27337x1_2
private theorem p27337x0_1 : Sum (page 27337) 0 32 33725 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27337x1_2 : Sum (page 27337) 32 32 (-27125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27337x0_2 : Sum (page 27337) 0 64 6600 := join (a:=0) (n:=32) (m:=32) (z:=33725) (w:=(-27125)) p27337x0_1 p27337x1_2
private theorem p27337x2_3 : Sum (page 27337) 64 32 (-34683) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27337x3_4 : Sum (page 27337) 96 32 24574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27337x4_5 : Sum (page 27337) 128 14 (-7897) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27337x3_5 : Sum (page 27337) 96 46 16677 := join (a:=96) (n:=32) (m:=14) (z:=24574) (w:=(-7897)) p27337x3_4 p27337x4_5
private theorem p27337x2_5 : Sum (page 27337) 64 78 (-18006) := join (a:=64) (n:=32) (m:=46) (z:=(-34683)) (w:=16677) p27337x2_3 p27337x3_5
private theorem p27337x0_5 : Sum (page 27337) 0 142 (-11406) := join (a:=0) (n:=64) (m:=78) (z:=6600) (w:=(-18006)) p27337x0_2 p27337x2_5
private theorem r27337 : Mixed 27337 27338 := rect_one (certify (K:=251) (blocks:=142) (s:=(-641)) (t:=(-11406)) (by decide +kernel) s27337x0_2 p27337x0_5 (by decide +kernel))
private theorem g27337 : Mixed 27338 27361 := from_sparse (skip_interval (n:=23) (w:=0x80da02018100a02088203602038102e02018404a02098100602) (by decide +kernel))
private theorem s27361x0_1 : Sum (candidate 27361) 1 192 (-786) := checked (by decide +kernel)
private theorem s27361x1_2 : Sum (candidate 27361) 193 59 272 := checked (by decide +kernel)
private theorem s27361x0_2 : Sum (candidate 27361) 1 251 (-514) := join (a:=1) (n:=192) (m:=59) (z:=(-786)) (w:=272) s27361x0_1 s27361x1_2
private theorem p27361x0_1 : Sum (page 27361) 0 32 33600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27361x1_2 : Sum (page 27361) 32 32 (-27032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27361x0_2 : Sum (page 27361) 0 64 6568 := join (a:=0) (n:=32) (m:=32) (z:=33600) (w:=(-27032)) p27361x0_1 p27361x1_2
private theorem p27361x2_3 : Sum (page 27361) 64 32 (-34654) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27361x3_4 : Sum (page 27361) 96 32 24522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27361x4_5 : Sum (page 27361) 128 14 (-7969) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27361x3_5 : Sum (page 27361) 96 46 16553 := join (a:=96) (n:=32) (m:=14) (z:=24522) (w:=(-7969)) p27361x3_4 p27361x4_5
private theorem p27361x2_5 : Sum (page 27361) 64 78 (-18101) := join (a:=64) (n:=32) (m:=46) (z:=(-34654)) (w:=16553) p27361x2_3 p27361x3_5
private theorem p27361x0_5 : Sum (page 27361) 0 142 (-11533) := join (a:=0) (n:=64) (m:=78) (z:=6568) (w:=(-18101)) p27361x0_2 p27361x2_5
private theorem r27361 : Mixed 27361 27362 := rect_one (certify (K:=251) (blocks:=142) (s:=(-514)) (t:=(-11533)) (by decide +kernel) s27361x0_2 p27361x0_5 (by decide +kernel))
private theorem g27361 : Mixed 27362 27367 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s27367x0_1 : Sum (candidate 27367) 1 192 (-821) := checked (by decide +kernel)
private theorem s27367x1_2 : Sum (candidate 27367) 193 59 256 := checked (by decide +kernel)
private theorem s27367x0_2 : Sum (candidate 27367) 1 251 (-565) := join (a:=1) (n:=192) (m:=59) (z:=(-821)) (w:=256) s27367x0_1 s27367x1_2
private theorem p27367x0_1 : Sum (page 27367) 0 32 33656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27367x1_2 : Sum (page 27367) 32 32 (-27091) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27367x0_2 : Sum (page 27367) 0 64 6565 := join (a:=0) (n:=32) (m:=32) (z:=33656) (w:=(-27091)) p27367x0_1 p27367x1_2
private theorem p27367x2_3 : Sum (page 27367) 64 32 (-34626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27367x3_4 : Sum (page 27367) 96 32 24521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27367x4_5 : Sum (page 27367) 128 14 (-7942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27367x3_5 : Sum (page 27367) 96 46 16579 := join (a:=96) (n:=32) (m:=14) (z:=24521) (w:=(-7942)) p27367x3_4 p27367x4_5
private theorem p27367x2_5 : Sum (page 27367) 64 78 (-18047) := join (a:=64) (n:=32) (m:=46) (z:=(-34626)) (w:=16579) p27367x2_3 p27367x3_5
private theorem p27367x0_5 : Sum (page 27367) 0 142 (-11482) := join (a:=0) (n:=64) (m:=78) (z:=6565) (w:=(-18047)) p27367x0_2 p27367x2_5
private theorem r27367 : Mixed 27367 27368 := rect_one (certify (K:=251) (blocks:=142) (s:=(-565)) (t:=(-11482)) (by decide +kernel) s27367x0_2 p27367x0_5 (by decide +kernel))
private theorem g27367 : Mixed 27368 27397 := from_sparse (skip_interval (n:=29) (w:=0x402808066b188087a04048080a08458080604058080e10018083e04328081208) (by decide +kernel))
private theorem s27397x0_1 : Sum (candidate 27397) 1 192 (-963) := checked (by decide +kernel)
private theorem s27397x1_2 : Sum (candidate 27397) 193 59 299 := checked (by decide +kernel)
private theorem s27397x0_2 : Sum (candidate 27397) 1 251 (-664) := join (a:=1) (n:=192) (m:=59) (z:=(-963)) (w:=299) s27397x0_1 s27397x1_2
private theorem p27397x0_1 : Sum (page 27397) 0 32 33587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27397x1_2 : Sum (page 27397) 32 32 (-27042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27397x0_2 : Sum (page 27397) 0 64 6545 := join (a:=0) (n:=32) (m:=32) (z:=33587) (w:=(-27042)) p27397x0_1 p27397x1_2
private theorem p27397x2_3 : Sum (page 27397) 64 32 (-34586) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27397x3_4 : Sum (page 27397) 96 32 24575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27397x4_5 : Sum (page 27397) 128 14 (-7917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27397x3_5 : Sum (page 27397) 96 46 16658 := join (a:=96) (n:=32) (m:=14) (z:=24575) (w:=(-7917)) p27397x3_4 p27397x4_5
private theorem p27397x2_5 : Sum (page 27397) 64 78 (-17928) := join (a:=64) (n:=32) (m:=46) (z:=(-34586)) (w:=16658) p27397x2_3 p27397x3_5
private theorem p27397x0_5 : Sum (page 27397) 0 142 (-11383) := join (a:=0) (n:=64) (m:=78) (z:=6545) (w:=(-17928)) p27397x0_2 p27397x2_5
private theorem r27397 : Mixed 27397 27398 := rect_one (certify (K:=251) (blocks:=142) (s:=(-664)) (t:=(-11383)) (by decide +kernel) s27397x0_2 p27397x0_5 (by decide +kernel))
private theorem g27397 : Mixed 27398 27407 := from_sparse (skip_interval (n:=9) (w:=0x20d8108602058200602) (by decide +kernel))
private theorem s27407x0_1 : Sum (candidate 27407) 1 192 (-1058) := checked (by decide +kernel)
private theorem s27407x1_2 : Sum (candidate 27407) 193 58 350 := checked (by decide +kernel)
private theorem s27407x0_2 : Sum (candidate 27407) 1 250 (-708) := join (a:=1) (n:=192) (m:=58) (z:=(-1058)) (w:=350) s27407x0_1 s27407x1_2
private theorem p27407x0_1 : Sum (page 27407) 0 32 33567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27407x1_2 : Sum (page 27407) 32 32 (-27066) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27407x0_2 : Sum (page 27407) 0 64 6501 := join (a:=0) (n:=32) (m:=32) (z:=33567) (w:=(-27066)) p27407x0_1 p27407x1_2
private theorem p27407x2_3 : Sum (page 27407) 64 32 (-34497) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27407x3_4 : Sum (page 27407) 96 32 24587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27407x4_5 : Sum (page 27407) 128 14 (-7882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27407x3_5 : Sum (page 27407) 96 46 16705 := join (a:=96) (n:=32) (m:=14) (z:=24587) (w:=(-7882)) p27407x3_4 p27407x4_5
private theorem p27407x2_5 : Sum (page 27407) 64 78 (-17792) := join (a:=64) (n:=32) (m:=46) (z:=(-34497)) (w:=16705) p27407x2_3 p27407x3_5
private theorem p27407x0_5 : Sum (page 27407) 0 142 (-11291) := join (a:=0) (n:=64) (m:=78) (z:=6501) (w:=(-17792)) p27407x0_2 p27407x2_5
private theorem r27407 : Mixed 27407 27408 := rect_one (certify (K:=250) (blocks:=142) (s:=(-708)) (t:=(-11291)) (by decide +kernel) s27407x0_2 p27407x0_5 (by decide +kernel))
private theorem g27407 : Mixed 27408 27409 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s27409x0_1 : Sum (candidate 27409) 1 192 (-1018) := checked (by decide +kernel)
private theorem s27409x1_2 : Sum (candidate 27409) 193 58 351 := checked (by decide +kernel)
private theorem s27409x0_2 : Sum (candidate 27409) 1 250 (-667) := join (a:=1) (n:=192) (m:=58) (z:=(-1018)) (w:=351) s27409x0_1 s27409x1_2
private theorem p27409x0_1 : Sum (page 27409) 0 32 33553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27409x1_2 : Sum (page 27409) 32 32 (-27058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27409x0_2 : Sum (page 27409) 0 64 6495 := join (a:=0) (n:=32) (m:=32) (z:=33553) (w:=(-27058)) p27409x0_1 p27409x1_2
private theorem p27409x2_3 : Sum (page 27409) 64 32 (-34524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27409x3_4 : Sum (page 27409) 96 32 24588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27409x4_5 : Sum (page 27409) 128 14 (-7891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27409x3_5 : Sum (page 27409) 96 46 16697 := join (a:=96) (n:=32) (m:=14) (z:=24588) (w:=(-7891)) p27409x3_4 p27409x4_5
private theorem p27409x2_5 : Sum (page 27409) 64 78 (-17827) := join (a:=64) (n:=32) (m:=46) (z:=(-34524)) (w:=16697) p27409x2_3 p27409x3_5
private theorem p27409x0_5 : Sum (page 27409) 0 142 (-11332) := join (a:=0) (n:=64) (m:=78) (z:=6495) (w:=(-17827)) p27409x0_2 p27409x2_5
private theorem r27409 : Mixed 27409 27410 := rect_one (certify (K:=250) (blocks:=142) (s:=(-667)) (t:=(-11332)) (by decide +kernel) s27409x0_2 p27409x0_5 (by decide +kernel))
private theorem g27409 : Mixed 27410 27427 := from_sparse (skip_interval (n:=17) (w:=0x20c8801202088100e02018200a02278100602) (by decide +kernel))
private theorem s27427x0_1 : Sum (candidate 27427) 1 192 (-922) := checked (by decide +kernel)
private theorem s27427x1_2 : Sum (candidate 27427) 193 58 332 := checked (by decide +kernel)
private theorem s27427x0_2 : Sum (candidate 27427) 1 250 (-590) := join (a:=1) (n:=192) (m:=58) (z:=(-922)) (w:=332) s27427x0_1 s27427x1_2
private theorem p27427x0_1 : Sum (page 27427) 0 32 33603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27427x1_2 : Sum (page 27427) 32 32 (-27105) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27427x0_2 : Sum (page 27427) 0 64 6498 := join (a:=0) (n:=32) (m:=32) (z:=33603) (w:=(-27105)) p27427x0_1 p27427x1_2
private theorem p27427x2_3 : Sum (page 27427) 64 32 (-34548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27427x3_4 : Sum (page 27427) 96 32 24530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27427x4_5 : Sum (page 27427) 128 14 (-7889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27427x3_5 : Sum (page 27427) 96 46 16641 := join (a:=96) (n:=32) (m:=14) (z:=24530) (w:=(-7889)) p27427x3_4 p27427x4_5
private theorem p27427x2_5 : Sum (page 27427) 64 78 (-17907) := join (a:=64) (n:=32) (m:=46) (z:=(-34548)) (w:=16641) p27427x2_3 p27427x3_5
private theorem p27427x0_5 : Sum (page 27427) 0 142 (-11409) := join (a:=0) (n:=64) (m:=78) (z:=6498) (w:=(-17907)) p27427x0_2 p27427x2_5
private theorem r27427 : Mixed 27427 27428 := rect_one (certify (K:=250) (blocks:=142) (s:=(-590)) (t:=(-11409)) (by decide +kernel) s27427x0_2 p27427x0_5 (by decide +kernel))
private theorem g27427 : Mixed 27428 27431 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s27431x0_1 : Sum (candidate 27431) 1 192 (-941) := checked (by decide +kernel)
private theorem s27431x1_2 : Sum (candidate 27431) 193 58 316 := checked (by decide +kernel)
private theorem s27431x0_2 : Sum (candidate 27431) 1 250 (-625) := join (a:=1) (n:=192) (m:=58) (z:=(-941)) (w:=316) s27431x0_1 s27431x1_2
private theorem p27431x0_1 : Sum (page 27431) 0 32 33590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27431x1_2 : Sum (page 27431) 32 32 (-27085) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27431x0_2 : Sum (page 27431) 0 64 6505 := join (a:=0) (n:=32) (m:=32) (z:=33590) (w:=(-27085)) p27431x0_1 p27431x1_2
private theorem p27431x2_3 : Sum (page 27431) 64 32 (-34505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27431x3_4 : Sum (page 27431) 96 32 24517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27431x4_5 : Sum (page 27431) 128 14 (-7891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27431x3_5 : Sum (page 27431) 96 46 16626 := join (a:=96) (n:=32) (m:=14) (z:=24517) (w:=(-7891)) p27431x3_4 p27431x4_5
private theorem p27431x2_5 : Sum (page 27431) 64 78 (-17879) := join (a:=64) (n:=32) (m:=46) (z:=(-34505)) (w:=16626) p27431x2_3 p27431x3_5
private theorem p27431x0_5 : Sum (page 27431) 0 142 (-11374) := join (a:=0) (n:=64) (m:=78) (z:=6505) (w:=(-17879)) p27431x0_2 p27431x2_5
private theorem r27431 : Mixed 27431 27432 := rect_one (certify (K:=250) (blocks:=142) (s:=(-625)) (t:=(-11374)) (by decide +kernel) s27431x0_2 p27431x0_5 (by decide +kernel))
private theorem g27431 : Mixed 27432 27437 := from_sparse (skip_interval (n:=5) (w:=0x4018080e08) (by decide +kernel))
private theorem s27437x0_1 : Sum (candidate 27437) 1 192 (-795) := checked (by decide +kernel)
private theorem s27437x1_2 : Sum (candidate 27437) 193 58 269 := checked (by decide +kernel)
private theorem s27437x0_2 : Sum (candidate 27437) 1 250 (-526) := join (a:=1) (n:=192) (m:=58) (z:=(-795)) (w:=269) s27437x0_1 s27437x1_2
private theorem p27437x0_1 : Sum (page 27437) 0 32 33561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27437x1_2 : Sum (page 27437) 32 32 (-27008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27437x0_2 : Sum (page 27437) 0 64 6553 := join (a:=0) (n:=32) (m:=32) (z:=33561) (w:=(-27008)) p27437x0_1 p27437x1_2
private theorem p27437x2_3 : Sum (page 27437) 64 32 (-34556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27437x3_4 : Sum (page 27437) 96 32 24423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27437x4_5 : Sum (page 27437) 128 14 (-7893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27437x3_5 : Sum (page 27437) 96 46 16530 := join (a:=96) (n:=32) (m:=14) (z:=24423) (w:=(-7893)) p27437x3_4 p27437x4_5
private theorem p27437x2_5 : Sum (page 27437) 64 78 (-18026) := join (a:=64) (n:=32) (m:=46) (z:=(-34556)) (w:=16530) p27437x2_3 p27437x3_5
private theorem p27437x0_5 : Sum (page 27437) 0 142 (-11473) := join (a:=0) (n:=64) (m:=78) (z:=6553) (w:=(-18026)) p27437x0_2 p27437x2_5
private theorem r27437 : Mixed 27437 27438 := rect_one (certify (K:=250) (blocks:=142) (s:=(-526)) (t:=(-11473)) (by decide +kernel) s27437x0_2 p27437x0_5 (by decide +kernel))
private theorem g27437 : Mixed 27438 27449 := from_sparse (skip_interval (n:=11) (w:=0x200602028101a02048402e02) (by decide +kernel))
private theorem s27449x0_1 : Sum (candidate 27449) 1 192 (-796) := checked (by decide +kernel)
private theorem s27449x1_2 : Sum (candidate 27449) 193 58 204 := checked (by decide +kernel)
private theorem s27449x0_2 : Sum (candidate 27449) 1 250 (-592) := join (a:=1) (n:=192) (m:=58) (z:=(-796)) (w:=204) s27449x0_1 s27449x1_2
private theorem p27449x0_1 : Sum (page 27449) 0 32 33591 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27449x1_2 : Sum (page 27449) 32 32 (-26990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27449x0_2 : Sum (page 27449) 0 64 6601 := join (a:=0) (n:=32) (m:=32) (z:=33591) (w:=(-26990)) p27449x0_1 p27449x1_2
private theorem p27449x2_3 : Sum (page 27449) 64 32 (-34545) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27449x3_4 : Sum (page 27449) 96 32 24393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27449x4_5 : Sum (page 27449) 128 14 (-7856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27449x3_5 : Sum (page 27449) 96 46 16537 := join (a:=96) (n:=32) (m:=14) (z:=24393) (w:=(-7856)) p27449x3_4 p27449x4_5
private theorem p27449x2_5 : Sum (page 27449) 64 78 (-18008) := join (a:=64) (n:=32) (m:=46) (z:=(-34545)) (w:=16537) p27449x2_3 p27449x3_5
private theorem p27449x0_5 : Sum (page 27449) 0 142 (-11407) := join (a:=0) (n:=64) (m:=78) (z:=6601) (w:=(-18008)) p27449x0_2 p27449x2_5
private theorem r27449 : Mixed 27449 27450 := rect_one (certify (K:=250) (blocks:=142) (s:=(-592)) (t:=(-11407)) (by decide +kernel) s27449x0_2 p27449x0_5 (by decide +kernel))
private theorem g27449 : Mixed 27450 27457 := from_sparse (skip_interval (n:=7) (w:=0x1000a0201810c202) (by decide +kernel))
private theorem s27457x0_1 : Sum (candidate 27457) 1 192 (-752) := checked (by decide +kernel)
private theorem s27457x1_2 : Sum (candidate 27457) 193 58 216 := checked (by decide +kernel)
private theorem s27457x0_2 : Sum (candidate 27457) 1 250 (-536) := join (a:=1) (n:=192) (m:=58) (z:=(-752)) (w:=216) s27457x0_1 s27457x1_2
private theorem p27457x0_1 : Sum (page 27457) 0 32 33483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27457x1_2 : Sum (page 27457) 32 32 (-27037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27457x0_2 : Sum (page 27457) 0 64 6446 := join (a:=0) (n:=32) (m:=32) (z:=33483) (w:=(-27037)) p27457x0_1 p27457x1_2
private theorem p27457x2_3 : Sum (page 27457) 64 32 (-34466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27457x3_4 : Sum (page 27457) 96 32 24460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27457x4_5 : Sum (page 27457) 128 14 (-7903) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27457x3_5 : Sum (page 27457) 96 46 16557 := join (a:=96) (n:=32) (m:=14) (z:=24460) (w:=(-7903)) p27457x3_4 p27457x4_5
private theorem p27457x2_5 : Sum (page 27457) 64 78 (-17909) := join (a:=64) (n:=32) (m:=46) (z:=(-34466)) (w:=16557) p27457x2_3 p27457x3_5
private theorem p27457x0_5 : Sum (page 27457) 0 142 (-11463) := join (a:=0) (n:=64) (m:=78) (z:=6446) (w:=(-17909)) p27457x0_2 p27457x2_5
private theorem r27457 : Mixed 27457 27458 := rect_one (certify (K:=250) (blocks:=142) (s:=(-536)) (t:=(-11463)) (by decide +kernel) s27457x0_2 p27457x0_5 (by decide +kernel))
private theorem g27457 : Mixed 27458 27479 := from_sparse (skip_interval (n:=21) (w:=0x204810320229840060206810f202018203a0203810e202) (by decide +kernel))
private theorem h0_1 : Mixed 26927 26928 := r26927
private theorem h1_2 : Mixed 26928 26947 := g26927
private theorem h2_3 : Mixed 26947 26948 := r26947
private theorem h1_3 : Mixed 26928 26948 := mixed_join (b:=26947) h1_2 h2_3
private theorem h0_3 : Mixed 26927 26948 := mixed_join (b:=26928) h0_1 h1_3
private theorem h3_4 : Mixed 26948 26951 := g26947
private theorem h4_5 : Mixed 26951 26952 := r26951
private theorem h5_6 : Mixed 26952 26953 := g26951
private theorem h4_6 : Mixed 26951 26953 := mixed_join (b:=26952) h4_5 h5_6
private theorem h3_6 : Mixed 26948 26953 := mixed_join (b:=26951) h3_4 h4_6
private theorem h0_6 : Mixed 26927 26953 := mixed_join (b:=26948) h0_3 h3_6
private theorem h6_7 : Mixed 26953 26954 := r26953
private theorem h7_8 : Mixed 26954 26959 := g26953
private theorem h8_9 : Mixed 26959 26960 := r26959
private theorem h7_9 : Mixed 26954 26960 := mixed_join (b:=26959) h7_8 h8_9
private theorem h6_9 : Mixed 26953 26960 := mixed_join (b:=26954) h6_7 h7_9
private theorem h9_10 : Mixed 26960 26981 := g26959
private theorem h10_11 : Mixed 26981 26982 := r26981
private theorem h11_12 : Mixed 26982 26987 := g26981
private theorem h10_12 : Mixed 26981 26987 := mixed_join (b:=26982) h10_11 h11_12
private theorem h9_12 : Mixed 26960 26987 := mixed_join (b:=26981) h9_10 h10_12
private theorem h6_12 : Mixed 26953 26987 := mixed_join (b:=26960) h6_9 h9_12
private theorem h0_12 : Mixed 26927 26987 := mixed_join (b:=26953) h0_6 h6_12
private theorem h12_13 : Mixed 26987 26988 := r26987
private theorem h13_14 : Mixed 26988 26993 := g26987
private theorem h14_15 : Mixed 26993 26994 := r26993
private theorem h13_15 : Mixed 26988 26994 := mixed_join (b:=26993) h13_14 h14_15
private theorem h12_15 : Mixed 26987 26994 := mixed_join (b:=26988) h12_13 h13_15
private theorem h15_16 : Mixed 26994 27011 := g26993
private theorem h16_17 : Mixed 27011 27012 := r27011
private theorem h17_18 : Mixed 27012 27017 := g27011
private theorem h16_18 : Mixed 27011 27017 := mixed_join (b:=27012) h16_17 h17_18
private theorem h15_18 : Mixed 26994 27017 := mixed_join (b:=27011) h15_16 h16_18
private theorem h12_18 : Mixed 26987 27017 := mixed_join (b:=26994) h12_15 h15_18
private theorem h18_19 : Mixed 27017 27018 := r27017
private theorem h19_20 : Mixed 27018 27031 := g27017
private theorem h20_21 : Mixed 27031 27032 := r27031
private theorem h19_21 : Mixed 27018 27032 := mixed_join (b:=27031) h19_20 h20_21
private theorem h18_21 : Mixed 27017 27032 := mixed_join (b:=27018) h18_19 h19_21
private theorem h21_22 : Mixed 27032 27043 := g27031
private theorem h22_23 : Mixed 27043 27044 := r27043
private theorem h23_24 : Mixed 27044 27059 := g27043
private theorem h22_24 : Mixed 27043 27059 := mixed_join (b:=27044) h22_23 h23_24
private theorem h21_24 : Mixed 27032 27059 := mixed_join (b:=27043) h21_22 h22_24
private theorem h18_24 : Mixed 27017 27059 := mixed_join (b:=27032) h18_21 h21_24
private theorem h12_24 : Mixed 26987 27059 := mixed_join (b:=27017) h12_18 h18_24
private theorem h0_24 : Mixed 26927 27059 := mixed_join (b:=26987) h0_12 h12_24
private theorem h24_25 : Mixed 27059 27060 := r27059
private theorem h25_26 : Mixed 27060 27061 := g27059
private theorem h26_27 : Mixed 27061 27062 := r27061
private theorem h25_27 : Mixed 27060 27062 := mixed_join (b:=27061) h25_26 h26_27
private theorem h24_27 : Mixed 27059 27062 := mixed_join (b:=27060) h24_25 h25_27
private theorem h27_28 : Mixed 27062 27067 := g27061
private theorem h28_29 : Mixed 27067 27068 := r27067
private theorem h29_30 : Mixed 27068 27073 := g27067
private theorem h28_30 : Mixed 27067 27073 := mixed_join (b:=27068) h28_29 h29_30
private theorem h27_30 : Mixed 27062 27073 := mixed_join (b:=27067) h27_28 h28_30
private theorem h24_30 : Mixed 27059 27073 := mixed_join (b:=27062) h24_27 h27_30
private theorem h30_31 : Mixed 27073 27074 := r27073
private theorem h31_32 : Mixed 27074 27077 := g27073
private theorem h32_33 : Mixed 27077 27078 := r27077
private theorem h31_33 : Mixed 27074 27078 := mixed_join (b:=27077) h31_32 h32_33
private theorem h30_33 : Mixed 27073 27078 := mixed_join (b:=27074) h30_31 h31_33
private theorem h33_34 : Mixed 27078 27091 := g27077
private theorem h34_35 : Mixed 27091 27092 := r27091
private theorem h35_36 : Mixed 27092 27103 := g27091
private theorem h34_36 : Mixed 27091 27103 := mixed_join (b:=27092) h34_35 h35_36
private theorem h33_36 : Mixed 27078 27103 := mixed_join (b:=27091) h33_34 h34_36
private theorem h30_36 : Mixed 27073 27103 := mixed_join (b:=27078) h30_33 h33_36
private theorem h24_36 : Mixed 27059 27103 := mixed_join (b:=27073) h24_30 h30_36
private theorem h36_37 : Mixed 27103 27104 := r27103
private theorem h37_38 : Mixed 27104 27107 := g27103
private theorem h38_39 : Mixed 27107 27108 := r27107
private theorem h37_39 : Mixed 27104 27108 := mixed_join (b:=27107) h37_38 h38_39
private theorem h36_39 : Mixed 27103 27108 := mixed_join (b:=27104) h36_37 h37_39
private theorem h39_40 : Mixed 27108 27109 := g27107
private theorem h40_41 : Mixed 27109 27110 := r27109
private theorem h41_42 : Mixed 27110 27127 := g27109
private theorem h40_42 : Mixed 27109 27127 := mixed_join (b:=27110) h40_41 h41_42
private theorem h39_42 : Mixed 27108 27127 := mixed_join (b:=27109) h39_40 h40_42
private theorem h36_42 : Mixed 27103 27127 := mixed_join (b:=27108) h36_39 h39_42
private theorem h42_43 : Mixed 27127 27128 := r27127
private theorem h43_44 : Mixed 27128 27143 := g27127
private theorem h44_45 : Mixed 27143 27144 := r27143
private theorem h43_45 : Mixed 27128 27144 := mixed_join (b:=27143) h43_44 h44_45
private theorem h42_45 : Mixed 27127 27144 := mixed_join (b:=27128) h42_43 h43_45
private theorem h45_46 : Mixed 27144 27179 := g27143
private theorem h46_47 : Mixed 27179 27180 := r27179
private theorem h47_48 : Mixed 27180 27191 := g27179
private theorem h46_48 : Mixed 27179 27191 := mixed_join (b:=27180) h46_47 h47_48
private theorem h45_48 : Mixed 27144 27191 := mixed_join (b:=27179) h45_46 h46_48
private theorem h42_48 : Mixed 27127 27191 := mixed_join (b:=27144) h42_45 h45_48
private theorem h36_48 : Mixed 27103 27191 := mixed_join (b:=27127) h36_42 h42_48
private theorem h24_48 : Mixed 27059 27191 := mixed_join (b:=27103) h24_36 h36_48
private theorem h0_48 : Mixed 26927 27191 := mixed_join (b:=27059) h0_24 h24_48
private theorem h48_49 : Mixed 27191 27192 := r27191
private theorem h49_50 : Mixed 27192 27197 := g27191
private theorem h50_51 : Mixed 27197 27198 := r27197
private theorem h49_51 : Mixed 27192 27198 := mixed_join (b:=27197) h49_50 h50_51
private theorem h48_51 : Mixed 27191 27198 := mixed_join (b:=27192) h48_49 h49_51
private theorem h51_52 : Mixed 27198 27211 := g27197
private theorem h52_53 : Mixed 27211 27212 := r27211
private theorem h53_54 : Mixed 27212 27239 := g27211
private theorem h52_54 : Mixed 27211 27239 := mixed_join (b:=27212) h52_53 h53_54
private theorem h51_54 : Mixed 27198 27239 := mixed_join (b:=27211) h51_52 h52_54
private theorem h48_54 : Mixed 27191 27239 := mixed_join (b:=27198) h48_51 h51_54
private theorem h54_55 : Mixed 27239 27240 := r27239
private theorem h55_56 : Mixed 27240 27241 := g27239
private theorem h56_57 : Mixed 27241 27242 := r27241
private theorem h55_57 : Mixed 27240 27242 := mixed_join (b:=27241) h55_56 h56_57
private theorem h54_57 : Mixed 27239 27242 := mixed_join (b:=27240) h54_55 h55_57
private theorem h57_58 : Mixed 27242 27253 := g27241
private theorem h58_59 : Mixed 27253 27254 := r27253
private theorem h59_60 : Mixed 27254 27259 := g27253
private theorem h58_60 : Mixed 27253 27259 := mixed_join (b:=27254) h58_59 h59_60
private theorem h57_60 : Mixed 27242 27259 := mixed_join (b:=27253) h57_58 h58_60
private theorem h54_60 : Mixed 27239 27259 := mixed_join (b:=27242) h54_57 h57_60
private theorem h48_60 : Mixed 27191 27259 := mixed_join (b:=27239) h48_54 h54_60
private theorem h60_61 : Mixed 27259 27260 := r27259
private theorem h61_62 : Mixed 27260 27271 := g27259
private theorem h62_63 : Mixed 27271 27272 := r27271
private theorem h61_63 : Mixed 27260 27272 := mixed_join (b:=27271) h61_62 h62_63
private theorem h60_63 : Mixed 27259 27272 := mixed_join (b:=27260) h60_61 h61_63
private theorem h63_64 : Mixed 27272 27277 := g27271
private theorem h64_65 : Mixed 27277 27278 := r27277
private theorem h65_66 : Mixed 27278 27281 := g27277
private theorem h64_66 : Mixed 27277 27281 := mixed_join (b:=27278) h64_65 h65_66
private theorem h63_66 : Mixed 27272 27281 := mixed_join (b:=27277) h63_64 h64_66
private theorem h60_66 : Mixed 27259 27281 := mixed_join (b:=27272) h60_63 h63_66
private theorem h66_67 : Mixed 27281 27282 := r27281
private theorem h67_68 : Mixed 27282 27283 := g27281
private theorem h68_69 : Mixed 27283 27284 := r27283
private theorem h67_69 : Mixed 27282 27284 := mixed_join (b:=27283) h67_68 h68_69
private theorem h66_69 : Mixed 27281 27284 := mixed_join (b:=27282) h66_67 h67_69
private theorem h69_70 : Mixed 27284 27299 := g27283
private theorem h70_71 : Mixed 27299 27300 := r27299
private theorem h71_72 : Mixed 27300 27329 := g27299
private theorem h70_72 : Mixed 27299 27329 := mixed_join (b:=27300) h70_71 h71_72
private theorem h69_72 : Mixed 27284 27329 := mixed_join (b:=27299) h69_70 h70_72
private theorem h66_72 : Mixed 27281 27329 := mixed_join (b:=27284) h66_69 h69_72
private theorem h60_72 : Mixed 27259 27329 := mixed_join (b:=27281) h60_66 h66_72
private theorem h48_72 : Mixed 27191 27329 := mixed_join (b:=27259) h48_60 h60_72
private theorem h72_73 : Mixed 27329 27330 := r27329
private theorem h73_74 : Mixed 27330 27337 := g27329
private theorem h74_75 : Mixed 27337 27338 := r27337
private theorem h73_75 : Mixed 27330 27338 := mixed_join (b:=27337) h73_74 h74_75
private theorem h72_75 : Mixed 27329 27338 := mixed_join (b:=27330) h72_73 h73_75
private theorem h75_76 : Mixed 27338 27361 := g27337
private theorem h76_77 : Mixed 27361 27362 := r27361
private theorem h77_78 : Mixed 27362 27367 := g27361
private theorem h76_78 : Mixed 27361 27367 := mixed_join (b:=27362) h76_77 h77_78
private theorem h75_78 : Mixed 27338 27367 := mixed_join (b:=27361) h75_76 h76_78
private theorem h72_78 : Mixed 27329 27367 := mixed_join (b:=27338) h72_75 h75_78
private theorem h78_79 : Mixed 27367 27368 := r27367
private theorem h79_80 : Mixed 27368 27397 := g27367
private theorem h80_81 : Mixed 27397 27398 := r27397
private theorem h79_81 : Mixed 27368 27398 := mixed_join (b:=27397) h79_80 h80_81
private theorem h78_81 : Mixed 27367 27398 := mixed_join (b:=27368) h78_79 h79_81
private theorem h81_82 : Mixed 27398 27407 := g27397
private theorem h82_83 : Mixed 27407 27408 := r27407
private theorem h83_84 : Mixed 27408 27409 := g27407
private theorem h82_84 : Mixed 27407 27409 := mixed_join (b:=27408) h82_83 h83_84
private theorem h81_84 : Mixed 27398 27409 := mixed_join (b:=27407) h81_82 h82_84
private theorem h78_84 : Mixed 27367 27409 := mixed_join (b:=27398) h78_81 h81_84
private theorem h72_84 : Mixed 27329 27409 := mixed_join (b:=27367) h72_78 h78_84
private theorem h84_85 : Mixed 27409 27410 := r27409
private theorem h85_86 : Mixed 27410 27427 := g27409
private theorem h86_87 : Mixed 27427 27428 := r27427
private theorem h85_87 : Mixed 27410 27428 := mixed_join (b:=27427) h85_86 h86_87
private theorem h84_87 : Mixed 27409 27428 := mixed_join (b:=27410) h84_85 h85_87
private theorem h87_88 : Mixed 27428 27431 := g27427
private theorem h88_89 : Mixed 27431 27432 := r27431
private theorem h89_90 : Mixed 27432 27437 := g27431
private theorem h88_90 : Mixed 27431 27437 := mixed_join (b:=27432) h88_89 h89_90
private theorem h87_90 : Mixed 27428 27437 := mixed_join (b:=27431) h87_88 h88_90
private theorem h84_90 : Mixed 27409 27437 := mixed_join (b:=27428) h84_87 h87_90
private theorem h90_91 : Mixed 27437 27438 := r27437
private theorem h91_92 : Mixed 27438 27449 := g27437
private theorem h92_93 : Mixed 27449 27450 := r27449
private theorem h91_93 : Mixed 27438 27450 := mixed_join (b:=27449) h91_92 h92_93
private theorem h90_93 : Mixed 27437 27450 := mixed_join (b:=27438) h90_91 h91_93
private theorem h93_94 : Mixed 27450 27457 := g27449
private theorem h94_95 : Mixed 27457 27458 := r27457
private theorem h95_96 : Mixed 27458 27479 := g27457
private theorem h94_96 : Mixed 27457 27479 := mixed_join (b:=27458) h94_95 h95_96
private theorem h93_96 : Mixed 27450 27479 := mixed_join (b:=27457) h93_94 h94_96
private theorem h90_96 : Mixed 27437 27479 := mixed_join (b:=27450) h90_93 h93_96
private theorem h84_96 : Mixed 27409 27479 := mixed_join (b:=27437) h84_90 h90_96
private theorem h72_96 : Mixed 27329 27479 := mixed_join (b:=27409) h72_84 h84_96
private theorem h48_96 : Mixed 27191 27479 := mixed_join (b:=27329) h48_72 h72_96
private theorem h0_96 : Mixed 26927 27479 := mixed_join (b:=27191) h0_48 h48_96
public theorem rows : Mixed 26927 27479 := h0_96
end ButheNumeric.Rect.RectGroup063
