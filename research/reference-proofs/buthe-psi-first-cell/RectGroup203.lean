module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup203
private theorem s100519x0_1 : Sum (candidate 100519) 1 131 (-432) := checked (by decide +kernel)
private theorem p100519x0_1 : Sum (page 100519) 0 32 9113 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100519x1_2 : Sum (page 100519) 32 32 (-7353) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100519x2_3 : Sum (page 100519) 64 10 (-1065) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100519x1_3 : Sum (page 100519) 32 42 (-8418) := join (a:=32) (n:=32) (m:=10) (z:=(-7353)) (w:=(-1065)) p100519x1_2 p100519x2_3
private theorem p100519x0_3 : Sum (page 100519) 0 74 695 := join (a:=0) (n:=32) (m:=42) (z:=9113) (w:=(-8418)) p100519x0_1 p100519x1_3
private theorem r100519 : Mixed 100519 100520 := rect_one (certify (K:=131) (blocks:=74) (s:=(-432)) (t:=695) (by decide +kernel) s100519x0_1 p100519x0_3 (by decide +kernel))
private theorem g100519 : Mixed 100520 100523 := from_sparse (skip_interval (n:=3) (w:=0x8a208) (by decide +kernel))
private theorem s100523x0_1 : Sum (candidate 100523) 1 131 (-449) := checked (by decide +kernel)
private theorem p100523x0_1 : Sum (page 100523) 0 32 9113 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100523x1_2 : Sum (page 100523) 32 32 (-7333) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100523x2_3 : Sum (page 100523) 64 10 (-1068) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100523x1_3 : Sum (page 100523) 32 42 (-8401) := join (a:=32) (n:=32) (m:=10) (z:=(-7333)) (w:=(-1068)) p100523x1_2 p100523x2_3
private theorem p100523x0_3 : Sum (page 100523) 0 74 712 := join (a:=0) (n:=32) (m:=42) (z:=9113) (w:=(-8401)) p100523x0_1 p100523x1_3
private theorem r100523 : Mixed 100523 100524 := rect_one (certify (K:=131) (blocks:=74) (s:=(-449)) (t:=712) (by decide +kernel) s100523x0_1 p100523x0_3 (by decide +kernel))
private theorem g100523 : Mixed 100524 100537 := from_sparse (skip_interval (n:=13) (w:=0x8028080604728081610018083204) (by decide +kernel))
private theorem s100537x0_1 : Sum (candidate 100537) 1 131 (-457) := checked (by decide +kernel)
private theorem p100537x0_1 : Sum (page 100537) 0 32 9140 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100537x1_2 : Sum (page 100537) 32 32 (-7343) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100537x2_3 : Sum (page 100537) 64 10 (-1077) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100537x1_3 : Sum (page 100537) 32 42 (-8420) := join (a:=32) (n:=32) (m:=10) (z:=(-7343)) (w:=(-1077)) p100537x1_2 p100537x2_3
private theorem p100537x0_3 : Sum (page 100537) 0 74 720 := join (a:=0) (n:=32) (m:=42) (z:=9140) (w:=(-8420)) p100537x0_1 p100537x1_3
private theorem r100537 : Mixed 100537 100538 := rect_one (certify (K:=131) (blocks:=74) (s:=(-457)) (t:=720) (by decide +kernel) s100537x0_1 p100537x0_3 (by decide +kernel))
private theorem g100537 : Mixed 100538 100547 := from_sparse (skip_interval (n:=9) (w:=0x2019003a02038101202) (by decide +kernel))
private theorem s100547x0_1 : Sum (candidate 100547) 1 131 (-465) := checked (by decide +kernel)
private theorem p100547x0_1 : Sum (page 100547) 0 32 9150 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100547x1_2 : Sum (page 100547) 32 32 (-7339) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100547x2_3 : Sum (page 100547) 64 10 (-1083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100547x1_3 : Sum (page 100547) 32 42 (-8422) := join (a:=32) (n:=32) (m:=10) (z:=(-7339)) (w:=(-1083)) p100547x1_2 p100547x2_3
private theorem p100547x0_3 : Sum (page 100547) 0 74 728 := join (a:=0) (n:=32) (m:=42) (z:=9150) (w:=(-8422)) p100547x0_1 p100547x1_3
private theorem r100547 : Mixed 100547 100548 := rect_one (certify (K:=131) (blocks:=74) (s:=(-465)) (t:=728) (by decide +kernel) s100547x0_1 p100547x0_3 (by decide +kernel))
private theorem g100547 : Mixed 100548 100549 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s100549x0_1 : Sum (candidate 100549) 1 131 (-469) := checked (by decide +kernel)
private theorem p100549x0_1 : Sum (page 100549) 0 32 9148 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100549x1_2 : Sum (page 100549) 32 32 (-7336) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100549x2_3 : Sum (page 100549) 64 10 (-1080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100549x1_3 : Sum (page 100549) 32 42 (-8416) := join (a:=32) (n:=32) (m:=10) (z:=(-7336)) (w:=(-1080)) p100549x1_2 p100549x2_3
private theorem p100549x0_3 : Sum (page 100549) 0 74 732 := join (a:=0) (n:=32) (m:=42) (z:=9148) (w:=(-8416)) p100549x0_1 p100549x1_3
private theorem r100549 : Mixed 100549 100550 := rect_one (certify (K:=131) (blocks:=74) (s:=(-469)) (t:=732) (by decide +kernel) s100549x0_1 p100549x0_3 (by decide +kernel))
private theorem g100549 : Mixed 100550 100559 := from_sparse (skip_interval (n:=9) (w:=0x2048100a02608200602) (by decide +kernel))
private theorem s100559x0_1 : Sum (candidate 100559) 1 131 (-464) := checked (by decide +kernel)
private theorem p100559x0_1 : Sum (page 100559) 0 32 9113 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100559x1_2 : Sum (page 100559) 32 32 (-7298) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100559x2_3 : Sum (page 100559) 64 10 (-1088) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100559x1_3 : Sum (page 100559) 32 42 (-8386) := join (a:=32) (n:=32) (m:=10) (z:=(-7298)) (w:=(-1088)) p100559x1_2 p100559x2_3
private theorem p100559x0_3 : Sum (page 100559) 0 74 727 := join (a:=0) (n:=32) (m:=42) (z:=9113) (w:=(-8386)) p100559x0_1 p100559x1_3
private theorem r100559 : Mixed 100559 100560 := rect_one (certify (K:=131) (blocks:=74) (s:=(-464)) (t:=727) (by decide +kernel) s100559x0_1 p100559x0_3 (by decide +kernel))
private theorem g100559 : Mixed 100560 100591 := from_sparse (skip_interval (n:=31) (w:=0x82204018080a080380806040b80856200d8081604518080608098080a0401809c610) (by decide +kernel))
private theorem s100591x0_1 : Sum (candidate 100591) 1 131 (-489) := checked (by decide +kernel)
private theorem p100591x0_1 : Sum (page 100591) 0 32 9172 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100591x1_2 : Sum (page 100591) 32 32 (-7342) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100591x2_3 : Sum (page 100591) 64 10 (-1078) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100591x1_3 : Sum (page 100591) 32 42 (-8420) := join (a:=32) (n:=32) (m:=10) (z:=(-7342)) (w:=(-1078)) p100591x1_2 p100591x2_3
private theorem p100591x0_3 : Sum (page 100591) 0 74 752 := join (a:=0) (n:=32) (m:=42) (z:=9172) (w:=(-8420)) p100591x0_1 p100591x1_3
private theorem r100591 : Mixed 100591 100592 := rect_one (certify (K:=131) (blocks:=74) (s:=(-489)) (t:=752) (by decide +kernel) s100591x0_1 p100591x0_3 (by decide +kernel))
private theorem g100591 : Mixed 100592 100609 := from_sparse (skip_interval (n:=17) (w:=0x100068080604128083a08018086204028081210) (by decide +kernel))
private theorem s100609x0_1 : Sum (candidate 100609) 1 131 (-435) := checked (by decide +kernel)
private theorem p100609x0_1 : Sum (page 100609) 0 32 9144 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100609x1_2 : Sum (page 100609) 32 32 (-7355) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100609x2_3 : Sum (page 100609) 64 10 (-1091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100609x1_3 : Sum (page 100609) 32 42 (-8446) := join (a:=32) (n:=32) (m:=10) (z:=(-7355)) (w:=(-1091)) p100609x1_2 p100609x2_3
private theorem p100609x0_3 : Sum (page 100609) 0 74 698 := join (a:=0) (n:=32) (m:=42) (z:=9144) (w:=(-8446)) p100609x0_1 p100609x1_3
private theorem r100609 : Mixed 100609 100610 := rect_one (certify (K:=131) (blocks:=74) (s:=(-435)) (t:=698) (by decide +kernel) s100609x0_1 p100609x0_3 (by decide +kernel))
private theorem g100609 : Mixed 100610 100613 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s100613x0_1 : Sum (candidate 100613) 1 131 (-448) := checked (by decide +kernel)
private theorem p100613x0_1 : Sum (page 100613) 0 32 9148 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100613x1_2 : Sum (page 100613) 32 32 (-7342) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100613x2_3 : Sum (page 100613) 64 10 (-1095) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100613x1_3 : Sum (page 100613) 32 42 (-8437) := join (a:=32) (n:=32) (m:=10) (z:=(-7342)) (w:=(-1095)) p100613x1_2 p100613x2_3
private theorem p100613x0_3 : Sum (page 100613) 0 74 711 := join (a:=0) (n:=32) (m:=42) (z:=9148) (w:=(-8437)) p100613x0_1 p100613x1_3
private theorem r100613 : Mixed 100613 100614 := rect_one (certify (K:=131) (blocks:=74) (s:=(-448)) (t:=711) (by decide +kernel) s100613x0_1 p100613x0_3 (by decide +kernel))
private theorem g100613 : Mixed 100614 100621 := from_sparse (skip_interval (n:=7) (w:=0x11de02018200a02) (by decide +kernel))
private theorem s100621x0_1 : Sum (candidate 100621) 1 131 (-467) := checked (by decide +kernel)
private theorem p100621x0_1 : Sum (page 100621) 0 32 9148 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100621x1_2 : Sum (page 100621) 32 32 (-7329) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100621x2_3 : Sum (page 100621) 64 10 (-1089) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100621x1_3 : Sum (page 100621) 32 42 (-8418) := join (a:=32) (n:=32) (m:=10) (z:=(-7329)) (w:=(-1089)) p100621x1_2 p100621x2_3
private theorem p100621x0_3 : Sum (page 100621) 0 74 730 := join (a:=0) (n:=32) (m:=42) (z:=9148) (w:=(-8418)) p100621x0_1 p100621x1_3
private theorem r100621 : Mixed 100621 100622 := rect_one (certify (K:=131) (blocks:=74) (s:=(-467)) (t:=730) (by decide +kernel) s100621x0_1 p100621x0_3 (by decide +kernel))
private theorem g100621 : Mixed 100622 100649 := from_sparse (skip_interval (n:=27) (w:=0x201202028102602018800e024e810060206820ce020d8105e02508400602) (by decide +kernel))
private theorem s100649x0_1 : Sum (candidate 100649) 1 131 (-499) := checked (by decide +kernel)
private theorem p100649x0_1 : Sum (page 100649) 0 32 9187 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100649x1_2 : Sum (page 100649) 32 32 (-7332) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100649x2_3 : Sum (page 100649) 64 10 (-1093) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100649x1_3 : Sum (page 100649) 32 42 (-8425) := join (a:=32) (n:=32) (m:=10) (z:=(-7332)) (w:=(-1093)) p100649x1_2 p100649x2_3
private theorem p100649x0_3 : Sum (page 100649) 0 74 762 := join (a:=0) (n:=32) (m:=42) (z:=9187) (w:=(-8425)) p100649x0_1 p100649x1_3
private theorem r100649 : Mixed 100649 100650 := rect_one (certify (K:=131) (blocks:=74) (s:=(-499)) (t:=762) (by decide +kernel) s100649x0_1 p100649x0_3 (by decide +kernel))
private theorem g100649 : Mixed 100650 100669 := from_sparse (skip_interval (n:=19) (w:=0x100e02048205602058100602088400a0201811f602) (by decide +kernel))
private theorem s100669x0_1 : Sum (candidate 100669) 1 131 (-457) := checked (by decide +kernel)
private theorem p100669x0_1 : Sum (page 100669) 0 32 9134 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100669x1_2 : Sum (page 100669) 32 32 (-7326) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100669x2_3 : Sum (page 100669) 64 10 (-1088) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100669x1_3 : Sum (page 100669) 32 42 (-8414) := join (a:=32) (n:=32) (m:=10) (z:=(-7326)) (w:=(-1088)) p100669x1_2 p100669x2_3
private theorem p100669x0_3 : Sum (page 100669) 0 74 720 := join (a:=0) (n:=32) (m:=42) (z:=9134) (w:=(-8414)) p100669x0_1 p100669x1_3
private theorem r100669 : Mixed 100669 100670 := rect_one (certify (K:=131) (blocks:=74) (s:=(-457)) (t:=720) (by decide +kernel) s100669x0_1 p100669x0_3 (by decide +kernel))
private theorem g100669 : Mixed 100670 100673 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s100673x0_1 : Sum (candidate 100673) 1 131 (-448) := checked (by decide +kernel)
private theorem p100673x0_1 : Sum (page 100673) 0 32 9138 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100673x1_2 : Sum (page 100673) 32 32 (-7340) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100673x2_3 : Sum (page 100673) 64 10 (-1087) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100673x1_3 : Sum (page 100673) 32 42 (-8427) := join (a:=32) (n:=32) (m:=10) (z:=(-7340)) (w:=(-1087)) p100673x1_2 p100673x2_3
private theorem p100673x0_3 : Sum (page 100673) 0 74 711 := join (a:=0) (n:=32) (m:=42) (z:=9138) (w:=(-8427)) p100673x0_1 p100673x1_3
private theorem r100673 : Mixed 100673 100674 := rect_one (certify (K:=131) (blocks:=74) (s:=(-448)) (t:=711) (by decide +kernel) s100673x0_1 p100673x0_3 (by decide +kernel))
private theorem g100673 : Mixed 100674 100693 := from_sparse (skip_interval (n:=19) (w:=0x10220201840d60202810a20203820a602018103202) (by decide +kernel))
private theorem s100693x0_1 : Sum (candidate 100693) 1 131 (-415) := checked (by decide +kernel)
private theorem p100693x0_1 : Sum (page 100693) 0 32 9130 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100693x1_2 : Sum (page 100693) 32 32 (-7350) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100693x2_3 : Sum (page 100693) 64 10 (-1102) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100693x1_3 : Sum (page 100693) 32 42 (-8452) := join (a:=32) (n:=32) (m:=10) (z:=(-7350)) (w:=(-1102)) p100693x1_2 p100693x2_3
private theorem p100693x0_3 : Sum (page 100693) 0 74 678 := join (a:=0) (n:=32) (m:=42) (z:=9130) (w:=(-8452)) p100693x0_1 p100693x1_3
private theorem r100693 : Mixed 100693 100694 := rect_one (certify (K:=131) (blocks:=74) (s:=(-415)) (t:=678) (by decide +kernel) s100693x0_1 p100693x0_3 (by decide +kernel))
private theorem g100693 : Mixed 100694 100699 := from_sparse (skip_interval (n:=5) (w:=0x2328200602) (by decide +kernel))
private theorem s100699x0_1 : Sum (candidate 100699) 1 131 (-429) := checked (by decide +kernel)
private theorem p100699x0_1 : Sum (page 100699) 0 32 9134 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100699x1_2 : Sum (page 100699) 32 32 (-7357) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100699x2_3 : Sum (page 100699) 64 10 (-1085) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100699x1_3 : Sum (page 100699) 32 42 (-8442) := join (a:=32) (n:=32) (m:=10) (z:=(-7357)) (w:=(-1085)) p100699x1_2 p100699x2_3
private theorem p100699x0_3 : Sum (page 100699) 0 74 692 := join (a:=0) (n:=32) (m:=42) (z:=9134) (w:=(-8442)) p100699x0_1 p100699x1_3
private theorem r100699 : Mixed 100699 100700 := rect_one (certify (K:=131) (blocks:=74) (s:=(-429)) (t:=692) (by decide +kernel) s100699x0_1 p100699x0_3 (by decide +kernel))
private theorem g100699 : Mixed 100700 100703 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s100703x0_1 : Sum (candidate 100703) 1 131 (-431) := checked (by decide +kernel)
private theorem p100703x0_1 : Sum (page 100703) 0 32 9142 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100703x1_2 : Sum (page 100703) 32 32 (-7359) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100703x2_3 : Sum (page 100703) 64 10 (-1089) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100703x1_3 : Sum (page 100703) 32 42 (-8448) := join (a:=32) (n:=32) (m:=10) (z:=(-7359)) (w:=(-1089)) p100703x1_2 p100703x2_3
private theorem p100703x0_3 : Sum (page 100703) 0 74 694 := join (a:=0) (n:=32) (m:=42) (z:=9142) (w:=(-8448)) p100703x0_1 p100703x1_3
private theorem r100703 : Mixed 100703 100704 := rect_one (certify (K:=131) (blocks:=74) (s:=(-431)) (t:=694) (by decide +kernel) s100703x0_1 p100703x0_3 (by decide +kernel))
private theorem g100703 : Mixed 100704 100733 := from_sparse (skip_interval (n:=29) (w:=0x40180a0e08058080604038085e10048082e04028080608068080e04018080a20) (by decide +kernel))
private theorem s100733x0_1 : Sum (candidate 100733) 1 131 (-406) := checked (by decide +kernel)
private theorem p100733x0_1 : Sum (page 100733) 0 32 9093 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100733x1_2 : Sum (page 100733) 32 32 (-7324) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100733x2_3 : Sum (page 100733) 64 10 (-1100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100733x1_3 : Sum (page 100733) 32 42 (-8424) := join (a:=32) (n:=32) (m:=10) (z:=(-7324)) (w:=(-1100)) p100733x1_2 p100733x2_3
private theorem p100733x0_3 : Sum (page 100733) 0 74 669 := join (a:=0) (n:=32) (m:=42) (z:=9093) (w:=(-8424)) p100733x0_1 p100733x1_3
private theorem r100733 : Mixed 100733 100734 := rect_one (certify (K:=131) (blocks:=74) (s:=(-406)) (t:=669) (by decide +kernel) s100733x0_1 p100733x0_3 (by decide +kernel))
private theorem g100733 : Mixed 100734 100741 := from_sparse (skip_interval (n:=7) (w:=0x1106020da000a02) (by decide +kernel))
private theorem s100741x0_1 : Sum (candidate 100741) 1 130 (-394) := checked (by decide +kernel)
private theorem p100741x0_1 : Sum (page 100741) 0 32 9097 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100741x1_2 : Sum (page 100741) 32 32 (-7338) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100741x2_3 : Sum (page 100741) 64 10 (-1104) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100741x1_3 : Sum (page 100741) 32 42 (-8442) := join (a:=32) (n:=32) (m:=10) (z:=(-7338)) (w:=(-1104)) p100741x1_2 p100741x2_3
private theorem p100741x0_3 : Sum (page 100741) 0 74 655 := join (a:=0) (n:=32) (m:=42) (z:=9097) (w:=(-8442)) p100741x0_1 p100741x1_3
private theorem r100741 : Mixed 100741 100742 := rect_one (certify (K:=130) (blocks:=74) (s:=(-394)) (t:=655) (by decide +kernel) s100741x0_1 p100741x0_3 (by decide +kernel))
private theorem g100741 : Mixed 100742 100747 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s100747x0_1 : Sum (candidate 100747) 1 130 (-397) := checked (by decide +kernel)
private theorem p100747x0_1 : Sum (page 100747) 0 32 9101 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100747x1_2 : Sum (page 100747) 32 32 (-7339) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100747x2_3 : Sum (page 100747) 64 10 (-1104) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100747x1_3 : Sum (page 100747) 32 42 (-8443) := join (a:=32) (n:=32) (m:=10) (z:=(-7339)) (w:=(-1104)) p100747x1_2 p100747x2_3
private theorem p100747x0_3 : Sum (page 100747) 0 74 658 := join (a:=0) (n:=32) (m:=42) (z:=9101) (w:=(-8443)) p100747x0_1 p100747x1_3
private theorem r100747 : Mixed 100747 100748 := rect_one (certify (K:=130) (blocks:=74) (s:=(-397)) (t:=658) (by decide +kernel) s100747x0_1 p100747x0_3 (by decide +kernel))
private theorem g100747 : Mixed 100748 100769 := from_sparse (skip_interval (n:=21) (w:=0x20018080a04068080608088082604048086a10038080604) (by decide +kernel))
private theorem s100769x0_1 : Sum (candidate 100769) 1 130 (-408) := checked (by decide +kernel)
private theorem p100769x0_1 : Sum (page 100769) 0 32 9121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100769x1_2 : Sum (page 100769) 32 32 (-7352) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100769x2_3 : Sum (page 100769) 64 10 (-1100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100769x1_3 : Sum (page 100769) 32 42 (-8452) := join (a:=32) (n:=32) (m:=10) (z:=(-7352)) (w:=(-1100)) p100769x1_2 p100769x2_3
private theorem p100769x0_3 : Sum (page 100769) 0 74 669 := join (a:=0) (n:=32) (m:=42) (z:=9121) (w:=(-8452)) p100769x0_1 p100769x1_3
private theorem r100769 : Mixed 100769 100770 := rect_one (certify (K:=130) (blocks:=74) (s:=(-408)) (t:=669) (by decide +kernel) s100769x0_1 p100769x0_3 (by decide +kernel))
private theorem g100769 : Mixed 100770 100787 := from_sparse (skip_interval (n:=17) (w:=0x201840c2020f8100602598203202048101602) (by decide +kernel))
private theorem s100787x0_1 : Sum (candidate 100787) 1 130 (-377) := checked (by decide +kernel)
private theorem p100787x0_1 : Sum (page 100787) 0 32 9115 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100787x1_2 : Sum (page 100787) 32 32 (-7379) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100787x2_3 : Sum (page 100787) 64 10 (-1098) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100787x1_3 : Sum (page 100787) 32 42 (-8477) := join (a:=32) (n:=32) (m:=10) (z:=(-7379)) (w:=(-1098)) p100787x1_2 p100787x2_3
private theorem p100787x0_3 : Sum (page 100787) 0 74 638 := join (a:=0) (n:=32) (m:=42) (z:=9115) (w:=(-8477)) p100787x0_1 p100787x1_3
private theorem r100787 : Mixed 100787 100788 := rect_one (certify (K:=130) (blocks:=74) (s:=(-377)) (t:=638) (by decide +kernel) s100787x0_1 p100787x0_3 (by decide +kernel))
private theorem g100787 : Mixed 100788 100799 := from_sparse (skip_interval (n:=11) (w:=0x806040280862080d8081a04) (by decide +kernel))
private theorem s100799x0_1 : Sum (candidate 100799) 1 130 (-359) := checked (by decide +kernel)
private theorem p100799x0_1 : Sum (page 100799) 0 32 9173 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100799x1_2 : Sum (page 100799) 32 32 (-7455) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100799x2_3 : Sum (page 100799) 64 10 (-1098) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100799x1_3 : Sum (page 100799) 32 42 (-8553) := join (a:=32) (n:=32) (m:=10) (z:=(-7455)) (w:=(-1098)) p100799x1_2 p100799x2_3
private theorem p100799x0_3 : Sum (page 100799) 0 74 620 := join (a:=0) (n:=32) (m:=42) (z:=9173) (w:=(-8553)) p100799x0_1 p100799x1_3
private theorem r100799 : Mixed 100799 100800 := rect_one (certify (K:=130) (blocks:=74) (s:=(-359)) (t:=620) (by decide +kernel) s100799x0_1 p100799x0_3 (by decide +kernel))
private theorem g100799 : Mixed 100800 100801 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s100801x0_1 : Sum (candidate 100801) 1 130 (-358) := checked (by decide +kernel)
private theorem p100801x0_1 : Sum (page 100801) 0 32 9152 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100801x1_2 : Sum (page 100801) 32 32 (-7434) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100801x2_3 : Sum (page 100801) 64 10 (-1099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100801x1_3 : Sum (page 100801) 32 42 (-8533) := join (a:=32) (n:=32) (m:=10) (z:=(-7434)) (w:=(-1099)) p100801x1_2 p100801x2_3
private theorem p100801x0_3 : Sum (page 100801) 0 74 619 := join (a:=0) (n:=32) (m:=42) (z:=9152) (w:=(-8533)) p100801x0_1 p100801x1_3
private theorem r100801 : Mixed 100801 100802 := rect_one (certify (K:=130) (blocks:=74) (s:=(-358)) (t:=619) (by decide +kernel) s100801x0_1 p100801x0_3 (by decide +kernel))
private theorem g100801 : Mixed 100802 100811 := from_sparse (skip_interval (n:=9) (w:=0x2048200e02028100602) (by decide +kernel))
private theorem s100811x0_1 : Sum (candidate 100811) 1 130 (-385) := checked (by decide +kernel)
private theorem p100811x0_1 : Sum (page 100811) 0 32 9169 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100811x1_2 : Sum (page 100811) 32 32 (-7439) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100811x2_3 : Sum (page 100811) 64 10 (-1084) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100811x1_3 : Sum (page 100811) 32 42 (-8523) := join (a:=32) (n:=32) (m:=10) (z:=(-7439)) (w:=(-1084)) p100811x1_2 p100811x2_3
private theorem p100811x0_3 : Sum (page 100811) 0 74 646 := join (a:=0) (n:=32) (m:=42) (z:=9169) (w:=(-8523)) p100811x0_1 p100811x1_3
private theorem r100811 : Mixed 100811 100812 := rect_one (certify (K:=130) (blocks:=74) (s:=(-385)) (t:=646) (by decide +kernel) s100811x0_1 p100811x0_3 (by decide +kernel))
private theorem g100811 : Mixed 100812 100823 := from_sparse (skip_interval (n:=11) (w:=0x80604148096a10018089204) (by decide +kernel))
private theorem s100823x0_1 : Sum (candidate 100823) 1 130 (-412) := checked (by decide +kernel)
private theorem p100823x0_1 : Sum (page 100823) 0 32 9156 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100823x1_2 : Sum (page 100823) 32 32 (-7401) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100823x2_3 : Sum (page 100823) 64 10 (-1082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100823x1_3 : Sum (page 100823) 32 42 (-8483) := join (a:=32) (n:=32) (m:=10) (z:=(-7401)) (w:=(-1082)) p100823x1_2 p100823x2_3
private theorem p100823x0_3 : Sum (page 100823) 0 74 673 := join (a:=0) (n:=32) (m:=42) (z:=9156) (w:=(-8483)) p100823x0_1 p100823x1_3
private theorem r100823 : Mixed 100823 100824 := rect_one (certify (K:=130) (blocks:=74) (s:=(-412)) (t:=673) (by decide +kernel) s100823x0_1 p100823x0_3 (by decide +kernel))
private theorem g100823 : Mixed 100824 100829 := from_sparse (skip_interval (n:=5) (w:=0x4048083208) (by decide +kernel))
private theorem s100829x0_1 : Sum (candidate 100829) 1 130 (-430) := checked (by decide +kernel)
private theorem p100829x0_1 : Sum (page 100829) 0 32 9174 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100829x1_2 : Sum (page 100829) 32 32 (-7403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100829x2_3 : Sum (page 100829) 64 10 (-1080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100829x1_3 : Sum (page 100829) 32 42 (-8483) := join (a:=32) (n:=32) (m:=10) (z:=(-7403)) (w:=(-1080)) p100829x1_2 p100829x2_3
private theorem p100829x0_3 : Sum (page 100829) 0 74 691 := join (a:=0) (n:=32) (m:=42) (z:=9174) (w:=(-8483)) p100829x0_1 p100829x1_3
private theorem r100829 : Mixed 100829 100830 := rect_one (certify (K:=130) (blocks:=74) (s:=(-430)) (t:=691) (by decide +kernel) s100829x0_1 p100829x0_3 (by decide +kernel))
private theorem g100829 : Mixed 100830 100847 := from_sparse (skip_interval (n:=17) (w:=0x2798103e02068200602058100a02018807602) (by decide +kernel))
private theorem s100847x0_1 : Sum (candidate 100847) 1 130 (-401) := checked (by decide +kernel)
private theorem p100847x0_1 : Sum (page 100847) 0 32 9131 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100847x1_2 : Sum (page 100847) 32 32 (-7397) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100847x2_3 : Sum (page 100847) 64 10 (-1072) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100847x1_3 : Sum (page 100847) 32 42 (-8469) := join (a:=32) (n:=32) (m:=10) (z:=(-7397)) (w:=(-1072)) p100847x1_2 p100847x2_3
private theorem p100847x0_3 : Sum (page 100847) 0 74 662 := join (a:=0) (n:=32) (m:=42) (z:=9131) (w:=(-8469)) p100847x0_1 p100847x1_3
private theorem r100847 : Mixed 100847 100848 := rect_one (certify (K:=130) (blocks:=74) (s:=(-401)) (t:=662) (by decide +kernel) s100847x0_1 p100847x0_3 (by decide +kernel))
private theorem g100847 : Mixed 100848 100853 := from_sparse (skip_interval (n:=5) (w:=0x4018080e10) (by decide +kernel))
private theorem s100853x0_1 : Sum (candidate 100853) 1 130 (-397) := checked (by decide +kernel)
private theorem p100853x0_1 : Sum (page 100853) 0 32 9134 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100853x1_2 : Sum (page 100853) 32 32 (-7410) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100853x2_3 : Sum (page 100853) 64 10 (-1066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100853x1_3 : Sum (page 100853) 32 42 (-8476) := join (a:=32) (n:=32) (m:=10) (z:=(-7410)) (w:=(-1066)) p100853x1_2 p100853x2_3
private theorem p100853x0_3 : Sum (page 100853) 0 74 658 := join (a:=0) (n:=32) (m:=42) (z:=9134) (w:=(-8476)) p100853x0_1 p100853x1_3
private theorem r100853 : Mixed 100853 100854 := rect_one (certify (K:=130) (blocks:=74) (s:=(-397)) (t:=658) (by decide +kernel) s100853x0_1 p100853x0_3 (by decide +kernel))
private theorem g100853 : Mixed 100854 100907 := from_sparse (skip_interval (n:=53) (w:=0x20182016020b8103602518800a02018106202748200602028109e020484232020381006024a8202602018101a0202b141202908101602018200a02) (by decide +kernel))
private theorem s100907x0_1 : Sum (candidate 100907) 1 130 (-414) := checked (by decide +kernel)
private theorem p100907x0_1 : Sum (page 100907) 0 32 9114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100907x1_2 : Sum (page 100907) 32 32 (-7387) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100907x2_3 : Sum (page 100907) 64 10 (-1052) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100907x1_3 : Sum (page 100907) 32 42 (-8439) := join (a:=32) (n:=32) (m:=10) (z:=(-7387)) (w:=(-1052)) p100907x1_2 p100907x2_3
private theorem p100907x0_3 : Sum (page 100907) 0 74 675 := join (a:=0) (n:=32) (m:=42) (z:=9114) (w:=(-8439)) p100907x0_1 p100907x1_3
private theorem r100907 : Mixed 100907 100908 := rect_one (certify (K:=130) (blocks:=74) (s:=(-414)) (t:=675) (by decide +kernel) s100907x0_1 p100907x0_3 (by decide +kernel))
private theorem g100907 : Mixed 100908 100913 := from_sparse (skip_interval (n:=5) (w:=0x10018082604) (by decide +kernel))
private theorem s100913x0_1 : Sum (candidate 100913) 1 130 (-413) := checked (by decide +kernel)
private theorem p100913x0_1 : Sum (page 100913) 0 32 9095 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100913x1_2 : Sum (page 100913) 32 32 (-7376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100913x2_3 : Sum (page 100913) 64 10 (-1045) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100913x1_3 : Sum (page 100913) 32 42 (-8421) := join (a:=32) (n:=32) (m:=10) (z:=(-7376)) (w:=(-1045)) p100913x1_2 p100913x2_3
private theorem p100913x0_3 : Sum (page 100913) 0 74 674 := join (a:=0) (n:=32) (m:=42) (z:=9095) (w:=(-8421)) p100913x0_1 p100913x1_3
private theorem r100913 : Mixed 100913 100914 := rect_one (certify (K:=130) (blocks:=74) (s:=(-413)) (t:=674) (by decide +kernel) s100913x0_1 p100913x0_3 (by decide +kernel))
private theorem g100913 : Mixed 100914 100927 := from_sparse (skip_interval (n:=13) (w:=0x20c8100602158200e02048100a02) (by decide +kernel))
private theorem s100927x0_1 : Sum (candidate 100927) 1 130 (-392) := checked (by decide +kernel)
private theorem p100927x0_1 : Sum (page 100927) 0 32 9074 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100927x1_2 : Sum (page 100927) 32 32 (-7380) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100927x2_3 : Sum (page 100927) 64 10 (-1041) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100927x1_3 : Sum (page 100927) 32 42 (-8421) := join (a:=32) (n:=32) (m:=10) (z:=(-7380)) (w:=(-1041)) p100927x1_2 p100927x2_3
private theorem p100927x0_3 : Sum (page 100927) 0 74 653 := join (a:=0) (n:=32) (m:=42) (z:=9074) (w:=(-8421)) p100927x0_1 p100927x1_3
private theorem r100927 : Mixed 100927 100928 := rect_one (certify (K:=130) (blocks:=74) (s:=(-392)) (t:=653) (by decide +kernel) s100927x0_1 p100927x0_3 (by decide +kernel))
private theorem g100927 : Mixed 100928 100931 := from_sparse (skip_interval (n:=3) (w:=0x80640) (by decide +kernel))
private theorem s100931x0_1 : Sum (candidate 100931) 1 130 (-380) := checked (by decide +kernel)
private theorem p100931x0_1 : Sum (page 100931) 0 32 9060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100931x1_2 : Sum (page 100931) 32 32 (-7376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100931x2_3 : Sum (page 100931) 64 10 (-1043) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100931x1_3 : Sum (page 100931) 32 42 (-8419) := join (a:=32) (n:=32) (m:=10) (z:=(-7376)) (w:=(-1043)) p100931x1_2 p100931x2_3
private theorem p100931x0_3 : Sum (page 100931) 0 74 641 := join (a:=0) (n:=32) (m:=42) (z:=9060) (w:=(-8419)) p100931x0_1 p100931x1_3
private theorem r100931 : Mixed 100931 100932 := rect_one (certify (K:=130) (blocks:=74) (s:=(-380)) (t:=641) (by decide +kernel) s100931x0_1 p100931x0_3 (by decide +kernel))
private theorem g100931 : Mixed 100932 100937 := from_sparse (skip_interval (n:=5) (w:=0x8048080e04) (by decide +kernel))
private theorem s100937x0_1 : Sum (candidate 100937) 1 130 (-406) := checked (by decide +kernel)
private theorem p100937x0_1 : Sum (page 100937) 0 32 9082 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100937x1_2 : Sum (page 100937) 32 32 (-7371) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100937x2_3 : Sum (page 100937) 64 10 (-1044) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100937x1_3 : Sum (page 100937) 32 42 (-8415) := join (a:=32) (n:=32) (m:=10) (z:=(-7371)) (w:=(-1044)) p100937x1_2 p100937x2_3
private theorem p100937x0_3 : Sum (page 100937) 0 74 667 := join (a:=0) (n:=32) (m:=42) (z:=9082) (w:=(-8415)) p100937x0_1 p100937x1_3
private theorem r100937 : Mixed 100937 100938 := rect_one (certify (K:=130) (blocks:=74) (s:=(-406)) (t:=667) (by decide +kernel) s100937x0_1 p100937x0_3 (by decide +kernel))
private theorem g100937 : Mixed 100938 100943 := from_sparse (skip_interval (n:=5) (w:=0x2018118202) (by decide +kernel))
private theorem s100943x0_1 : Sum (candidate 100943) 1 130 (-395) := checked (by decide +kernel)
private theorem p100943x0_1 : Sum (page 100943) 0 32 9061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100943x1_2 : Sum (page 100943) 32 32 (-7359) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100943x2_3 : Sum (page 100943) 64 10 (-1046) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100943x1_3 : Sum (page 100943) 32 42 (-8405) := join (a:=32) (n:=32) (m:=10) (z:=(-7359)) (w:=(-1046)) p100943x1_2 p100943x2_3
private theorem p100943x0_3 : Sum (page 100943) 0 74 656 := join (a:=0) (n:=32) (m:=42) (z:=9061) (w:=(-8405)) p100943x0_1 p100943x1_3
private theorem r100943 : Mixed 100943 100944 := rect_one (certify (K:=130) (blocks:=74) (s:=(-395)) (t:=656) (by decide +kernel) s100943x0_1 p100943x0_3 (by decide +kernel))
private theorem g100943 : Mixed 100944 100957 := from_sparse (skip_interval (n:=13) (w:=0x40280836084e8083a04018080a10) (by decide +kernel))
private theorem s100957x0_1 : Sum (candidate 100957) 1 130 (-444) := checked (by decide +kernel)
private theorem p100957x0_1 : Sum (page 100957) 0 32 9103 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100957x1_2 : Sum (page 100957) 32 32 (-7347) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100957x2_3 : Sum (page 100957) 64 10 (-1051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100957x1_3 : Sum (page 100957) 32 42 (-8398) := join (a:=32) (n:=32) (m:=10) (z:=(-7347)) (w:=(-1051)) p100957x1_2 p100957x2_3
private theorem p100957x0_3 : Sum (page 100957) 0 74 705 := join (a:=0) (n:=32) (m:=42) (z:=9103) (w:=(-8398)) p100957x0_1 p100957x1_3
private theorem r100957 : Mixed 100957 100958 := rect_one (certify (K:=130) (blocks:=74) (s:=(-444)) (t:=705) (by decide +kernel) s100957x0_1 p100957x0_3 (by decide +kernel))
private theorem g100957 : Mixed 100958 100981 := from_sparse (skip_interval (n:=23) (w:=0x11e202018403202128101202058203e02018102202038800602) (by decide +kernel))
private theorem s100981x0_1 : Sum (candidate 100981) 1 130 (-436) := checked (by decide +kernel)
private theorem p100981x0_1 : Sum (page 100981) 0 32 9091 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100981x1_2 : Sum (page 100981) 32 32 (-7365) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100981x2_3 : Sum (page 100981) 64 10 (-1029) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100981x1_3 : Sum (page 100981) 32 42 (-8394) := join (a:=32) (n:=32) (m:=10) (z:=(-7365)) (w:=(-1029)) p100981x1_2 p100981x2_3
private theorem p100981x0_3 : Sum (page 100981) 0 74 697 := join (a:=0) (n:=32) (m:=42) (z:=9091) (w:=(-8394)) p100981x0_1 p100981x1_3
private theorem r100981 : Mixed 100981 100982 := rect_one (certify (K:=130) (blocks:=74) (s:=(-436)) (t:=697) (by decide +kernel) s100981x0_1 p100981x0_3 (by decide +kernel))
private theorem g100981 : Mixed 100982 100987 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s100987x0_1 : Sum (candidate 100987) 1 130 (-458) := checked (by decide +kernel)
private theorem p100987x0_1 : Sum (page 100987) 0 32 9102 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100987x1_2 : Sum (page 100987) 32 32 (-7353) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100987x2_3 : Sum (page 100987) 64 10 (-1030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100987x1_3 : Sum (page 100987) 32 42 (-8383) := join (a:=32) (n:=32) (m:=10) (z:=(-7353)) (w:=(-1030)) p100987x1_2 p100987x2_3
private theorem p100987x0_3 : Sum (page 100987) 0 74 719 := join (a:=0) (n:=32) (m:=42) (z:=9102) (w:=(-8383)) p100987x0_1 p100987x1_3
private theorem r100987 : Mixed 100987 100988 := rect_one (certify (K:=130) (blocks:=74) (s:=(-458)) (t:=719) (by decide +kernel) s100987x0_1 p100987x0_3 (by decide +kernel))
private theorem g100987 : Mixed 100988 100999 := from_sparse (skip_interval (n:=11) (w:=0x81a04018082e80058081204) (by decide +kernel))
private theorem s100999x0_1 : Sum (candidate 100999) 1 130 (-441) := checked (by decide +kernel)
private theorem p100999x0_1 : Sum (page 100999) 0 32 9093 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100999x1_2 : Sum (page 100999) 32 32 (-7339) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100999x2_3 : Sum (page 100999) 64 10 (-1052) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p100999x1_3 : Sum (page 100999) 32 42 (-8391) := join (a:=32) (n:=32) (m:=10) (z:=(-7339)) (w:=(-1052)) p100999x1_2 p100999x2_3
private theorem p100999x0_3 : Sum (page 100999) 0 74 702 := join (a:=0) (n:=32) (m:=42) (z:=9093) (w:=(-8391)) p100999x0_1 p100999x1_3
private theorem r100999 : Mixed 100999 101000 := rect_one (certify (K:=130) (blocks:=74) (s:=(-441)) (t:=702) (by decide +kernel) s100999x0_1 p100999x0_3 (by decide +kernel))
private theorem g100999 : Mixed 101000 101009 := from_sparse (skip_interval (n:=9) (w:=0x10288080a04038080608) (by decide +kernel))
private theorem s101009x0_1 : Sum (candidate 101009) 1 130 (-470) := checked (by decide +kernel)
private theorem p101009x0_1 : Sum (page 101009) 0 32 9093 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101009x1_2 : Sum (page 101009) 32 32 (-7312) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101009x2_3 : Sum (page 101009) 64 10 (-1050) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101009x1_3 : Sum (page 101009) 32 42 (-8362) := join (a:=32) (n:=32) (m:=10) (z:=(-7312)) (w:=(-1050)) p101009x1_2 p101009x2_3
private theorem p101009x0_3 : Sum (page 101009) 0 74 731 := join (a:=0) (n:=32) (m:=42) (z:=9093) (w:=(-8362)) p101009x0_1 p101009x1_3
private theorem r101009 : Mixed 101009 101010 := rect_one (certify (K:=130) (blocks:=74) (s:=(-470)) (t:=731) (by decide +kernel) s101009x0_1 p101009x0_3 (by decide +kernel))
private theorem g101009 : Mixed 101010 101021 := from_sparse (skip_interval (n:=11) (w:=0x100602038200a0201810a602) (by decide +kernel))
private theorem s101021x0_1 : Sum (candidate 101021) 1 130 (-504) := checked (by decide +kernel)
private theorem p101021x0_1 : Sum (page 101021) 0 32 9118 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101021x1_2 : Sum (page 101021) 32 32 (-7306) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101021x2_3 : Sum (page 101021) 64 10 (-1047) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101021x1_3 : Sum (page 101021) 32 42 (-8353) := join (a:=32) (n:=32) (m:=10) (z:=(-7306)) (w:=(-1047)) p101021x1_2 p101021x2_3
private theorem p101021x0_3 : Sum (page 101021) 0 74 765 := join (a:=0) (n:=32) (m:=42) (z:=9118) (w:=(-8353)) p101021x0_1 p101021x1_3
private theorem r101021 : Mixed 101021 101022 := rect_one (certify (K:=130) (blocks:=74) (s:=(-504)) (t:=765) (by decide +kernel) s101021x0_1 p101021x0_3 (by decide +kernel))
private theorem g101021 : Mixed 101022 101027 := from_sparse (skip_interval (n:=5) (w:=0x2048801a02) (by decide +kernel))
private theorem s101027x0_1 : Sum (candidate 101027) 1 130 (-512) := checked (by decide +kernel)
private theorem p101027x0_1 : Sum (page 101027) 0 32 9126 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101027x1_2 : Sum (page 101027) 32 32 (-7308) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101027x2_3 : Sum (page 101027) 64 10 (-1045) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101027x1_3 : Sum (page 101027) 32 42 (-8353) := join (a:=32) (n:=32) (m:=10) (z:=(-7308)) (w:=(-1045)) p101027x1_2 p101027x2_3
private theorem p101027x0_3 : Sum (page 101027) 0 74 773 := join (a:=0) (n:=32) (m:=42) (z:=9126) (w:=(-8353)) p101027x0_1 p101027x1_3
private theorem r101027 : Mixed 101027 101028 := rect_one (certify (K:=130) (blocks:=74) (s:=(-512)) (t:=773) (by decide +kernel) s101027x0_1 p101027x0_3 (by decide +kernel))
private theorem g101027 : Mixed 101028 101051 := from_sparse (skip_interval (n:=23) (w:=0x80608128080a04048089e105f8080604028088e08018083e04) (by decide +kernel))
private theorem s101051x0_1 : Sum (candidate 101051) 1 130 (-474) := checked (by decide +kernel)
private theorem p101051x0_1 : Sum (page 101051) 0 32 9135 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101051x1_2 : Sum (page 101051) 32 32 (-7363) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101051x2_3 : Sum (page 101051) 64 10 (-1037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101051x1_3 : Sum (page 101051) 32 42 (-8400) := join (a:=32) (n:=32) (m:=10) (z:=(-7363)) (w:=(-1037)) p101051x1_2 p101051x2_3
private theorem p101051x0_3 : Sum (page 101051) 0 74 735 := join (a:=0) (n:=32) (m:=42) (z:=9135) (w:=(-8400)) p101051x0_1 p101051x1_3
private theorem r101051 : Mixed 101051 101052 := rect_one (certify (K:=130) (blocks:=74) (s:=(-474)) (t:=735) (by decide +kernel) s101051x0_1 p101051x0_3 (by decide +kernel))
private theorem g101051 : Mixed 101052 101063 := from_sparse (skip_interval (n:=11) (w:=0x83604038081640018091604) (by decide +kernel))
private theorem s101063x0_1 : Sum (candidate 101063) 1 130 (-469) := checked (by decide +kernel)
private theorem p101063x0_1 : Sum (page 101063) 0 32 9121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101063x1_2 : Sum (page 101063) 32 32 (-7347) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101063x2_3 : Sum (page 101063) 64 10 (-1044) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101063x1_3 : Sum (page 101063) 32 42 (-8391) := join (a:=32) (n:=32) (m:=10) (z:=(-7347)) (w:=(-1044)) p101063x1_2 p101063x2_3
private theorem p101063x0_3 : Sum (page 101063) 0 74 730 := join (a:=0) (n:=32) (m:=42) (z:=9121) (w:=(-8391)) p101063x0_1 p101063x1_3
private theorem r101063 : Mixed 101063 101064 := rect_one (certify (K:=130) (blocks:=74) (s:=(-469)) (t:=730) (by decide +kernel) s101063x0_1 p101063x0_3 (by decide +kernel))
private theorem g101063 : Mixed 101064 101081 := from_sparse (skip_interval (n:=17) (w:=0x8048087a040c80806101a809a604018080a08) (by decide +kernel))
private theorem s101081x0_1 : Sum (candidate 101081) 1 130 (-515) := checked (by decide +kernel)
private theorem p101081x0_1 : Sum (page 101081) 0 32 9138 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101081x1_2 : Sum (page 101081) 32 32 (-7316) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101081x2_3 : Sum (page 101081) 64 10 (-1046) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101081x1_3 : Sum (page 101081) 32 42 (-8362) := join (a:=32) (n:=32) (m:=10) (z:=(-7316)) (w:=(-1046)) p101081x1_2 p101081x2_3
private theorem p101081x0_3 : Sum (page 101081) 0 74 776 := join (a:=0) (n:=32) (m:=42) (z:=9138) (w:=(-8362)) p101081x0_1 p101081x1_3
private theorem r101081 : Mixed 101081 101082 := rect_one (certify (K:=130) (blocks:=74) (s:=(-515)) (t:=776) (by decide +kernel) s101081x0_1 p101081x0_3 (by decide +kernel))
private theorem g101081 : Mixed 101082 101089 := from_sparse (skip_interval (n:=7) (w:=0x806202018121e02) (by decide +kernel))
private theorem s101089x0_1 : Sum (candidate 101089) 1 130 (-528) := checked (by decide +kernel)
private theorem p101089x0_1 : Sum (page 101089) 0 32 9134 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101089x1_2 : Sum (page 101089) 32 32 (-7306) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101089x2_3 : Sum (page 101089) 64 10 (-1039) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101089x1_3 : Sum (page 101089) 32 42 (-8345) := join (a:=32) (n:=32) (m:=10) (z:=(-7306)) (w:=(-1039)) p101089x1_2 p101089x2_3
private theorem p101089x0_3 : Sum (page 101089) 0 74 789 := join (a:=0) (n:=32) (m:=42) (z:=9134) (w:=(-8345)) p101089x0_1 p101089x1_3
private theorem r101089 : Mixed 101089 101090 := rect_one (certify (K:=130) (blocks:=74) (s:=(-528)) (t:=789) (by decide +kernel) s101089x0_1 p101089x0_3 (by decide +kernel))
private theorem g101089 : Mixed 101090 101107 := from_sparse (skip_interval (n:=17) (w:=0x2028400602038102202048200a02158100602) (by decide +kernel))
private theorem s101107x0_1 : Sum (candidate 101107) 1 130 (-498) := checked (by decide +kernel)
private theorem p101107x0_1 : Sum (page 101107) 0 32 9091 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101107x1_2 : Sum (page 101107) 32 32 (-7296) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101107x2_3 : Sum (page 101107) 64 10 (-1036) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101107x1_3 : Sum (page 101107) 32 42 (-8332) := join (a:=32) (n:=32) (m:=10) (z:=(-7296)) (w:=(-1036)) p101107x1_2 p101107x2_3
private theorem p101107x0_3 : Sum (page 101107) 0 74 759 := join (a:=0) (n:=32) (m:=42) (z:=9091) (w:=(-8332)) p101107x0_1 p101107x1_3
private theorem r101107 : Mixed 101107 101108 := rect_one (certify (K:=130) (blocks:=74) (s:=(-498)) (t:=759) (by decide +kernel) s101107x0_1 p101107x0_3 (by decide +kernel))
private theorem g101107 : Mixed 101108 101111 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s101111x0_1 : Sum (candidate 101111) 1 130 (-475) := checked (by decide +kernel)
private theorem p101111x0_1 : Sum (page 101111) 0 32 9090 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101111x1_2 : Sum (page 101111) 32 32 (-7317) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101111x2_3 : Sum (page 101111) 64 10 (-1037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101111x1_3 : Sum (page 101111) 32 42 (-8354) := join (a:=32) (n:=32) (m:=10) (z:=(-7317)) (w:=(-1037)) p101111x1_2 p101111x2_3
private theorem p101111x0_3 : Sum (page 101111) 0 74 736 := join (a:=0) (n:=32) (m:=42) (z:=9090) (w:=(-8354)) p101111x0_1 p101111x1_3
private theorem r101111 : Mixed 101111 101112 := rect_one (certify (K:=130) (blocks:=74) (s:=(-475)) (t:=736) (by decide +kernel) s101111x0_1 p101111x0_3 (by decide +kernel))
private theorem g101111 : Mixed 101112 101113 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s101113x0_1 : Sum (candidate 101113) 1 130 (-466) := checked (by decide +kernel)
private theorem p101113x0_1 : Sum (page 101113) 0 32 9087 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101113x1_2 : Sum (page 101113) 32 32 (-7326) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101113x2_3 : Sum (page 101113) 64 10 (-1034) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101113x1_3 : Sum (page 101113) 32 42 (-8360) := join (a:=32) (n:=32) (m:=10) (z:=(-7326)) (w:=(-1034)) p101113x1_2 p101113x2_3
private theorem p101113x0_3 : Sum (page 101113) 0 74 727 := join (a:=0) (n:=32) (m:=42) (z:=9087) (w:=(-8360)) p101113x0_1 p101113x1_3
private theorem r101113 : Mixed 101113 101114 := rect_one (certify (K:=130) (blocks:=74) (s:=(-466)) (t:=727) (by decide +kernel) s101113x0_1 p101113x0_3 (by decide +kernel))
private theorem g101113 : Mixed 101114 101117 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem h0_1 : Mixed 100519 100520 := r100519
private theorem h1_2 : Mixed 100520 100523 := g100519
private theorem h2_3 : Mixed 100523 100524 := r100523
private theorem h1_3 : Mixed 100520 100524 := mixed_join (b:=100523) h1_2 h2_3
private theorem h0_3 : Mixed 100519 100524 := mixed_join (b:=100520) h0_1 h1_3
private theorem h3_4 : Mixed 100524 100537 := g100523
private theorem h4_5 : Mixed 100537 100538 := r100537
private theorem h5_6 : Mixed 100538 100547 := g100537
private theorem h4_6 : Mixed 100537 100547 := mixed_join (b:=100538) h4_5 h5_6
private theorem h3_6 : Mixed 100524 100547 := mixed_join (b:=100537) h3_4 h4_6
private theorem h0_6 : Mixed 100519 100547 := mixed_join (b:=100524) h0_3 h3_6
private theorem h6_7 : Mixed 100547 100548 := r100547
private theorem h7_8 : Mixed 100548 100549 := g100547
private theorem h8_9 : Mixed 100549 100550 := r100549
private theorem h7_9 : Mixed 100548 100550 := mixed_join (b:=100549) h7_8 h8_9
private theorem h6_9 : Mixed 100547 100550 := mixed_join (b:=100548) h6_7 h7_9
private theorem h9_10 : Mixed 100550 100559 := g100549
private theorem h10_11 : Mixed 100559 100560 := r100559
private theorem h11_12 : Mixed 100560 100591 := g100559
private theorem h10_12 : Mixed 100559 100591 := mixed_join (b:=100560) h10_11 h11_12
private theorem h9_12 : Mixed 100550 100591 := mixed_join (b:=100559) h9_10 h10_12
private theorem h6_12 : Mixed 100547 100591 := mixed_join (b:=100550) h6_9 h9_12
private theorem h0_12 : Mixed 100519 100591 := mixed_join (b:=100547) h0_6 h6_12
private theorem h12_13 : Mixed 100591 100592 := r100591
private theorem h13_14 : Mixed 100592 100609 := g100591
private theorem h14_15 : Mixed 100609 100610 := r100609
private theorem h13_15 : Mixed 100592 100610 := mixed_join (b:=100609) h13_14 h14_15
private theorem h12_15 : Mixed 100591 100610 := mixed_join (b:=100592) h12_13 h13_15
private theorem h15_16 : Mixed 100610 100613 := g100609
private theorem h16_17 : Mixed 100613 100614 := r100613
private theorem h17_18 : Mixed 100614 100621 := g100613
private theorem h16_18 : Mixed 100613 100621 := mixed_join (b:=100614) h16_17 h17_18
private theorem h15_18 : Mixed 100610 100621 := mixed_join (b:=100613) h15_16 h16_18
private theorem h12_18 : Mixed 100591 100621 := mixed_join (b:=100610) h12_15 h15_18
private theorem h18_19 : Mixed 100621 100622 := r100621
private theorem h19_20 : Mixed 100622 100649 := g100621
private theorem h20_21 : Mixed 100649 100650 := r100649
private theorem h19_21 : Mixed 100622 100650 := mixed_join (b:=100649) h19_20 h20_21
private theorem h18_21 : Mixed 100621 100650 := mixed_join (b:=100622) h18_19 h19_21
private theorem h21_22 : Mixed 100650 100669 := g100649
private theorem h22_23 : Mixed 100669 100670 := r100669
private theorem h23_24 : Mixed 100670 100673 := g100669
private theorem h22_24 : Mixed 100669 100673 := mixed_join (b:=100670) h22_23 h23_24
private theorem h21_24 : Mixed 100650 100673 := mixed_join (b:=100669) h21_22 h22_24
private theorem h18_24 : Mixed 100621 100673 := mixed_join (b:=100650) h18_21 h21_24
private theorem h12_24 : Mixed 100591 100673 := mixed_join (b:=100621) h12_18 h18_24
private theorem h0_24 : Mixed 100519 100673 := mixed_join (b:=100591) h0_12 h12_24
private theorem h24_25 : Mixed 100673 100674 := r100673
private theorem h25_26 : Mixed 100674 100693 := g100673
private theorem h26_27 : Mixed 100693 100694 := r100693
private theorem h25_27 : Mixed 100674 100694 := mixed_join (b:=100693) h25_26 h26_27
private theorem h24_27 : Mixed 100673 100694 := mixed_join (b:=100674) h24_25 h25_27
private theorem h27_28 : Mixed 100694 100699 := g100693
private theorem h28_29 : Mixed 100699 100700 := r100699
private theorem h29_30 : Mixed 100700 100703 := g100699
private theorem h28_30 : Mixed 100699 100703 := mixed_join (b:=100700) h28_29 h29_30
private theorem h27_30 : Mixed 100694 100703 := mixed_join (b:=100699) h27_28 h28_30
private theorem h24_30 : Mixed 100673 100703 := mixed_join (b:=100694) h24_27 h27_30
private theorem h30_31 : Mixed 100703 100704 := r100703
private theorem h31_32 : Mixed 100704 100733 := g100703
private theorem h32_33 : Mixed 100733 100734 := r100733
private theorem h31_33 : Mixed 100704 100734 := mixed_join (b:=100733) h31_32 h32_33
private theorem h30_33 : Mixed 100703 100734 := mixed_join (b:=100704) h30_31 h31_33
private theorem h33_34 : Mixed 100734 100741 := g100733
private theorem h34_35 : Mixed 100741 100742 := r100741
private theorem h35_36 : Mixed 100742 100747 := g100741
private theorem h34_36 : Mixed 100741 100747 := mixed_join (b:=100742) h34_35 h35_36
private theorem h33_36 : Mixed 100734 100747 := mixed_join (b:=100741) h33_34 h34_36
private theorem h30_36 : Mixed 100703 100747 := mixed_join (b:=100734) h30_33 h33_36
private theorem h24_36 : Mixed 100673 100747 := mixed_join (b:=100703) h24_30 h30_36
private theorem h36_37 : Mixed 100747 100748 := r100747
private theorem h37_38 : Mixed 100748 100769 := g100747
private theorem h38_39 : Mixed 100769 100770 := r100769
private theorem h37_39 : Mixed 100748 100770 := mixed_join (b:=100769) h37_38 h38_39
private theorem h36_39 : Mixed 100747 100770 := mixed_join (b:=100748) h36_37 h37_39
private theorem h39_40 : Mixed 100770 100787 := g100769
private theorem h40_41 : Mixed 100787 100788 := r100787
private theorem h41_42 : Mixed 100788 100799 := g100787
private theorem h40_42 : Mixed 100787 100799 := mixed_join (b:=100788) h40_41 h41_42
private theorem h39_42 : Mixed 100770 100799 := mixed_join (b:=100787) h39_40 h40_42
private theorem h36_42 : Mixed 100747 100799 := mixed_join (b:=100770) h36_39 h39_42
private theorem h42_43 : Mixed 100799 100800 := r100799
private theorem h43_44 : Mixed 100800 100801 := g100799
private theorem h44_45 : Mixed 100801 100802 := r100801
private theorem h43_45 : Mixed 100800 100802 := mixed_join (b:=100801) h43_44 h44_45
private theorem h42_45 : Mixed 100799 100802 := mixed_join (b:=100800) h42_43 h43_45
private theorem h45_46 : Mixed 100802 100811 := g100801
private theorem h46_47 : Mixed 100811 100812 := r100811
private theorem h47_48 : Mixed 100812 100823 := g100811
private theorem h46_48 : Mixed 100811 100823 := mixed_join (b:=100812) h46_47 h47_48
private theorem h45_48 : Mixed 100802 100823 := mixed_join (b:=100811) h45_46 h46_48
private theorem h42_48 : Mixed 100799 100823 := mixed_join (b:=100802) h42_45 h45_48
private theorem h36_48 : Mixed 100747 100823 := mixed_join (b:=100799) h36_42 h42_48
private theorem h24_48 : Mixed 100673 100823 := mixed_join (b:=100747) h24_36 h36_48
private theorem h0_48 : Mixed 100519 100823 := mixed_join (b:=100673) h0_24 h24_48
private theorem h48_49 : Mixed 100823 100824 := r100823
private theorem h49_50 : Mixed 100824 100829 := g100823
private theorem h50_51 : Mixed 100829 100830 := r100829
private theorem h49_51 : Mixed 100824 100830 := mixed_join (b:=100829) h49_50 h50_51
private theorem h48_51 : Mixed 100823 100830 := mixed_join (b:=100824) h48_49 h49_51
private theorem h51_52 : Mixed 100830 100847 := g100829
private theorem h52_53 : Mixed 100847 100848 := r100847
private theorem h53_54 : Mixed 100848 100853 := g100847
private theorem h52_54 : Mixed 100847 100853 := mixed_join (b:=100848) h52_53 h53_54
private theorem h51_54 : Mixed 100830 100853 := mixed_join (b:=100847) h51_52 h52_54
private theorem h48_54 : Mixed 100823 100853 := mixed_join (b:=100830) h48_51 h51_54
private theorem h54_55 : Mixed 100853 100854 := r100853
private theorem h55_56 : Mixed 100854 100907 := g100853
private theorem h56_57 : Mixed 100907 100908 := r100907
private theorem h55_57 : Mixed 100854 100908 := mixed_join (b:=100907) h55_56 h56_57
private theorem h54_57 : Mixed 100853 100908 := mixed_join (b:=100854) h54_55 h55_57
private theorem h57_58 : Mixed 100908 100913 := g100907
private theorem h58_59 : Mixed 100913 100914 := r100913
private theorem h59_60 : Mixed 100914 100927 := g100913
private theorem h58_60 : Mixed 100913 100927 := mixed_join (b:=100914) h58_59 h59_60
private theorem h57_60 : Mixed 100908 100927 := mixed_join (b:=100913) h57_58 h58_60
private theorem h54_60 : Mixed 100853 100927 := mixed_join (b:=100908) h54_57 h57_60
private theorem h48_60 : Mixed 100823 100927 := mixed_join (b:=100853) h48_54 h54_60
private theorem h60_61 : Mixed 100927 100928 := r100927
private theorem h61_62 : Mixed 100928 100931 := g100927
private theorem h62_63 : Mixed 100931 100932 := r100931
private theorem h61_63 : Mixed 100928 100932 := mixed_join (b:=100931) h61_62 h62_63
private theorem h60_63 : Mixed 100927 100932 := mixed_join (b:=100928) h60_61 h61_63
private theorem h63_64 : Mixed 100932 100937 := g100931
private theorem h64_65 : Mixed 100937 100938 := r100937
private theorem h65_66 : Mixed 100938 100943 := g100937
private theorem h64_66 : Mixed 100937 100943 := mixed_join (b:=100938) h64_65 h65_66
private theorem h63_66 : Mixed 100932 100943 := mixed_join (b:=100937) h63_64 h64_66
private theorem h60_66 : Mixed 100927 100943 := mixed_join (b:=100932) h60_63 h63_66
private theorem h66_67 : Mixed 100943 100944 := r100943
private theorem h67_68 : Mixed 100944 100957 := g100943
private theorem h68_69 : Mixed 100957 100958 := r100957
private theorem h67_69 : Mixed 100944 100958 := mixed_join (b:=100957) h67_68 h68_69
private theorem h66_69 : Mixed 100943 100958 := mixed_join (b:=100944) h66_67 h67_69
private theorem h69_70 : Mixed 100958 100981 := g100957
private theorem h70_71 : Mixed 100981 100982 := r100981
private theorem h71_72 : Mixed 100982 100987 := g100981
private theorem h70_72 : Mixed 100981 100987 := mixed_join (b:=100982) h70_71 h71_72
private theorem h69_72 : Mixed 100958 100987 := mixed_join (b:=100981) h69_70 h70_72
private theorem h66_72 : Mixed 100943 100987 := mixed_join (b:=100958) h66_69 h69_72
private theorem h60_72 : Mixed 100927 100987 := mixed_join (b:=100943) h60_66 h66_72
private theorem h48_72 : Mixed 100823 100987 := mixed_join (b:=100927) h48_60 h60_72
private theorem h72_73 : Mixed 100987 100988 := r100987
private theorem h73_74 : Mixed 100988 100999 := g100987
private theorem h74_75 : Mixed 100999 101000 := r100999
private theorem h73_75 : Mixed 100988 101000 := mixed_join (b:=100999) h73_74 h74_75
private theorem h72_75 : Mixed 100987 101000 := mixed_join (b:=100988) h72_73 h73_75
private theorem h75_76 : Mixed 101000 101009 := g100999
private theorem h76_77 : Mixed 101009 101010 := r101009
private theorem h77_78 : Mixed 101010 101021 := g101009
private theorem h76_78 : Mixed 101009 101021 := mixed_join (b:=101010) h76_77 h77_78
private theorem h75_78 : Mixed 101000 101021 := mixed_join (b:=101009) h75_76 h76_78
private theorem h72_78 : Mixed 100987 101021 := mixed_join (b:=101000) h72_75 h75_78
private theorem h78_79 : Mixed 101021 101022 := r101021
private theorem h79_80 : Mixed 101022 101027 := g101021
private theorem h80_81 : Mixed 101027 101028 := r101027
private theorem h79_81 : Mixed 101022 101028 := mixed_join (b:=101027) h79_80 h80_81
private theorem h78_81 : Mixed 101021 101028 := mixed_join (b:=101022) h78_79 h79_81
private theorem h81_82 : Mixed 101028 101051 := g101027
private theorem h82_83 : Mixed 101051 101052 := r101051
private theorem h83_84 : Mixed 101052 101063 := g101051
private theorem h82_84 : Mixed 101051 101063 := mixed_join (b:=101052) h82_83 h83_84
private theorem h81_84 : Mixed 101028 101063 := mixed_join (b:=101051) h81_82 h82_84
private theorem h78_84 : Mixed 101021 101063 := mixed_join (b:=101028) h78_81 h81_84
private theorem h72_84 : Mixed 100987 101063 := mixed_join (b:=101021) h72_78 h78_84
private theorem h84_85 : Mixed 101063 101064 := r101063
private theorem h85_86 : Mixed 101064 101081 := g101063
private theorem h86_87 : Mixed 101081 101082 := r101081
private theorem h85_87 : Mixed 101064 101082 := mixed_join (b:=101081) h85_86 h86_87
private theorem h84_87 : Mixed 101063 101082 := mixed_join (b:=101064) h84_85 h85_87
private theorem h87_88 : Mixed 101082 101089 := g101081
private theorem h88_89 : Mixed 101089 101090 := r101089
private theorem h89_90 : Mixed 101090 101107 := g101089
private theorem h88_90 : Mixed 101089 101107 := mixed_join (b:=101090) h88_89 h89_90
private theorem h87_90 : Mixed 101082 101107 := mixed_join (b:=101089) h87_88 h88_90
private theorem h84_90 : Mixed 101063 101107 := mixed_join (b:=101082) h84_87 h87_90
private theorem h90_91 : Mixed 101107 101108 := r101107
private theorem h91_92 : Mixed 101108 101111 := g101107
private theorem h92_93 : Mixed 101111 101112 := r101111
private theorem h91_93 : Mixed 101108 101112 := mixed_join (b:=101111) h91_92 h92_93
private theorem h90_93 : Mixed 101107 101112 := mixed_join (b:=101108) h90_91 h91_93
private theorem h93_94 : Mixed 101112 101113 := g101111
private theorem h94_95 : Mixed 101113 101114 := r101113
private theorem h95_96 : Mixed 101114 101117 := g101113
private theorem h94_96 : Mixed 101113 101117 := mixed_join (b:=101114) h94_95 h95_96
private theorem h93_96 : Mixed 101112 101117 := mixed_join (b:=101113) h93_94 h94_96
private theorem h90_96 : Mixed 101107 101117 := mixed_join (b:=101112) h90_93 h93_96
private theorem h84_96 : Mixed 101063 101117 := mixed_join (b:=101107) h84_90 h90_96
private theorem h72_96 : Mixed 100987 101117 := mixed_join (b:=101063) h72_84 h84_96
private theorem h48_96 : Mixed 100823 101117 := mixed_join (b:=100987) h48_72 h72_96
private theorem h0_96 : Mixed 100519 101117 := mixed_join (b:=100823) h0_48 h48_96
public theorem rows : Mixed 100519 101117 := h0_96
end ButheNumeric.Rect.RectGroup203
