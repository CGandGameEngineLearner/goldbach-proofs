module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup176
private theorem s85751x0_1 : Sum (candidate 85751) 1 140 (-482) := checked (by decide +kernel)
private theorem p85751x0_1 : Sum (page 85751) 0 32 10744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85751x1_2 : Sum (page 85751) 32 32 (-8635) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85751x2_3 : Sum (page 85751) 64 17 (-8626) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85751x1_3 : Sum (page 85751) 32 49 (-17261) := join (a:=32) (n:=32) (m:=17) (z:=(-8635)) (w:=(-8626)) p85751x1_2 p85751x2_3
private theorem p85751x0_3 : Sum (page 85751) 0 81 (-6517) := join (a:=0) (n:=32) (m:=49) (z:=10744) (w:=(-17261)) p85751x0_1 p85751x1_3
private theorem r85751 : Mixed 85751 85752 := rect_one (certify (K:=140) (blocks:=81) (s:=(-482)) (t:=(-6517)) (by decide +kernel) s85751x0_1 p85751x0_3 (by decide +kernel))
private theorem g85751 : Mixed 85752 85781 := from_sparse (skip_interval (n:=29) (w:=0x4798083e100c8080604038098e08018080a044580813005f8080e04018083a08) (by decide +kernel))
private theorem s85781x0_1 : Sum (candidate 85781) 1 140 (-471) := checked (by decide +kernel)
private theorem p85781x0_1 : Sum (page 85781) 0 32 10684 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85781x1_2 : Sum (page 85781) 32 32 (-8608) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85781x2_3 : Sum (page 85781) 64 17 (-8604) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85781x1_3 : Sum (page 85781) 32 49 (-17212) := join (a:=32) (n:=32) (m:=17) (z:=(-8608)) (w:=(-8604)) p85781x1_2 p85781x2_3
private theorem p85781x0_3 : Sum (page 85781) 0 81 (-6528) := join (a:=0) (n:=32) (m:=49) (z:=10684) (w:=(-17212)) p85781x0_1 p85781x1_3
private theorem r85781 : Mixed 85781 85782 := rect_one (certify (K:=140) (blocks:=81) (s:=(-471)) (t:=(-6528)) (by decide +kernel) s85781x0_1 p85781x0_3 (by decide +kernel))
private theorem g85781 : Mixed 85782 85793 := from_sparse (skip_interval (n:=11) (w:=0x8006023c8101a0201820da02) (by decide +kernel))
private theorem s85793x0_1 : Sum (candidate 85793) 1 140 (-442) := checked (by decide +kernel)
private theorem p85793x0_1 : Sum (page 85793) 0 32 10698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85793x1_2 : Sum (page 85793) 32 32 (-8640) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85793x2_3 : Sum (page 85793) 64 17 (-8615) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85793x1_3 : Sum (page 85793) 32 49 (-17255) := join (a:=32) (n:=32) (m:=17) (z:=(-8640)) (w:=(-8615)) p85793x1_2 p85793x2_3
private theorem p85793x0_3 : Sum (page 85793) 0 81 (-6557) := join (a:=0) (n:=32) (m:=49) (z:=10698) (w:=(-17255)) p85793x0_1 p85793x1_3
private theorem r85793 : Mixed 85793 85794 := rect_one (certify (K:=140) (blocks:=81) (s:=(-442)) (t:=(-6557)) (by decide +kernel) s85793x0_1 p85793x0_3 (by decide +kernel))
private theorem g85793 : Mixed 85794 85817 := from_sparse (skip_interval (n:=23) (w:=0x201202038101602018406a02028100602778206202048100a02) (by decide +kernel))
private theorem s85817x0_1 : Sum (candidate 85817) 1 142 (-485) := checked (by decide +kernel)
private theorem p85817x0_1 : Sum (page 85817) 0 32 10707 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85817x1_2 : Sum (page 85817) 32 32 (-8699) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85817x2_3 : Sum (page 85817) 64 16 (-4504) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85817x1_3 : Sum (page 85817) 32 48 (-13203) := join (a:=32) (n:=32) (m:=16) (z:=(-8699)) (w:=(-4504)) p85817x1_2 p85817x2_3
private theorem p85817x0_3 : Sum (page 85817) 0 80 (-2496) := join (a:=0) (n:=32) (m:=48) (z:=10707) (w:=(-13203)) p85817x0_1 p85817x1_3
private theorem r85817 : Mixed 85817 85818 := rect_one (certify (K:=142) (blocks:=80) (s:=(-485)) (t:=(-2496)) (by decide +kernel) s85817x0_1 p85817x0_3 (by decide +kernel))
private theorem g85817 : Mixed 85818 85819 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s85819x0_1 : Sum (candidate 85819) 1 142 (-473) := checked (by decide +kernel)
private theorem p85819x0_1 : Sum (page 85819) 0 32 10720 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85819x1_2 : Sum (page 85819) 32 32 (-8717) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85819x2_3 : Sum (page 85819) 64 16 (-4511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85819x1_3 : Sum (page 85819) 32 48 (-13228) := join (a:=32) (n:=32) (m:=16) (z:=(-8717)) (w:=(-4511)) p85819x1_2 p85819x2_3
private theorem p85819x0_3 : Sum (page 85819) 0 80 (-2508) := join (a:=0) (n:=32) (m:=48) (z:=10720) (w:=(-13228)) p85819x0_1 p85819x1_3
private theorem r85819 : Mixed 85819 85820 := rect_one (certify (K:=142) (blocks:=80) (s:=(-473)) (t:=(-2508)) (by decide +kernel) s85819x0_1 p85819x0_3 (by decide +kernel))
private theorem g85819 : Mixed 85820 85829 := from_sparse (skip_interval (n:=9) (w:=0x4018083240098080604) (by decide +kernel))
private theorem s85829x0_1 : Sum (candidate 85829) 1 142 (-421) := checked (by decide +kernel)
private theorem p85829x0_1 : Sum (page 85829) 0 32 10677 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85829x1_2 : Sum (page 85829) 32 32 (-8715) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85829x2_3 : Sum (page 85829) 64 16 (-4522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85829x1_3 : Sum (page 85829) 32 48 (-13237) := join (a:=32) (n:=32) (m:=16) (z:=(-8715)) (w:=(-4522)) p85829x1_2 p85829x2_3
private theorem p85829x0_3 : Sum (page 85829) 0 80 (-2560) := join (a:=0) (n:=32) (m:=48) (z:=10677) (w:=(-13237)) p85829x0_1 p85829x1_3
private theorem r85829 : Mixed 85829 85830 := rect_one (certify (K:=142) (blocks:=80) (s:=(-421)) (t:=(-2560)) (by decide +kernel) s85829x0_1 p85829x0_3 (by decide +kernel))
private theorem g85829 : Mixed 85830 85831 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s85831x0_1 : Sum (candidate 85831) 1 142 (-416) := checked (by decide +kernel)
private theorem p85831x0_1 : Sum (page 85831) 0 32 10685 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85831x1_2 : Sum (page 85831) 32 32 (-8731) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85831x2_3 : Sum (page 85831) 64 16 (-4519) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85831x1_3 : Sum (page 85831) 32 48 (-13250) := join (a:=32) (n:=32) (m:=16) (z:=(-8731)) (w:=(-4519)) p85831x1_2 p85831x2_3
private theorem p85831x0_3 : Sum (page 85831) 0 80 (-2565) := join (a:=0) (n:=32) (m:=48) (z:=10685) (w:=(-13250)) p85831x0_1 p85831x1_3
private theorem r85831 : Mixed 85831 85832 := rect_one (certify (K:=142) (blocks:=80) (s:=(-416)) (t:=(-2565)) (by decide +kernel) s85831x0_1 p85831x0_3 (by decide +kernel))
private theorem g85831 : Mixed 85832 85837 := from_sparse (skip_interval (n:=5) (w:=0x4028083608) (by decide +kernel))
private theorem s85837x0_1 : Sum (candidate 85837) 1 142 (-414) := checked (by decide +kernel)
private theorem p85837x0_1 : Sum (page 85837) 0 32 10685 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85837x1_2 : Sum (page 85837) 32 32 (-8752) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85837x2_3 : Sum (page 85837) 64 16 (-4500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85837x1_3 : Sum (page 85837) 32 48 (-13252) := join (a:=32) (n:=32) (m:=16) (z:=(-8752)) (w:=(-4500)) p85837x1_2 p85837x2_3
private theorem p85837x0_3 : Sum (page 85837) 0 80 (-2567) := join (a:=0) (n:=32) (m:=48) (z:=10685) (w:=(-13252)) p85837x0_1 p85837x1_3
private theorem r85837 : Mixed 85837 85838 := rect_one (certify (K:=142) (blocks:=80) (s:=(-414)) (t:=(-2567)) (by decide +kernel) s85837x0_1 p85837x0_3 (by decide +kernel))
private theorem g85837 : Mixed 85838 85843 := from_sparse (skip_interval (n:=5) (w:=0x2038400602) (by decide +kernel))
private theorem s85843x0_1 : Sum (candidate 85843) 1 142 (-425) := checked (by decide +kernel)
private theorem p85843x0_1 : Sum (page 85843) 0 32 10690 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85843x1_2 : Sum (page 85843) 32 32 (-8735) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85843x2_3 : Sum (page 85843) 64 16 (-4511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85843x1_3 : Sum (page 85843) 32 48 (-13246) := join (a:=32) (n:=32) (m:=16) (z:=(-8735)) (w:=(-4511)) p85843x1_2 p85843x2_3
private theorem p85843x0_3 : Sum (page 85843) 0 80 (-2556) := join (a:=0) (n:=32) (m:=48) (z:=10690) (w:=(-13246)) p85843x0_1 p85843x1_3
private theorem r85843 : Mixed 85843 85844 := rect_one (certify (K:=142) (blocks:=80) (s:=(-425)) (t:=(-2556)) (by decide +kernel) s85843x0_1 p85843x0_3 (by decide +kernel))
private theorem g85843 : Mixed 85844 85847 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s85847x0_1 : Sum (candidate 85847) 1 142 (-442) := checked (by decide +kernel)
private theorem p85847x0_1 : Sum (page 85847) 0 32 10720 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85847x1_2 : Sum (page 85847) 32 32 (-8751) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85847x2_3 : Sum (page 85847) 64 16 (-4508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85847x1_3 : Sum (page 85847) 32 48 (-13259) := join (a:=32) (n:=32) (m:=16) (z:=(-8751)) (w:=(-4508)) p85847x1_2 p85847x2_3
private theorem p85847x0_3 : Sum (page 85847) 0 80 (-2539) := join (a:=0) (n:=32) (m:=48) (z:=10720) (w:=(-13259)) p85847x0_1 p85847x1_3
private theorem r85847 : Mixed 85847 85848 := rect_one (certify (K:=142) (blocks:=80) (s:=(-442)) (t:=(-2539)) (by decide +kernel) s85847x0_1 p85847x0_3 (by decide +kernel))
private theorem g85847 : Mixed 85848 85849 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s85849x0_1 : Sum (candidate 85849) 1 142 (-448) := checked (by decide +kernel)
private theorem p85849x0_1 : Sum (page 85849) 0 32 10718 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85849x1_2 : Sum (page 85849) 32 32 (-8732) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85849x2_3 : Sum (page 85849) 64 16 (-4519) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85849x1_3 : Sum (page 85849) 32 48 (-13251) := join (a:=32) (n:=32) (m:=16) (z:=(-8732)) (w:=(-4519)) p85849x1_2 p85849x2_3
private theorem p85849x0_3 : Sum (page 85849) 0 80 (-2533) := join (a:=0) (n:=32) (m:=48) (z:=10718) (w:=(-13251)) p85849x0_1 p85849x1_3
private theorem r85849 : Mixed 85849 85850 := rect_one (certify (K:=142) (blocks:=80) (s:=(-448)) (t:=(-2533)) (by decide +kernel) s85849x0_1 p85849x0_3 (by decide +kernel))
private theorem g85849 : Mixed 85850 85853 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s85853x0_1 : Sum (candidate 85853) 1 142 (-442) := checked (by decide +kernel)
private theorem p85853x0_1 : Sum (page 85853) 0 32 10717 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85853x1_2 : Sum (page 85853) 32 32 (-8734) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85853x2_3 : Sum (page 85853) 64 16 (-4522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85853x1_3 : Sum (page 85853) 32 48 (-13256) := join (a:=32) (n:=32) (m:=16) (z:=(-8734)) (w:=(-4522)) p85853x1_2 p85853x2_3
private theorem p85853x0_3 : Sum (page 85853) 0 80 (-2539) := join (a:=0) (n:=32) (m:=48) (z:=10717) (w:=(-13256)) p85853x0_1 p85853x1_3
private theorem r85853 : Mixed 85853 85854 := rect_one (certify (K:=142) (blocks:=80) (s:=(-442)) (t:=(-2539)) (by decide +kernel) s85853x0_1 p85853x0_3 (by decide +kernel))
private theorem g85853 : Mixed 85854 85889 := from_sparse (skip_interval (n:=35) (w:=0x2003602028100e02018213a02058100602278405602048102202028200602098102e02018800a02) (by decide +kernel))
private theorem s85889x0_1 : Sum (candidate 85889) 1 142 (-481) := checked (by decide +kernel)
private theorem p85889x0_1 : Sum (page 85889) 0 32 10736 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85889x1_2 : Sum (page 85889) 32 32 (-8706) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85889x2_3 : Sum (page 85889) 64 16 (-4530) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85889x1_3 : Sum (page 85889) 32 48 (-13236) := join (a:=32) (n:=32) (m:=16) (z:=(-8706)) (w:=(-4530)) p85889x1_2 p85889x2_3
private theorem p85889x0_3 : Sum (page 85889) 0 80 (-2500) := join (a:=0) (n:=32) (m:=48) (z:=10736) (w:=(-13236)) p85889x0_1 p85889x1_3
private theorem r85889 : Mixed 85889 85890 := rect_one (certify (K:=142) (blocks:=80) (s:=(-481)) (t:=(-2500)) (by decide +kernel) s85889x0_1 p85889x0_3 (by decide +kernel))
private theorem g85889 : Mixed 85890 85903 := from_sparse (skip_interval (n:=13) (w:=0x2088100602188200a02018101a02) (by decide +kernel))
private theorem s85903x0_1 : Sum (candidate 85903) 1 142 (-489) := checked (by decide +kernel)
private theorem p85903x0_1 : Sum (page 85903) 0 32 10719 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85903x1_2 : Sum (page 85903) 32 32 (-8682) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85903x2_3 : Sum (page 85903) 64 16 (-4529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85903x1_3 : Sum (page 85903) 32 48 (-13211) := join (a:=32) (n:=32) (m:=16) (z:=(-8682)) (w:=(-4529)) p85903x1_2 p85903x2_3
private theorem p85903x0_3 : Sum (page 85903) 0 80 (-2492) := join (a:=0) (n:=32) (m:=48) (z:=10719) (w:=(-13211)) p85903x0_1 p85903x1_3
private theorem r85903 : Mixed 85903 85904 := rect_one (certify (K:=142) (blocks:=80) (s:=(-489)) (t:=(-2492)) (by decide +kernel) s85903x0_1 p85903x0_3 (by decide +kernel))
private theorem g85903 : Mixed 85904 85909 := from_sparse (skip_interval (n:=5) (w:=0x4878081210) (by decide +kernel))
private theorem s85909x0_1 : Sum (candidate 85909) 1 142 (-489) := checked (by decide +kernel)
private theorem p85909x0_1 : Sum (page 85909) 0 32 10734 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85909x1_2 : Sum (page 85909) 32 32 (-8705) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85909x2_3 : Sum (page 85909) 64 16 (-4521) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85909x1_3 : Sum (page 85909) 32 48 (-13226) := join (a:=32) (n:=32) (m:=16) (z:=(-8705)) (w:=(-4521)) p85909x1_2 p85909x2_3
private theorem p85909x0_3 : Sum (page 85909) 0 80 (-2492) := join (a:=0) (n:=32) (m:=48) (z:=10734) (w:=(-13226)) p85909x0_1 p85909x1_3
private theorem r85909 : Mixed 85909 85910 := rect_one (certify (K:=142) (blocks:=80) (s:=(-489)) (t:=(-2492)) (by decide +kernel) s85909x0_1 p85909x0_3 (by decide +kernel))
private theorem g85909 : Mixed 85910 85931 := from_sparse (skip_interval (n:=21) (w:=0x2018203a020c8101202058812e02018100a021a8200602) (by decide +kernel))
private theorem s85931x0_1 : Sum (candidate 85931) 1 142 (-473) := checked (by decide +kernel)
private theorem p85931x0_1 : Sum (page 85931) 0 32 10739 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85931x1_2 : Sum (page 85931) 32 32 (-8701) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85931x2_3 : Sum (page 85931) 64 16 (-4546) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85931x1_3 : Sum (page 85931) 32 48 (-13247) := join (a:=32) (n:=32) (m:=16) (z:=(-8701)) (w:=(-4546)) p85931x1_2 p85931x2_3
private theorem p85931x0_3 : Sum (page 85931) 0 80 (-2508) := join (a:=0) (n:=32) (m:=48) (z:=10739) (w:=(-13247)) p85931x0_1 p85931x1_3
private theorem r85931 : Mixed 85931 85932 := rect_one (certify (K:=142) (blocks:=80) (s:=(-473)) (t:=(-2508)) (by decide +kernel) s85931x0_1 p85931x0_3 (by decide +kernel))
private theorem g85931 : Mixed 85932 85933 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s85933x0_1 : Sum (candidate 85933) 1 142 (-470) := checked (by decide +kernel)
private theorem p85933x0_1 : Sum (page 85933) 0 32 10737 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85933x1_2 : Sum (page 85933) 32 32 (-8695) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85933x2_3 : Sum (page 85933) 64 16 (-4553) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85933x1_3 : Sum (page 85933) 32 48 (-13248) := join (a:=32) (n:=32) (m:=16) (z:=(-8695)) (w:=(-4553)) p85933x1_2 p85933x2_3
private theorem p85933x0_3 : Sum (page 85933) 0 80 (-2511) := join (a:=0) (n:=32) (m:=48) (z:=10737) (w:=(-13248)) p85933x0_1 p85933x1_3
private theorem r85933 : Mixed 85933 85934 := rect_one (certify (K:=142) (blocks:=80) (s:=(-470)) (t:=(-2511)) (by decide +kernel) s85933x0_1 p85933x0_3 (by decide +kernel))
private theorem g85933 : Mixed 85934 85991 := from_sparse (skip_interval (n:=57) (w:=0x201810160202880060203810fe020482032024a8100602068400e02018103e02218201202158100a02019002e021e8100602028201602288100e02098400602) (by decide +kernel))
private theorem s85991x0_1 : Sum (candidate 85991) 1 141 (-607) := checked (by decide +kernel)
private theorem p85991x0_1 : Sum (page 85991) 0 32 10704 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85991x1_2 : Sum (page 85991) 32 32 (-8578) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85991x2_3 : Sum (page 85991) 64 16 (-4479) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85991x1_3 : Sum (page 85991) 32 48 (-13057) := join (a:=32) (n:=32) (m:=16) (z:=(-8578)) (w:=(-4479)) p85991x1_2 p85991x2_3
private theorem p85991x0_3 : Sum (page 85991) 0 80 (-2353) := join (a:=0) (n:=32) (m:=48) (z:=10704) (w:=(-13057)) p85991x0_1 p85991x1_3
private theorem r85991 : Mixed 85991 85992 := rect_one (certify (K:=141) (blocks:=80) (s:=(-607)) (t:=(-2353)) (by decide +kernel) s85991x0_1 p85991x0_3 (by decide +kernel))
private theorem g85991 : Mixed 85992 85999 := from_sparse (skip_interval (n:=7) (w:=0x82e040d808e208) (by decide +kernel))
private theorem s85999x0_1 : Sum (candidate 85999) 1 141 (-641) := checked (by decide +kernel)
private theorem p85999x0_1 : Sum (page 85999) 0 32 10699 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85999x1_2 : Sum (page 85999) 32 32 (-8558) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85999x2_3 : Sum (page 85999) 64 16 (-4460) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85999x1_3 : Sum (page 85999) 32 48 (-13018) := join (a:=32) (n:=32) (m:=16) (z:=(-8558)) (w:=(-4460)) p85999x1_2 p85999x2_3
private theorem p85999x0_3 : Sum (page 85999) 0 80 (-2319) := join (a:=0) (n:=32) (m:=48) (z:=10699) (w:=(-13018)) p85999x0_1 p85999x1_3
private theorem r85999 : Mixed 85999 86000 := rect_one (certify (K:=141) (blocks:=80) (s:=(-641)) (t:=(-2319)) (by decide +kernel) s85999x0_1 p85999x0_3 (by decide +kernel))
private theorem g85999 : Mixed 86000 86011 := from_sparse (skip_interval (n:=11) (w:=0x80e08018080a04088080610) (by decide +kernel))
private theorem s86011x0_1 : Sum (candidate 86011) 1 141 (-646) := checked (by decide +kernel)
private theorem p86011x0_1 : Sum (page 86011) 0 32 10696 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86011x1_2 : Sum (page 86011) 32 32 (-8548) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86011x2_3 : Sum (page 86011) 64 16 (-4462) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86011x1_3 : Sum (page 86011) 32 48 (-13010) := join (a:=32) (n:=32) (m:=16) (z:=(-8548)) (w:=(-4462)) p86011x1_2 p86011x2_3
private theorem p86011x0_3 : Sum (page 86011) 0 80 (-2314) := join (a:=0) (n:=32) (m:=48) (z:=10696) (w:=(-13010)) p86011x0_1 p86011x1_3
private theorem r86011 : Mixed 86011 86012 := rect_one (certify (K:=141) (blocks:=80) (s:=(-646)) (t:=(-2314)) (by decide +kernel) s86011x0_1 p86011x0_3 (by decide +kernel))
private theorem g86011 : Mixed 86012 86017 := from_sparse (skip_interval (n:=5) (w:=0x15028081204) (by decide +kernel))
private theorem s86017x0_1 : Sum (candidate 86017) 1 141 (-690) := checked (by decide +kernel)
private theorem p86017x0_1 : Sum (page 86017) 0 32 10708 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86017x1_2 : Sum (page 86017) 32 32 (-8532) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86017x2_3 : Sum (page 86017) 64 16 (-4446) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86017x1_3 : Sum (page 86017) 32 48 (-12978) := join (a:=32) (n:=32) (m:=16) (z:=(-8532)) (w:=(-4446)) p86017x1_2 p86017x2_3
private theorem p86017x0_3 : Sum (page 86017) 0 80 (-2270) := join (a:=0) (n:=32) (m:=48) (z:=10708) (w:=(-12978)) p86017x0_1 p86017x1_3
private theorem r86017 : Mixed 86017 86018 := rect_one (certify (K:=141) (blocks:=80) (s:=(-690)) (t:=(-2270)) (by decide +kernel) s86017x0_1 p86017x0_3 (by decide +kernel))
private theorem g86017 : Mixed 86018 86027 := from_sparse (skip_interval (n:=9) (w:=0x2018200e02548100602) (by decide +kernel))
private theorem s86027x0_1 : Sum (candidate 86027) 1 141 (-680) := checked (by decide +kernel)
private theorem p86027x0_1 : Sum (page 86027) 0 32 10665 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86027x1_2 : Sum (page 86027) 32 32 (-8517) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86027x2_3 : Sum (page 86027) 64 16 (-4428) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86027x1_3 : Sum (page 86027) 32 48 (-12945) := join (a:=32) (n:=32) (m:=16) (z:=(-8517)) (w:=(-4428)) p86027x1_2 p86027x2_3
private theorem p86027x0_3 : Sum (page 86027) 0 80 (-2280) := join (a:=0) (n:=32) (m:=48) (z:=10665) (w:=(-12945)) p86027x0_1 p86027x1_3
private theorem r86027 : Mixed 86027 86028 := rect_one (certify (K:=141) (blocks:=80) (s:=(-680)) (t:=(-2280)) (by decide +kernel) s86027x0_1 p86027x0_3 (by decide +kernel))
private theorem g86027 : Mixed 86028 86029 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s86029x0_1 : Sum (candidate 86029) 1 141 (-686) := checked (by decide +kernel)
private theorem p86029x0_1 : Sum (page 86029) 0 32 10673 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86029x1_2 : Sum (page 86029) 32 32 (-8520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86029x2_3 : Sum (page 86029) 64 16 (-4427) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86029x1_3 : Sum (page 86029) 32 48 (-12947) := join (a:=32) (n:=32) (m:=16) (z:=(-8520)) (w:=(-4427)) p86029x1_2 p86029x2_3
private theorem p86029x0_3 : Sum (page 86029) 0 80 (-2274) := join (a:=0) (n:=32) (m:=48) (z:=10673) (w:=(-12947)) p86029x0_1 p86029x1_3
private theorem r86029 : Mixed 86029 86030 := rect_one (certify (K:=141) (blocks:=80) (s:=(-686)) (t:=(-2274)) (by decide +kernel) s86029x0_1 p86029x0_3 (by decide +kernel))
private theorem g86029 : Mixed 86030 86069 := from_sparse (skip_interval (n:=39) (w:=0x10120202840b202018105202178200602058100e020d8801a0202810060245820c202018100a02718401202) (by decide +kernel))
private theorem s86069x0_1 : Sum (candidate 86069) 1 141 (-690) := checked (by decide +kernel)
private theorem p86069x0_1 : Sum (page 86069) 0 32 10684 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86069x1_2 : Sum (page 86069) 32 32 (-8516) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86069x2_3 : Sum (page 86069) 64 16 (-4438) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86069x1_3 : Sum (page 86069) 32 48 (-12954) := join (a:=32) (n:=32) (m:=16) (z:=(-8516)) (w:=(-4438)) p86069x1_2 p86069x2_3
private theorem p86069x0_3 : Sum (page 86069) 0 80 (-2270) := join (a:=0) (n:=32) (m:=48) (z:=10684) (w:=(-12954)) p86069x0_1 p86069x1_3
private theorem r86069 : Mixed 86069 86070 := rect_one (certify (K:=141) (blocks:=80) (s:=(-690)) (t:=(-2270)) (by decide +kernel) s86069x0_1 p86069x0_3 (by decide +kernel))
private theorem g86069 : Mixed 86070 86077 := from_sparse (skip_interval (n:=7) (w:=0x103202018202202) (by decide +kernel))
private theorem s86077x0_1 : Sum (candidate 86077) 1 141 (-687) := checked (by decide +kernel)
private theorem p86077x0_1 : Sum (page 86077) 0 32 10694 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86077x1_2 : Sum (page 86077) 32 32 (-8527) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86077x2_3 : Sum (page 86077) 64 16 (-4440) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86077x1_3 : Sum (page 86077) 32 48 (-12967) := join (a:=32) (n:=32) (m:=16) (z:=(-8527)) (w:=(-4440)) p86077x1_2 p86077x2_3
private theorem p86077x0_3 : Sum (page 86077) 0 80 (-2273) := join (a:=0) (n:=32) (m:=48) (z:=10694) (w:=(-12967)) p86077x0_1 p86077x1_3
private theorem r86077 : Mixed 86077 86078 := rect_one (certify (K:=141) (blocks:=80) (s:=(-687)) (t:=(-2273)) (by decide +kernel) s86077x0_1 p86077x0_3 (by decide +kernel))
private theorem g86077 : Mixed 86078 86083 := from_sparse (skip_interval (n:=5) (w:=0x21d9000602) (by decide +kernel))
private theorem s86083x0_1 : Sum (candidate 86083) 1 141 (-654) := checked (by decide +kernel)
private theorem p86083x0_1 : Sum (page 86083) 0 32 10693 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86083x1_2 : Sum (page 86083) 32 32 (-8540) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86083x2_3 : Sum (page 86083) 64 16 (-4459) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86083x1_3 : Sum (page 86083) 32 48 (-12999) := join (a:=32) (n:=32) (m:=16) (z:=(-8540)) (w:=(-4459)) p86083x1_2 p86083x2_3
private theorem p86083x0_3 : Sum (page 86083) 0 80 (-2306) := join (a:=0) (n:=32) (m:=48) (z:=10693) (w:=(-12999)) p86083x0_1 p86083x1_3
private theorem r86083 : Mixed 86083 86084 := rect_one (certify (K:=141) (blocks:=80) (s:=(-654)) (t:=(-2306)) (by decide +kernel) s86083x0_1 p86083x0_3 (by decide +kernel))
private theorem g86083 : Mixed 86084 86111 := from_sparse (skip_interval (n:=27) (w:=0x80604038080a08288083a0406808061002809f6040180826080f8081204) (by decide +kernel))
private theorem s86111x0_1 : Sum (candidate 86111) 1 141 (-604) := checked (by decide +kernel)
private theorem p86111x0_1 : Sum (page 86111) 0 32 10701 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86111x1_2 : Sum (page 86111) 32 32 (-8592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86111x2_3 : Sum (page 86111) 64 16 (-4465) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86111x1_3 : Sum (page 86111) 32 48 (-13057) := join (a:=32) (n:=32) (m:=16) (z:=(-8592)) (w:=(-4465)) p86111x1_2 p86111x2_3
private theorem p86111x0_3 : Sum (page 86111) 0 80 (-2356) := join (a:=0) (n:=32) (m:=48) (z:=10701) (w:=(-13057)) p86111x0_1 p86111x1_3
private theorem r86111 : Mixed 86111 86112 := rect_one (certify (K:=141) (blocks:=80) (s:=(-604)) (t:=(-2356)) (by decide +kernel) s86111x0_1 p86111x0_3 (by decide +kernel))
private theorem g86111 : Mixed 86112 86113 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s86113x0_1 : Sum (candidate 86113) 1 141 (-597) := checked (by decide +kernel)
private theorem p86113x0_1 : Sum (page 86113) 0 32 10725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86113x1_2 : Sum (page 86113) 32 32 (-8623) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86113x2_3 : Sum (page 86113) 64 16 (-4465) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86113x1_3 : Sum (page 86113) 32 48 (-13088) := join (a:=32) (n:=32) (m:=16) (z:=(-8623)) (w:=(-4465)) p86113x1_2 p86113x2_3
private theorem p86113x0_3 : Sum (page 86113) 0 80 (-2363) := join (a:=0) (n:=32) (m:=48) (z:=10725) (w:=(-13088)) p86113x0_1 p86113x1_3
private theorem r86113 : Mixed 86113 86114 := rect_one (certify (K:=141) (blocks:=80) (s:=(-597)) (t:=(-2363)) (by decide +kernel) s86113x0_1 p86113x0_3 (by decide +kernel))
private theorem g86113 : Mixed 86114 86117 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s86117x0_1 : Sum (candidate 86117) 1 141 (-593) := checked (by decide +kernel)
private theorem p86117x0_1 : Sum (page 86117) 0 32 10718 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86117x1_2 : Sum (page 86117) 32 32 (-8609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86117x2_3 : Sum (page 86117) 64 16 (-4476) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86117x1_3 : Sum (page 86117) 32 48 (-13085) := join (a:=32) (n:=32) (m:=16) (z:=(-8609)) (w:=(-4476)) p86117x1_2 p86117x2_3
private theorem p86117x0_3 : Sum (page 86117) 0 80 (-2367) := join (a:=0) (n:=32) (m:=48) (z:=10718) (w:=(-13085)) p86117x0_1 p86117x1_3
private theorem r86117 : Mixed 86117 86118 := rect_one (certify (K:=141) (blocks:=80) (s:=(-593)) (t:=(-2367)) (by decide +kernel) s86117x0_1 p86117x0_3 (by decide +kernel))
private theorem g86117 : Mixed 86118 86131 := from_sparse (skip_interval (n:=13) (w:=0x21584006023e8108e02048201602) (by decide +kernel))
private theorem s86131x0_1 : Sum (candidate 86131) 1 141 (-552) := checked (by decide +kernel)
private theorem p86131x0_1 : Sum (page 86131) 0 32 10695 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86131x1_2 : Sum (page 86131) 32 32 (-8609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86131x2_3 : Sum (page 86131) 64 16 (-4494) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86131x1_3 : Sum (page 86131) 32 48 (-13103) := join (a:=32) (n:=32) (m:=16) (z:=(-8609)) (w:=(-4494)) p86131x1_2 p86131x2_3
private theorem p86131x0_3 : Sum (page 86131) 0 80 (-2408) := join (a:=0) (n:=32) (m:=48) (z:=10695) (w:=(-13103)) p86131x0_1 p86131x1_3
private theorem r86131 : Mixed 86131 86132 := rect_one (certify (K:=141) (blocks:=80) (s:=(-552)) (t:=(-2408)) (by decide +kernel) s86131x0_1 p86131x0_3 (by decide +kernel))
private theorem g86131 : Mixed 86132 86137 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s86137x0_1 : Sum (candidate 86137) 1 141 (-553) := checked (by decide +kernel)
private theorem p86137x0_1 : Sum (page 86137) 0 32 10681 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86137x1_2 : Sum (page 86137) 32 32 (-8601) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86137x2_3 : Sum (page 86137) 64 16 (-4487) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86137x1_3 : Sum (page 86137) 32 48 (-13088) := join (a:=32) (n:=32) (m:=16) (z:=(-8601)) (w:=(-4487)) p86137x1_2 p86137x2_3
private theorem p86137x0_3 : Sum (page 86137) 0 80 (-2407) := join (a:=0) (n:=32) (m:=48) (z:=10681) (w:=(-13088)) p86137x0_1 p86137x1_3
private theorem r86137 : Mixed 86137 86138 := rect_one (certify (K:=141) (blocks:=80) (s:=(-553)) (t:=(-2407)) (by decide +kernel) s86137x0_1 p86137x0_3 (by decide +kernel))
private theorem g86137 : Mixed 86138 86143 := from_sparse (skip_interval (n:=5) (w:=0x2058101202) (by decide +kernel))
private theorem s86143x0_1 : Sum (candidate 86143) 1 141 (-547) := checked (by decide +kernel)
private theorem p86143x0_1 : Sum (page 86143) 0 32 10700 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86143x1_2 : Sum (page 86143) 32 32 (-8622) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86143x2_3 : Sum (page 86143) 64 16 (-4491) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86143x1_3 : Sum (page 86143) 32 48 (-13113) := join (a:=32) (n:=32) (m:=16) (z:=(-8622)) (w:=(-4491)) p86143x1_2 p86143x2_3
private theorem p86143x0_3 : Sum (page 86143) 0 80 (-2413) := join (a:=0) (n:=32) (m:=48) (z:=10700) (w:=(-13113)) p86143x0_1 p86143x1_3
private theorem r86143 : Mixed 86143 86144 := rect_one (certify (K:=141) (blocks:=80) (s:=(-547)) (t:=(-2413)) (by decide +kernel) s86143x0_1 p86143x0_3 (by decide +kernel))
private theorem g86143 : Mixed 86144 86161 := from_sparse (skip_interval (n:=17) (w:=0x100e808360402808ca08018080e048a8080680) (by decide +kernel))
private theorem s86161x0_1 : Sum (candidate 86161) 1 141 (-509) := checked (by decide +kernel)
private theorem p86161x0_1 : Sum (page 86161) 0 32 10665 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86161x1_2 : Sum (page 86161) 32 32 (-8633) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86161x2_3 : Sum (page 86161) 64 16 (-4483) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86161x1_3 : Sum (page 86161) 32 48 (-13116) := join (a:=32) (n:=32) (m:=16) (z:=(-8633)) (w:=(-4483)) p86161x1_2 p86161x2_3
private theorem p86161x0_3 : Sum (page 86161) 0 80 (-2451) := join (a:=0) (n:=32) (m:=48) (z:=10665) (w:=(-13116)) p86161x0_1 p86161x1_3
private theorem r86161 : Mixed 86161 86162 := rect_one (certify (K:=141) (blocks:=80) (s:=(-509)) (t:=(-2451)) (by decide +kernel) s86161x0_1 p86161x0_3 (by decide +kernel))
private theorem g86161 : Mixed 86162 86171 := from_sparse (skip_interval (n:=9) (w:=0x2018218e02028100602) (by decide +kernel))
private theorem s86171x0_1 : Sum (candidate 86171) 1 141 (-484) := checked (by decide +kernel)
private theorem p86171x0_1 : Sum (page 86171) 0 32 10661 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86171x1_2 : Sum (page 86171) 32 32 (-8644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86171x2_3 : Sum (page 86171) 64 16 (-4493) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86171x1_3 : Sum (page 86171) 32 48 (-13137) := join (a:=32) (n:=32) (m:=16) (z:=(-8644)) (w:=(-4493)) p86171x1_2 p86171x2_3
private theorem p86171x0_3 : Sum (page 86171) 0 80 (-2476) := join (a:=0) (n:=32) (m:=48) (z:=10661) (w:=(-13137)) p86171x0_1 p86171x1_3
private theorem r86171 : Mixed 86171 86172 := rect_one (certify (K:=141) (blocks:=80) (s:=(-484)) (t:=(-2476)) (by decide +kernel) s86171x0_1 p86171x0_3 (by decide +kernel))
private theorem g86171 : Mixed 86172 86179 := from_sparse (skip_interval (n:=7) (w:=0x80e20048082204) (by decide +kernel))
private theorem s86179x0_1 : Sum (candidate 86179) 1 141 (-470) := checked (by decide +kernel)
private theorem p86179x0_1 : Sum (page 86179) 0 32 10669 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86179x1_2 : Sum (page 86179) 32 32 (-8649) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86179x2_3 : Sum (page 86179) 64 16 (-4510) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86179x1_3 : Sum (page 86179) 32 48 (-13159) := join (a:=32) (n:=32) (m:=16) (z:=(-8649)) (w:=(-4510)) p86179x1_2 p86179x2_3
private theorem p86179x0_3 : Sum (page 86179) 0 80 (-2490) := join (a:=0) (n:=32) (m:=48) (z:=10669) (w:=(-13159)) p86179x0_1 p86179x1_3
private theorem r86179 : Mixed 86179 86180 := rect_one (certify (K:=141) (blocks:=80) (s:=(-470)) (t:=(-2490)) (by decide +kernel) s86179x0_1 p86179x0_3 (by decide +kernel))
private theorem g86179 : Mixed 86180 86183 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s86183x0_1 : Sum (candidate 86183) 1 141 (-463) := checked (by decide +kernel)
private theorem p86183x0_1 : Sum (page 86183) 0 32 10662 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86183x1_2 : Sum (page 86183) 32 32 (-8662) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86183x2_3 : Sum (page 86183) 64 16 (-4497) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86183x1_3 : Sum (page 86183) 32 48 (-13159) := join (a:=32) (n:=32) (m:=16) (z:=(-8662)) (w:=(-4497)) p86183x1_2 p86183x2_3
private theorem p86183x0_3 : Sum (page 86183) 0 80 (-2497) := join (a:=0) (n:=32) (m:=48) (z:=10662) (w:=(-13159)) p86183x0_1 p86183x1_3
private theorem r86183 : Mixed 86183 86184 := rect_one (certify (K:=141) (blocks:=80) (s:=(-463)) (t:=(-2497)) (by decide +kernel) s86183x0_1 p86183x0_3 (by decide +kernel))
private theorem g86183 : Mixed 86184 86197 := from_sparse (skip_interval (n:=13) (w:=0x4028081210188089e04018080a08) (by decide +kernel))
private theorem s86197x0_1 : Sum (candidate 86197) 1 141 (-446) := checked (by decide +kernel)
private theorem p86197x0_1 : Sum (page 86197) 0 32 10702 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86197x1_2 : Sum (page 86197) 32 32 (-8706) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86197x2_3 : Sum (page 86197) 64 16 (-4510) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86197x1_3 : Sum (page 86197) 32 48 (-13216) := join (a:=32) (n:=32) (m:=16) (z:=(-8706)) (w:=(-4510)) p86197x1_2 p86197x2_3
private theorem p86197x0_3 : Sum (page 86197) 0 80 (-2514) := join (a:=0) (n:=32) (m:=48) (z:=10702) (w:=(-13216)) p86197x0_1 p86197x1_3
private theorem r86197 : Mixed 86197 86198 := rect_one (certify (K:=141) (blocks:=80) (s:=(-446)) (t:=(-2514)) (by decide +kernel) s86197x0_1 p86197x0_3 (by decide +kernel))
private theorem g86197 : Mixed 86198 86201 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s86201x0_1 : Sum (candidate 86201) 1 141 (-448) := checked (by decide +kernel)
private theorem p86201x0_1 : Sum (page 86201) 0 32 10682 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86201x1_2 : Sum (page 86201) 32 32 (-8674) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86201x2_3 : Sum (page 86201) 64 16 (-4520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86201x1_3 : Sum (page 86201) 32 48 (-13194) := join (a:=32) (n:=32) (m:=16) (z:=(-8674)) (w:=(-4520)) p86201x1_2 p86201x2_3
private theorem p86201x0_3 : Sum (page 86201) 0 80 (-2512) := join (a:=0) (n:=32) (m:=48) (z:=10682) (w:=(-13194)) p86201x0_1 p86201x1_3
private theorem r86201 : Mixed 86201 86202 := rect_one (certify (K:=141) (blocks:=80) (s:=(-448)) (t:=(-2512)) (by decide +kernel) s86201x0_1 p86201x0_3 (by decide +kernel))
private theorem g86201 : Mixed 86202 86209 := from_sparse (skip_interval (n:=7) (w:=0x1001602018101a02) (by decide +kernel))
private theorem s86209x0_1 : Sum (candidate 86209) 1 141 (-429) := checked (by decide +kernel)
private theorem p86209x0_1 : Sum (page 86209) 0 32 10704 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86209x1_2 : Sum (page 86209) 32 32 (-8689) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86209x2_3 : Sum (page 86209) 64 16 (-4546) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86209x1_3 : Sum (page 86209) 32 48 (-13235) := join (a:=32) (n:=32) (m:=16) (z:=(-8689)) (w:=(-4546)) p86209x1_2 p86209x2_3
private theorem p86209x0_3 : Sum (page 86209) 0 80 (-2531) := join (a:=0) (n:=32) (m:=48) (z:=10704) (w:=(-13235)) p86209x0_1 p86209x1_3
private theorem r86209 : Mixed 86209 86210 := rect_one (certify (K:=141) (blocks:=80) (s:=(-429)) (t:=(-2531)) (by decide +kernel) s86209x0_1 p86209x0_3 (by decide +kernel))
private theorem g86209 : Mixed 86210 86239 := from_sparse (skip_interval (n:=29) (w:=0x2298100602038206a020481146020c84006024b8100e02018200a02248103602) (by decide +kernel))
private theorem s86239x0_1 : Sum (candidate 86239) 1 141 (-427) := checked (by decide +kernel)
private theorem p86239x0_1 : Sum (page 86239) 0 32 10682 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86239x1_2 : Sum (page 86239) 32 32 (-8651) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86239x2_3 : Sum (page 86239) 64 16 (-4564) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86239x1_3 : Sum (page 86239) 32 48 (-13215) := join (a:=32) (n:=32) (m:=16) (z:=(-8651)) (w:=(-4564)) p86239x1_2 p86239x2_3
private theorem p86239x0_3 : Sum (page 86239) 0 80 (-2533) := join (a:=0) (n:=32) (m:=48) (z:=10682) (w:=(-13215)) p86239x0_1 p86239x1_3
private theorem r86239 : Mixed 86239 86240 := rect_one (certify (K:=141) (blocks:=80) (s:=(-427)) (t:=(-2533)) (by decide +kernel) s86239x0_1 p86239x0_3 (by decide +kernel))
private theorem g86239 : Mixed 86240 86243 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s86243x0_1 : Sum (candidate 86243) 1 141 (-438) := checked (by decide +kernel)
private theorem p86243x0_1 : Sum (page 86243) 0 32 10702 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86243x1_2 : Sum (page 86243) 32 32 (-8666) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86243x2_3 : Sum (page 86243) 64 16 (-4558) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86243x1_3 : Sum (page 86243) 32 48 (-13224) := join (a:=32) (n:=32) (m:=16) (z:=(-8666)) (w:=(-4558)) p86243x1_2 p86243x2_3
private theorem p86243x0_3 : Sum (page 86243) 0 80 (-2522) := join (a:=0) (n:=32) (m:=48) (z:=10702) (w:=(-13224)) p86243x0_1 p86243x1_3
private theorem r86243 : Mixed 86243 86244 := rect_one (certify (K:=141) (blocks:=80) (s:=(-438)) (t:=(-2522)) (by decide +kernel) s86243x0_1 p86243x0_3 (by decide +kernel))
private theorem g86243 : Mixed 86244 86249 := from_sparse (skip_interval (n:=5) (w:=0x8048080a04) (by decide +kernel))
private theorem s86249x0_1 : Sum (candidate 86249) 1 141 (-440) := checked (by decide +kernel)
private theorem p86249x0_1 : Sum (page 86249) 0 32 10689 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86249x1_2 : Sum (page 86249) 32 32 (-8669) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86249x2_3 : Sum (page 86249) 64 16 (-4540) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86249x1_3 : Sum (page 86249) 32 48 (-13209) := join (a:=32) (n:=32) (m:=16) (z:=(-8669)) (w:=(-4540)) p86249x1_2 p86249x2_3
private theorem p86249x0_3 : Sum (page 86249) 0 80 (-2520) := join (a:=0) (n:=32) (m:=48) (z:=10689) (w:=(-13209)) p86249x0_1 p86249x1_3
private theorem r86249 : Mixed 86249 86250 := rect_one (certify (K:=141) (blocks:=80) (s:=(-440)) (t:=(-2520)) (by decide +kernel) s86249x0_1 p86249x0_3 (by decide +kernel))
private theorem g86249 : Mixed 86250 86257 := from_sparse (skip_interval (n:=7) (w:=0x400a02018101602) (by decide +kernel))
private theorem s86257x0_1 : Sum (candidate 86257) 1 141 (-388) := checked (by decide +kernel)
private theorem p86257x0_1 : Sum (page 86257) 0 32 10666 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86257x1_2 : Sum (page 86257) 32 32 (-8694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86257x2_3 : Sum (page 86257) 64 16 (-4544) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86257x1_3 : Sum (page 86257) 32 48 (-13238) := join (a:=32) (n:=32) (m:=16) (z:=(-8694)) (w:=(-4544)) p86257x1_2 p86257x2_3
private theorem p86257x0_3 : Sum (page 86257) 0 80 (-2572) := join (a:=0) (n:=32) (m:=48) (z:=10666) (w:=(-13238)) p86257x0_1 p86257x1_3
private theorem r86257 : Mixed 86257 86258 := rect_one (certify (K:=141) (blocks:=80) (s:=(-388)) (t:=(-2572)) (by decide +kernel) s86257x0_1 p86257x0_3 (by decide +kernel))
private theorem g86257 : Mixed 86258 86263 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s86263x0_1 : Sum (candidate 86263) 1 141 (-416) := checked (by decide +kernel)
private theorem p86263x0_1 : Sum (page 86263) 0 32 10652 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86263x1_2 : Sum (page 86263) 32 32 (-8645) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86263x2_3 : Sum (page 86263) 64 16 (-4551) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86263x1_3 : Sum (page 86263) 32 48 (-13196) := join (a:=32) (n:=32) (m:=16) (z:=(-8645)) (w:=(-4551)) p86263x1_2 p86263x2_3
private theorem p86263x0_3 : Sum (page 86263) 0 80 (-2544) := join (a:=0) (n:=32) (m:=48) (z:=10652) (w:=(-13196)) p86263x0_1 p86263x1_3
private theorem r86263 : Mixed 86263 86264 := rect_one (certify (K:=141) (blocks:=80) (s:=(-416)) (t:=(-2544)) (by decide +kernel) s86263x0_1 p86263x0_3 (by decide +kernel))
private theorem g86263 : Mixed 86264 86269 := from_sparse (skip_interval (n:=5) (w:=0x48c809e608) (by decide +kernel))
private theorem s86269x0_1 : Sum (candidate 86269) 1 141 (-424) := checked (by decide +kernel)
private theorem p86269x0_1 : Sum (page 86269) 0 32 10665 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86269x1_2 : Sum (page 86269) 32 32 (-8651) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86269x2_3 : Sum (page 86269) 64 16 (-4550) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86269x1_3 : Sum (page 86269) 32 48 (-13201) := join (a:=32) (n:=32) (m:=16) (z:=(-8651)) (w:=(-4550)) p86269x1_2 p86269x2_3
private theorem p86269x0_3 : Sum (page 86269) 0 80 (-2536) := join (a:=0) (n:=32) (m:=48) (z:=10665) (w:=(-13201)) p86269x0_1 p86269x1_3
private theorem r86269 : Mixed 86269 86270 := rect_one (certify (K:=141) (blocks:=80) (s:=(-424)) (t:=(-2536)) (by decide +kernel) s86269x0_1 p86269x0_3 (by decide +kernel))
private theorem g86269 : Mixed 86270 86287 := from_sparse (skip_interval (n:=17) (w:=0x202810120206821de020181032023cc000602) (by decide +kernel))
private theorem s86287x0_1 : Sum (candidate 86287) 1 141 (-431) := checked (by decide +kernel)
private theorem p86287x0_1 : Sum (page 86287) 0 32 10636 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86287x1_2 : Sum (page 86287) 32 32 (-8625) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86287x2_3 : Sum (page 86287) 64 16 (-4540) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86287x1_3 : Sum (page 86287) 32 48 (-13165) := join (a:=32) (n:=32) (m:=16) (z:=(-8625)) (w:=(-4540)) p86287x1_2 p86287x2_3
private theorem p86287x0_3 : Sum (page 86287) 0 80 (-2529) := join (a:=0) (n:=32) (m:=48) (z:=10636) (w:=(-13165)) p86287x0_1 p86287x1_3
private theorem r86287 : Mixed 86287 86288 := rect_one (certify (K:=141) (blocks:=80) (s:=(-431)) (t:=(-2529)) (by decide +kernel) s86287x0_1 p86287x0_3 (by decide +kernel))
private theorem g86287 : Mixed 86288 86291 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s86291x0_1 : Sum (candidate 86291) 1 141 (-437) := checked (by decide +kernel)
private theorem p86291x0_1 : Sum (page 86291) 0 32 10628 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86291x1_2 : Sum (page 86291) 32 32 (-8613) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86291x2_3 : Sum (page 86291) 64 16 (-4538) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86291x1_3 : Sum (page 86291) 32 48 (-13151) := join (a:=32) (n:=32) (m:=16) (z:=(-8613)) (w:=(-4538)) p86291x1_2 p86291x2_3
private theorem p86291x0_3 : Sum (page 86291) 0 80 (-2523) := join (a:=0) (n:=32) (m:=48) (z:=10628) (w:=(-13151)) p86291x0_1 p86291x1_3
private theorem r86291 : Mixed 86291 86292 := rect_one (certify (K:=141) (blocks:=80) (s:=(-437)) (t:=(-2523)) (by decide +kernel) s86291x0_1 p86291x0_3 (by decide +kernel))
private theorem g86291 : Mixed 86292 86293 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s86293x0_1 : Sum (candidate 86293) 1 141 (-432) := checked (by decide +kernel)
private theorem p86293x0_1 : Sum (page 86293) 0 32 10623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86293x1_2 : Sum (page 86293) 32 32 (-8610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86293x2_3 : Sum (page 86293) 64 16 (-4541) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86293x1_3 : Sum (page 86293) 32 48 (-13151) := join (a:=32) (n:=32) (m:=16) (z:=(-8610)) (w:=(-4541)) p86293x1_2 p86293x2_3
private theorem p86293x0_3 : Sum (page 86293) 0 80 (-2528) := join (a:=0) (n:=32) (m:=48) (z:=10623) (w:=(-13151)) p86293x0_1 p86293x1_3
private theorem r86293 : Mixed 86293 86294 := rect_one (certify (K:=141) (blocks:=80) (s:=(-432)) (t:=(-2528)) (by decide +kernel) s86293x0_1 p86293x0_3 (by decide +kernel))
private theorem g86293 : Mixed 86294 86297 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem h0_1 : Mixed 85751 85752 := r85751
private theorem h1_2 : Mixed 85752 85781 := g85751
private theorem h2_3 : Mixed 85781 85782 := r85781
private theorem h1_3 : Mixed 85752 85782 := mixed_join (b:=85781) h1_2 h2_3
private theorem h0_3 : Mixed 85751 85782 := mixed_join (b:=85752) h0_1 h1_3
private theorem h3_4 : Mixed 85782 85793 := g85781
private theorem h4_5 : Mixed 85793 85794 := r85793
private theorem h5_6 : Mixed 85794 85817 := g85793
private theorem h4_6 : Mixed 85793 85817 := mixed_join (b:=85794) h4_5 h5_6
private theorem h3_6 : Mixed 85782 85817 := mixed_join (b:=85793) h3_4 h4_6
private theorem h0_6 : Mixed 85751 85817 := mixed_join (b:=85782) h0_3 h3_6
private theorem h6_7 : Mixed 85817 85818 := r85817
private theorem h7_8 : Mixed 85818 85819 := g85817
private theorem h8_9 : Mixed 85819 85820 := r85819
private theorem h7_9 : Mixed 85818 85820 := mixed_join (b:=85819) h7_8 h8_9
private theorem h6_9 : Mixed 85817 85820 := mixed_join (b:=85818) h6_7 h7_9
private theorem h9_10 : Mixed 85820 85829 := g85819
private theorem h10_11 : Mixed 85829 85830 := r85829
private theorem h11_12 : Mixed 85830 85831 := g85829
private theorem h10_12 : Mixed 85829 85831 := mixed_join (b:=85830) h10_11 h11_12
private theorem h9_12 : Mixed 85820 85831 := mixed_join (b:=85829) h9_10 h10_12
private theorem h6_12 : Mixed 85817 85831 := mixed_join (b:=85820) h6_9 h9_12
private theorem h0_12 : Mixed 85751 85831 := mixed_join (b:=85817) h0_6 h6_12
private theorem h12_13 : Mixed 85831 85832 := r85831
private theorem h13_14 : Mixed 85832 85837 := g85831
private theorem h14_15 : Mixed 85837 85838 := r85837
private theorem h13_15 : Mixed 85832 85838 := mixed_join (b:=85837) h13_14 h14_15
private theorem h12_15 : Mixed 85831 85838 := mixed_join (b:=85832) h12_13 h13_15
private theorem h15_16 : Mixed 85838 85843 := g85837
private theorem h16_17 : Mixed 85843 85844 := r85843
private theorem h17_18 : Mixed 85844 85847 := g85843
private theorem h16_18 : Mixed 85843 85847 := mixed_join (b:=85844) h16_17 h17_18
private theorem h15_18 : Mixed 85838 85847 := mixed_join (b:=85843) h15_16 h16_18
private theorem h12_18 : Mixed 85831 85847 := mixed_join (b:=85838) h12_15 h15_18
private theorem h18_19 : Mixed 85847 85848 := r85847
private theorem h19_20 : Mixed 85848 85849 := g85847
private theorem h20_21 : Mixed 85849 85850 := r85849
private theorem h19_21 : Mixed 85848 85850 := mixed_join (b:=85849) h19_20 h20_21
private theorem h18_21 : Mixed 85847 85850 := mixed_join (b:=85848) h18_19 h19_21
private theorem h21_22 : Mixed 85850 85853 := g85849
private theorem h22_23 : Mixed 85853 85854 := r85853
private theorem h23_24 : Mixed 85854 85889 := g85853
private theorem h22_24 : Mixed 85853 85889 := mixed_join (b:=85854) h22_23 h23_24
private theorem h21_24 : Mixed 85850 85889 := mixed_join (b:=85853) h21_22 h22_24
private theorem h18_24 : Mixed 85847 85889 := mixed_join (b:=85850) h18_21 h21_24
private theorem h12_24 : Mixed 85831 85889 := mixed_join (b:=85847) h12_18 h18_24
private theorem h0_24 : Mixed 85751 85889 := mixed_join (b:=85831) h0_12 h12_24
private theorem h24_25 : Mixed 85889 85890 := r85889
private theorem h25_26 : Mixed 85890 85903 := g85889
private theorem h26_27 : Mixed 85903 85904 := r85903
private theorem h25_27 : Mixed 85890 85904 := mixed_join (b:=85903) h25_26 h26_27
private theorem h24_27 : Mixed 85889 85904 := mixed_join (b:=85890) h24_25 h25_27
private theorem h27_28 : Mixed 85904 85909 := g85903
private theorem h28_29 : Mixed 85909 85910 := r85909
private theorem h29_30 : Mixed 85910 85931 := g85909
private theorem h28_30 : Mixed 85909 85931 := mixed_join (b:=85910) h28_29 h29_30
private theorem h27_30 : Mixed 85904 85931 := mixed_join (b:=85909) h27_28 h28_30
private theorem h24_30 : Mixed 85889 85931 := mixed_join (b:=85904) h24_27 h27_30
private theorem h30_31 : Mixed 85931 85932 := r85931
private theorem h31_32 : Mixed 85932 85933 := g85931
private theorem h32_33 : Mixed 85933 85934 := r85933
private theorem h31_33 : Mixed 85932 85934 := mixed_join (b:=85933) h31_32 h32_33
private theorem h30_33 : Mixed 85931 85934 := mixed_join (b:=85932) h30_31 h31_33
private theorem h33_34 : Mixed 85934 85991 := g85933
private theorem h34_35 : Mixed 85991 85992 := r85991
private theorem h35_36 : Mixed 85992 85999 := g85991
private theorem h34_36 : Mixed 85991 85999 := mixed_join (b:=85992) h34_35 h35_36
private theorem h33_36 : Mixed 85934 85999 := mixed_join (b:=85991) h33_34 h34_36
private theorem h30_36 : Mixed 85931 85999 := mixed_join (b:=85934) h30_33 h33_36
private theorem h24_36 : Mixed 85889 85999 := mixed_join (b:=85931) h24_30 h30_36
private theorem h36_37 : Mixed 85999 86000 := r85999
private theorem h37_38 : Mixed 86000 86011 := g85999
private theorem h38_39 : Mixed 86011 86012 := r86011
private theorem h37_39 : Mixed 86000 86012 := mixed_join (b:=86011) h37_38 h38_39
private theorem h36_39 : Mixed 85999 86012 := mixed_join (b:=86000) h36_37 h37_39
private theorem h39_40 : Mixed 86012 86017 := g86011
private theorem h40_41 : Mixed 86017 86018 := r86017
private theorem h41_42 : Mixed 86018 86027 := g86017
private theorem h40_42 : Mixed 86017 86027 := mixed_join (b:=86018) h40_41 h41_42
private theorem h39_42 : Mixed 86012 86027 := mixed_join (b:=86017) h39_40 h40_42
private theorem h36_42 : Mixed 85999 86027 := mixed_join (b:=86012) h36_39 h39_42
private theorem h42_43 : Mixed 86027 86028 := r86027
private theorem h43_44 : Mixed 86028 86029 := g86027
private theorem h44_45 : Mixed 86029 86030 := r86029
private theorem h43_45 : Mixed 86028 86030 := mixed_join (b:=86029) h43_44 h44_45
private theorem h42_45 : Mixed 86027 86030 := mixed_join (b:=86028) h42_43 h43_45
private theorem h45_46 : Mixed 86030 86069 := g86029
private theorem h46_47 : Mixed 86069 86070 := r86069
private theorem h47_48 : Mixed 86070 86077 := g86069
private theorem h46_48 : Mixed 86069 86077 := mixed_join (b:=86070) h46_47 h47_48
private theorem h45_48 : Mixed 86030 86077 := mixed_join (b:=86069) h45_46 h46_48
private theorem h42_48 : Mixed 86027 86077 := mixed_join (b:=86030) h42_45 h45_48
private theorem h36_48 : Mixed 85999 86077 := mixed_join (b:=86027) h36_42 h42_48
private theorem h24_48 : Mixed 85889 86077 := mixed_join (b:=85999) h24_36 h36_48
private theorem h0_48 : Mixed 85751 86077 := mixed_join (b:=85889) h0_24 h24_48
private theorem h48_49 : Mixed 86077 86078 := r86077
private theorem h49_50 : Mixed 86078 86083 := g86077
private theorem h50_51 : Mixed 86083 86084 := r86083
private theorem h49_51 : Mixed 86078 86084 := mixed_join (b:=86083) h49_50 h50_51
private theorem h48_51 : Mixed 86077 86084 := mixed_join (b:=86078) h48_49 h49_51
private theorem h51_52 : Mixed 86084 86111 := g86083
private theorem h52_53 : Mixed 86111 86112 := r86111
private theorem h53_54 : Mixed 86112 86113 := g86111
private theorem h52_54 : Mixed 86111 86113 := mixed_join (b:=86112) h52_53 h53_54
private theorem h51_54 : Mixed 86084 86113 := mixed_join (b:=86111) h51_52 h52_54
private theorem h48_54 : Mixed 86077 86113 := mixed_join (b:=86084) h48_51 h51_54
private theorem h54_55 : Mixed 86113 86114 := r86113
private theorem h55_56 : Mixed 86114 86117 := g86113
private theorem h56_57 : Mixed 86117 86118 := r86117
private theorem h55_57 : Mixed 86114 86118 := mixed_join (b:=86117) h55_56 h56_57
private theorem h54_57 : Mixed 86113 86118 := mixed_join (b:=86114) h54_55 h55_57
private theorem h57_58 : Mixed 86118 86131 := g86117
private theorem h58_59 : Mixed 86131 86132 := r86131
private theorem h59_60 : Mixed 86132 86137 := g86131
private theorem h58_60 : Mixed 86131 86137 := mixed_join (b:=86132) h58_59 h59_60
private theorem h57_60 : Mixed 86118 86137 := mixed_join (b:=86131) h57_58 h58_60
private theorem h54_60 : Mixed 86113 86137 := mixed_join (b:=86118) h54_57 h57_60
private theorem h48_60 : Mixed 86077 86137 := mixed_join (b:=86113) h48_54 h54_60
private theorem h60_61 : Mixed 86137 86138 := r86137
private theorem h61_62 : Mixed 86138 86143 := g86137
private theorem h62_63 : Mixed 86143 86144 := r86143
private theorem h61_63 : Mixed 86138 86144 := mixed_join (b:=86143) h61_62 h62_63
private theorem h60_63 : Mixed 86137 86144 := mixed_join (b:=86138) h60_61 h61_63
private theorem h63_64 : Mixed 86144 86161 := g86143
private theorem h64_65 : Mixed 86161 86162 := r86161
private theorem h65_66 : Mixed 86162 86171 := g86161
private theorem h64_66 : Mixed 86161 86171 := mixed_join (b:=86162) h64_65 h65_66
private theorem h63_66 : Mixed 86144 86171 := mixed_join (b:=86161) h63_64 h64_66
private theorem h60_66 : Mixed 86137 86171 := mixed_join (b:=86144) h60_63 h63_66
private theorem h66_67 : Mixed 86171 86172 := r86171
private theorem h67_68 : Mixed 86172 86179 := g86171
private theorem h68_69 : Mixed 86179 86180 := r86179
private theorem h67_69 : Mixed 86172 86180 := mixed_join (b:=86179) h67_68 h68_69
private theorem h66_69 : Mixed 86171 86180 := mixed_join (b:=86172) h66_67 h67_69
private theorem h69_70 : Mixed 86180 86183 := g86179
private theorem h70_71 : Mixed 86183 86184 := r86183
private theorem h71_72 : Mixed 86184 86197 := g86183
private theorem h70_72 : Mixed 86183 86197 := mixed_join (b:=86184) h70_71 h71_72
private theorem h69_72 : Mixed 86180 86197 := mixed_join (b:=86183) h69_70 h70_72
private theorem h66_72 : Mixed 86171 86197 := mixed_join (b:=86180) h66_69 h69_72
private theorem h60_72 : Mixed 86137 86197 := mixed_join (b:=86171) h60_66 h66_72
private theorem h48_72 : Mixed 86077 86197 := mixed_join (b:=86137) h48_60 h60_72
private theorem h72_73 : Mixed 86197 86198 := r86197
private theorem h73_74 : Mixed 86198 86201 := g86197
private theorem h74_75 : Mixed 86201 86202 := r86201
private theorem h73_75 : Mixed 86198 86202 := mixed_join (b:=86201) h73_74 h74_75
private theorem h72_75 : Mixed 86197 86202 := mixed_join (b:=86198) h72_73 h73_75
private theorem h75_76 : Mixed 86202 86209 := g86201
private theorem h76_77 : Mixed 86209 86210 := r86209
private theorem h77_78 : Mixed 86210 86239 := g86209
private theorem h76_78 : Mixed 86209 86239 := mixed_join (b:=86210) h76_77 h77_78
private theorem h75_78 : Mixed 86202 86239 := mixed_join (b:=86209) h75_76 h76_78
private theorem h72_78 : Mixed 86197 86239 := mixed_join (b:=86202) h72_75 h75_78
private theorem h78_79 : Mixed 86239 86240 := r86239
private theorem h79_80 : Mixed 86240 86243 := g86239
private theorem h80_81 : Mixed 86243 86244 := r86243
private theorem h79_81 : Mixed 86240 86244 := mixed_join (b:=86243) h79_80 h80_81
private theorem h78_81 : Mixed 86239 86244 := mixed_join (b:=86240) h78_79 h79_81
private theorem h81_82 : Mixed 86244 86249 := g86243
private theorem h82_83 : Mixed 86249 86250 := r86249
private theorem h83_84 : Mixed 86250 86257 := g86249
private theorem h82_84 : Mixed 86249 86257 := mixed_join (b:=86250) h82_83 h83_84
private theorem h81_84 : Mixed 86244 86257 := mixed_join (b:=86249) h81_82 h82_84
private theorem h78_84 : Mixed 86239 86257 := mixed_join (b:=86244) h78_81 h81_84
private theorem h72_84 : Mixed 86197 86257 := mixed_join (b:=86239) h72_78 h78_84
private theorem h84_85 : Mixed 86257 86258 := r86257
private theorem h85_86 : Mixed 86258 86263 := g86257
private theorem h86_87 : Mixed 86263 86264 := r86263
private theorem h85_87 : Mixed 86258 86264 := mixed_join (b:=86263) h85_86 h86_87
private theorem h84_87 : Mixed 86257 86264 := mixed_join (b:=86258) h84_85 h85_87
private theorem h87_88 : Mixed 86264 86269 := g86263
private theorem h88_89 : Mixed 86269 86270 := r86269
private theorem h89_90 : Mixed 86270 86287 := g86269
private theorem h88_90 : Mixed 86269 86287 := mixed_join (b:=86270) h88_89 h89_90
private theorem h87_90 : Mixed 86264 86287 := mixed_join (b:=86269) h87_88 h88_90
private theorem h84_90 : Mixed 86257 86287 := mixed_join (b:=86264) h84_87 h87_90
private theorem h90_91 : Mixed 86287 86288 := r86287
private theorem h91_92 : Mixed 86288 86291 := g86287
private theorem h92_93 : Mixed 86291 86292 := r86291
private theorem h91_93 : Mixed 86288 86292 := mixed_join (b:=86291) h91_92 h92_93
private theorem h90_93 : Mixed 86287 86292 := mixed_join (b:=86288) h90_91 h91_93
private theorem h93_94 : Mixed 86292 86293 := g86291
private theorem h94_95 : Mixed 86293 86294 := r86293
private theorem h95_96 : Mixed 86294 86297 := g86293
private theorem h94_96 : Mixed 86293 86297 := mixed_join (b:=86294) h94_95 h95_96
private theorem h93_96 : Mixed 86292 86297 := mixed_join (b:=86293) h93_94 h94_96
private theorem h90_96 : Mixed 86287 86297 := mixed_join (b:=86292) h90_93 h93_96
private theorem h84_96 : Mixed 86257 86297 := mixed_join (b:=86287) h84_90 h90_96
private theorem h72_96 : Mixed 86197 86297 := mixed_join (b:=86257) h72_84 h84_96
private theorem h48_96 : Mixed 86077 86297 := mixed_join (b:=86197) h48_72 h72_96
private theorem h0_96 : Mixed 85751 86297 := mixed_join (b:=86077) h0_48 h48_96
public theorem rows : Mixed 85751 86297 := h0_96
end ButheNumeric.Rect.RectGroup176
