module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup093
private theorem s41927x0_1 : Sum (candidate 41927) 1 192 (-1068) := checked (by decide +kernel)
private theorem s41927x1_2 : Sum (candidate 41927) 193 10 751 := checked (by decide +kernel)
private theorem s41927x0_2 : Sum (candidate 41927) 1 202 (-317) := join (a:=1) (n:=192) (m:=10) (z:=(-1068)) (w:=751) s41927x0_1 s41927x1_2
private theorem p41927x0_1 : Sum (page 41927) 0 32 21970 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41927x1_2 : Sum (page 41927) 32 32 (-17704) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41927x0_2 : Sum (page 41927) 0 64 4266 := join (a:=0) (n:=32) (m:=32) (z:=21970) (w:=(-17704)) p41927x0_1 p41927x1_2
private theorem p41927x2_3 : Sum (page 41927) 64 32 (-22539) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41927x3_4 : Sum (page 41927) 96 19 33741 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41927x2_4 : Sum (page 41927) 64 51 11202 := join (a:=64) (n:=32) (m:=19) (z:=(-22539)) (w:=33741) p41927x2_3 p41927x3_4
private theorem p41927x0_4 : Sum (page 41927) 0 115 15468 := join (a:=0) (n:=64) (m:=51) (z:=4266) (w:=11202) p41927x0_2 p41927x2_4
private theorem r41927 : Mixed 41927 41928 := rect_one (certify (K:=202) (blocks:=115) (s:=(-317)) (t:=15468) (by decide +kernel) s41927x0_2 p41927x0_4 (by decide +kernel))
private theorem g41927 : Mixed 41928 41941 := from_sparse (skip_interval (n:=13) (w:=0x40880806100280826040d8082e08) (by decide +kernel))
private theorem s41941x0_1 : Sum (candidate 41941) 1 192 (-1137) := checked (by decide +kernel)
private theorem s41941x1_2 : Sum (candidate 41941) 193 10 762 := checked (by decide +kernel)
private theorem s41941x0_2 : Sum (candidate 41941) 1 202 (-375) := join (a:=1) (n:=192) (m:=10) (z:=(-1137)) (w:=762) s41941x0_1 s41941x1_2
private theorem p41941x0_1 : Sum (page 41941) 0 32 21981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41941x1_2 : Sum (page 41941) 32 32 (-17640) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41941x0_2 : Sum (page 41941) 0 64 4341 := join (a:=0) (n:=32) (m:=32) (z:=21981) (w:=(-17640)) p41941x0_1 p41941x1_2
private theorem p41941x2_3 : Sum (page 41941) 64 32 (-22559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41941x3_4 : Sum (page 41941) 96 19 33744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41941x2_4 : Sum (page 41941) 64 51 11185 := join (a:=64) (n:=32) (m:=19) (z:=(-22559)) (w:=33744) p41941x2_3 p41941x3_4
private theorem p41941x0_4 : Sum (page 41941) 0 115 15526 := join (a:=0) (n:=64) (m:=51) (z:=4341) (w:=11185) p41941x0_2 p41941x2_4
private theorem r41941 : Mixed 41941 41942 := rect_one (certify (K:=202) (blocks:=115) (s:=(-375)) (t:=15526) (by decide +kernel) s41941x0_2 p41941x0_4 (by decide +kernel))
private theorem g41941 : Mixed 41942 41947 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s41947x0_1 : Sum (candidate 41947) 1 192 (-1122) := checked (by decide +kernel)
private theorem s41947x1_2 : Sum (candidate 41947) 193 10 769 := checked (by decide +kernel)
private theorem s41947x0_2 : Sum (candidate 41947) 1 202 (-353) := join (a:=1) (n:=192) (m:=10) (z:=(-1122)) (w:=769) s41947x0_1 s41947x1_2
private theorem p41947x0_1 : Sum (page 41947) 0 32 21904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41947x1_2 : Sum (page 41947) 32 32 (-17612) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41947x0_2 : Sum (page 41947) 0 64 4292 := join (a:=0) (n:=32) (m:=32) (z:=21904) (w:=(-17612)) p41947x0_1 p41947x1_2
private theorem p41947x2_3 : Sum (page 41947) 64 32 (-22565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41947x3_4 : Sum (page 41947) 96 19 33777 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41947x2_4 : Sum (page 41947) 64 51 11212 := join (a:=64) (n:=32) (m:=19) (z:=(-22565)) (w:=33777) p41947x2_3 p41947x3_4
private theorem p41947x0_4 : Sum (page 41947) 0 115 15504 := join (a:=0) (n:=64) (m:=51) (z:=4292) (w:=11212) p41947x0_2 p41947x2_4
private theorem r41947 : Mixed 41947 41948 := rect_one (certify (K:=202) (blocks:=115) (s:=(-353)) (t:=15504) (by decide +kernel) s41947x0_2 p41947x0_4 (by decide +kernel))
private theorem g41947 : Mixed 41948 41953 := from_sparse (skip_interval (n:=5) (w:=0x20038081204) (by decide +kernel))
private theorem s41953x0_1 : Sum (candidate 41953) 1 192 (-1096) := checked (by decide +kernel)
private theorem s41953x1_2 : Sum (candidate 41953) 193 10 795 := checked (by decide +kernel)
private theorem s41953x0_2 : Sum (candidate 41953) 1 202 (-301) := join (a:=1) (n:=192) (m:=10) (z:=(-1096)) (w:=795) s41953x0_1 s41953x1_2
private theorem p41953x0_1 : Sum (page 41953) 0 32 21902 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41953x1_2 : Sum (page 41953) 32 32 (-17679) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41953x0_2 : Sum (page 41953) 0 64 4223 := join (a:=0) (n:=32) (m:=32) (z:=21902) (w:=(-17679)) p41953x0_1 p41953x1_2
private theorem p41953x2_3 : Sum (page 41953) 64 32 (-22548) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41953x3_4 : Sum (page 41953) 96 19 33777 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41953x2_4 : Sum (page 41953) 64 51 11229 := join (a:=64) (n:=32) (m:=19) (z:=(-22548)) (w:=33777) p41953x2_3 p41953x3_4
private theorem p41953x0_4 : Sum (page 41953) 0 115 15452 := join (a:=0) (n:=64) (m:=51) (z:=4223) (w:=11229) p41953x0_2 p41953x2_4
private theorem r41953 : Mixed 41953 41954 := rect_one (certify (K:=202) (blocks:=115) (s:=(-301)) (t:=15452) (by decide +kernel) s41953x0_2 p41953x0_4 (by decide +kernel))
private theorem g41953 : Mixed 41954 41957 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s41957x0_1 : Sum (candidate 41957) 1 192 (-1114) := checked (by decide +kernel)
private theorem s41957x1_2 : Sum (candidate 41957) 193 10 824 := checked (by decide +kernel)
private theorem s41957x0_2 : Sum (candidate 41957) 1 202 (-290) := join (a:=1) (n:=192) (m:=10) (z:=(-1114)) (w:=824) s41957x0_1 s41957x1_2
private theorem p41957x0_1 : Sum (page 41957) 0 32 21938 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41957x1_2 : Sum (page 41957) 32 32 (-17721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41957x0_2 : Sum (page 41957) 0 64 4217 := join (a:=0) (n:=32) (m:=32) (z:=21938) (w:=(-17721)) p41957x0_1 p41957x1_2
private theorem p41957x2_3 : Sum (page 41957) 64 32 (-22530) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41957x3_4 : Sum (page 41957) 96 19 33754 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41957x2_4 : Sum (page 41957) 64 51 11224 := join (a:=64) (n:=32) (m:=19) (z:=(-22530)) (w:=33754) p41957x2_3 p41957x3_4
private theorem p41957x0_4 : Sum (page 41957) 0 115 15441 := join (a:=0) (n:=64) (m:=51) (z:=4217) (w:=11224) p41957x0_2 p41957x2_4
private theorem r41957 : Mixed 41957 41958 := rect_one (certify (K:=202) (blocks:=115) (s:=(-290)) (t:=15441) (by decide +kernel) s41957x0_2 p41957x0_4 (by decide +kernel))
private theorem g41957 : Mixed 41958 41959 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s41959x0_1 : Sum (candidate 41959) 1 192 (-1115) := checked (by decide +kernel)
private theorem s41959x1_2 : Sum (candidate 41959) 193 10 831 := checked (by decide +kernel)
private theorem s41959x0_2 : Sum (candidate 41959) 1 202 (-284) := join (a:=1) (n:=192) (m:=10) (z:=(-1115)) (w:=831) s41959x0_1 s41959x1_2
private theorem p41959x0_1 : Sum (page 41959) 0 32 21949 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41959x1_2 : Sum (page 41959) 32 32 (-17721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41959x0_2 : Sum (page 41959) 0 64 4228 := join (a:=0) (n:=32) (m:=32) (z:=21949) (w:=(-17721)) p41959x0_1 p41959x1_2
private theorem p41959x2_3 : Sum (page 41959) 64 32 (-22543) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41959x3_4 : Sum (page 41959) 96 19 33750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41959x2_4 : Sum (page 41959) 64 51 11207 := join (a:=64) (n:=32) (m:=19) (z:=(-22543)) (w:=33750) p41959x2_3 p41959x3_4
private theorem p41959x0_4 : Sum (page 41959) 0 115 15435 := join (a:=0) (n:=64) (m:=51) (z:=4228) (w:=11207) p41959x0_2 p41959x2_4
private theorem r41959 : Mixed 41959 41960 := rect_one (certify (K:=202) (blocks:=115) (s:=(-284)) (t:=15435) (by decide +kernel) s41959x0_2 p41959x0_4 (by decide +kernel))
private theorem g41959 : Mixed 41960 41969 := from_sparse (skip_interval (n:=9) (w:=0x10048080a040e8080608) (by decide +kernel))
private theorem s41969x0_1 : Sum (candidate 41969) 1 192 (-1141) := checked (by decide +kernel)
private theorem s41969x1_2 : Sum (candidate 41969) 193 10 840 := checked (by decide +kernel)
private theorem s41969x0_2 : Sum (candidate 41969) 1 202 (-301) := join (a:=1) (n:=192) (m:=10) (z:=(-1141)) (w:=840) s41969x0_1 s41969x1_2
private theorem p41969x0_1 : Sum (page 41969) 0 32 21972 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41969x1_2 : Sum (page 41969) 32 32 (-17747) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41969x0_2 : Sum (page 41969) 0 64 4225 := join (a:=0) (n:=32) (m:=32) (z:=21972) (w:=(-17747)) p41969x0_1 p41969x1_2
private theorem p41969x2_3 : Sum (page 41969) 64 32 (-22529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41969x3_4 : Sum (page 41969) 96 19 33756 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41969x2_4 : Sum (page 41969) 64 51 11227 := join (a:=64) (n:=32) (m:=19) (z:=(-22529)) (w:=33756) p41969x2_3 p41969x3_4
private theorem p41969x0_4 : Sum (page 41969) 0 115 15452 := join (a:=0) (n:=64) (m:=51) (z:=4225) (w:=11227) p41969x0_2 p41969x2_4
private theorem r41969 : Mixed 41969 41970 := rect_one (certify (K:=202) (blocks:=115) (s:=(-301)) (t:=15452) (by decide +kernel) s41969x0_2 p41969x0_4 (by decide +kernel))
private theorem g41969 : Mixed 41970 41981 := from_sparse (skip_interval (n:=11) (w:=0x100602068203202018102602) (by decide +kernel))
private theorem s41981x0_1 : Sum (candidate 41981) 1 192 (-1079) := checked (by decide +kernel)
private theorem s41981x1_2 : Sum (candidate 41981) 193 10 829 := checked (by decide +kernel)
private theorem s41981x0_2 : Sum (candidate 41981) 1 202 (-250) := join (a:=1) (n:=192) (m:=10) (z:=(-1079)) (w:=829) s41981x0_1 s41981x1_2
private theorem p41981x0_1 : Sum (page 41981) 0 32 21940 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41981x1_2 : Sum (page 41981) 32 32 (-17699) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41981x0_2 : Sum (page 41981) 0 64 4241 := join (a:=0) (n:=32) (m:=32) (z:=21940) (w:=(-17699)) p41981x0_1 p41981x1_2
private theorem p41981x2_3 : Sum (page 41981) 64 32 (-22564) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41981x3_4 : Sum (page 41981) 96 19 33724 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41981x2_4 : Sum (page 41981) 64 51 11160 := join (a:=64) (n:=32) (m:=19) (z:=(-22564)) (w:=33724) p41981x2_3 p41981x3_4
private theorem p41981x0_4 : Sum (page 41981) 0 115 15401 := join (a:=0) (n:=64) (m:=51) (z:=4241) (w:=11160) p41981x0_2 p41981x2_4
private theorem r41981 : Mixed 41981 41982 := rect_one (certify (K:=202) (blocks:=115) (s:=(-250)) (t:=15401) (by decide +kernel) s41981x0_2 p41981x0_4 (by decide +kernel))
private theorem g41981 : Mixed 41982 41983 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s41983x0_1 : Sum (candidate 41983) 1 192 (-1072) := checked (by decide +kernel)
private theorem s41983x1_2 : Sum (candidate 41983) 193 10 840 := checked (by decide +kernel)
private theorem s41983x0_2 : Sum (candidate 41983) 1 202 (-232) := join (a:=1) (n:=192) (m:=10) (z:=(-1072)) (w:=840) s41983x0_1 s41983x1_2
private theorem p41983x0_1 : Sum (page 41983) 0 32 21888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41983x1_2 : Sum (page 41983) 32 32 (-17673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41983x0_2 : Sum (page 41983) 0 64 4215 := join (a:=0) (n:=32) (m:=32) (z:=21888) (w:=(-17673)) p41983x0_1 p41983x1_2
private theorem p41983x2_3 : Sum (page 41983) 64 32 (-22562) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41983x3_4 : Sum (page 41983) 96 19 33730 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41983x2_4 : Sum (page 41983) 64 51 11168 := join (a:=64) (n:=32) (m:=19) (z:=(-22562)) (w:=33730) p41983x2_3 p41983x3_4
private theorem p41983x0_4 : Sum (page 41983) 0 115 15383 := join (a:=0) (n:=64) (m:=51) (z:=4215) (w:=11168) p41983x0_2 p41983x2_4
private theorem r41983 : Mixed 41983 41984 := rect_one (certify (K:=202) (blocks:=115) (s:=(-232)) (t:=15383) (by decide +kernel) s41983x0_2 p41983x0_4 (by decide +kernel))
private theorem g41983 : Mixed 41984 41999 := from_sparse (skip_interval (n:=15) (w:=0x80604028086208018098e043c8083629) (by decide +kernel))
private theorem s41999x0_1 : Sum (candidate 41999) 1 192 (-1062) := checked (by decide +kernel)
private theorem s41999x1_2 : Sum (candidate 41999) 193 10 847 := checked (by decide +kernel)
private theorem s41999x0_2 : Sum (candidate 41999) 1 202 (-215) := join (a:=1) (n:=192) (m:=10) (z:=(-1062)) (w:=847) s41999x0_1 s41999x1_2
private theorem p41999x0_1 : Sum (page 41999) 0 32 21902 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41999x1_2 : Sum (page 41999) 32 32 (-17698) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41999x0_2 : Sum (page 41999) 0 64 4204 := join (a:=0) (n:=32) (m:=32) (z:=21902) (w:=(-17698)) p41999x0_1 p41999x1_2
private theorem p41999x2_3 : Sum (page 41999) 64 32 (-22555) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41999x3_4 : Sum (page 41999) 96 19 33717 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41999x2_4 : Sum (page 41999) 64 51 11162 := join (a:=64) (n:=32) (m:=19) (z:=(-22555)) (w:=33717) p41999x2_3 p41999x3_4
private theorem p41999x0_4 : Sum (page 41999) 0 115 15366 := join (a:=0) (n:=64) (m:=51) (z:=4204) (w:=11162) p41999x0_2 p41999x2_4
private theorem r41999 : Mixed 41999 42000 := rect_one (certify (K:=202) (blocks:=115) (s:=(-215)) (t:=15366) (by decide +kernel) s41999x0_2 p41999x0_4 (by decide +kernel))
private theorem g41999 : Mixed 42000 42013 := from_sparse (skip_interval (n:=13) (w:=0x4158080608038080a0404808c210) (by decide +kernel))
private theorem s42013x0_1 : Sum (candidate 42013) 1 192 (-1057) := checked (by decide +kernel)
private theorem s42013x1_2 : Sum (candidate 42013) 193 10 842 := checked (by decide +kernel)
private theorem s42013x0_2 : Sum (candidate 42013) 1 202 (-215) := join (a:=1) (n:=192) (m:=10) (z:=(-1057)) (w:=842) s42013x0_1 s42013x1_2
private theorem p42013x0_1 : Sum (page 42013) 0 32 21897 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42013x1_2 : Sum (page 42013) 32 32 (-17620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42013x0_2 : Sum (page 42013) 0 64 4277 := join (a:=0) (n:=32) (m:=32) (z:=21897) (w:=(-17620)) p42013x0_1 p42013x1_2
private theorem p42013x2_3 : Sum (page 42013) 64 32 (-22609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42013x3_4 : Sum (page 42013) 96 19 33698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42013x2_4 : Sum (page 42013) 64 51 11089 := join (a:=64) (n:=32) (m:=19) (z:=(-22609)) (w:=33698) p42013x2_3 p42013x3_4
private theorem p42013x0_4 : Sum (page 42013) 0 115 15366 := join (a:=0) (n:=64) (m:=51) (z:=4277) (w:=11089) p42013x0_2 p42013x2_4
private theorem r42013 : Mixed 42013 42014 := rect_one (certify (K:=202) (blocks:=115) (s:=(-215)) (t:=15366) (by decide +kernel) s42013x0_2 p42013x0_4 (by decide +kernel))
private theorem g42013 : Mixed 42014 42017 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s42017x0_1 : Sum (candidate 42017) 1 192 (-1058) := checked (by decide +kernel)
private theorem s42017x1_2 : Sum (candidate 42017) 193 10 839 := checked (by decide +kernel)
private theorem s42017x0_2 : Sum (candidate 42017) 1 202 (-219) := join (a:=1) (n:=192) (m:=10) (z:=(-1058)) (w:=839) s42017x0_1 s42017x1_2
private theorem p42017x0_1 : Sum (page 42017) 0 32 21898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42017x1_2 : Sum (page 42017) 32 32 (-17601) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42017x0_2 : Sum (page 42017) 0 64 4297 := join (a:=0) (n:=32) (m:=32) (z:=21898) (w:=(-17601)) p42017x0_1 p42017x1_2
private theorem p42017x2_3 : Sum (page 42017) 64 32 (-22605) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42017x3_4 : Sum (page 42017) 96 19 33678 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42017x2_4 : Sum (page 42017) 64 51 11073 := join (a:=64) (n:=32) (m:=19) (z:=(-22605)) (w:=33678) p42017x2_3 p42017x3_4
private theorem p42017x0_4 : Sum (page 42017) 0 115 15370 := join (a:=0) (n:=64) (m:=51) (z:=4297) (w:=11073) p42017x0_2 p42017x2_4
private theorem r42017 : Mixed 42017 42018 := rect_one (certify (K:=202) (blocks:=115) (s:=(-219)) (t:=15370) (by decide +kernel) s42017x0_2 p42017x0_4 (by decide +kernel))
private theorem g42017 : Mixed 42018 42019 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s42019x0_1 : Sum (candidate 42019) 1 192 (-1079) := checked (by decide +kernel)
private theorem s42019x1_2 : Sum (candidate 42019) 193 10 836 := checked (by decide +kernel)
private theorem s42019x0_2 : Sum (candidate 42019) 1 202 (-243) := join (a:=1) (n:=192) (m:=10) (z:=(-1079)) (w:=836) s42019x0_1 s42019x1_2
private theorem p42019x0_1 : Sum (page 42019) 0 32 21945 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42019x1_2 : Sum (page 42019) 32 32 (-17633) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42019x0_2 : Sum (page 42019) 0 64 4312 := join (a:=0) (n:=32) (m:=32) (z:=21945) (w:=(-17633)) p42019x0_1 p42019x1_2
private theorem p42019x2_3 : Sum (page 42019) 64 32 (-22596) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42019x3_4 : Sum (page 42019) 96 19 33678 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42019x2_4 : Sum (page 42019) 64 51 11082 := join (a:=64) (n:=32) (m:=19) (z:=(-22596)) (w:=33678) p42019x2_3 p42019x3_4
private theorem p42019x0_4 : Sum (page 42019) 0 115 15394 := join (a:=0) (n:=64) (m:=51) (z:=4312) (w:=11082) p42019x0_2 p42019x2_4
private theorem r42019 : Mixed 42019 42020 := rect_one (certify (K:=202) (blocks:=115) (s:=(-243)) (t:=15394) (by decide +kernel) s42019x0_2 p42019x0_4 (by decide +kernel))
private theorem g42019 : Mixed 42020 42023 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s42023x0_1 : Sum (candidate 42023) 1 192 (-1111) := checked (by decide +kernel)
private theorem s42023x1_2 : Sum (candidate 42023) 193 10 841 := checked (by decide +kernel)
private theorem s42023x0_2 : Sum (candidate 42023) 1 202 (-270) := join (a:=1) (n:=192) (m:=10) (z:=(-1111)) (w:=841) s42023x0_1 s42023x1_2
private theorem p42023x0_1 : Sum (page 42023) 0 32 21945 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42023x1_2 : Sum (page 42023) 32 32 (-17576) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42023x0_2 : Sum (page 42023) 0 64 4369 := join (a:=0) (n:=32) (m:=32) (z:=21945) (w:=(-17576)) p42023x0_1 p42023x1_2
private theorem p42023x2_3 : Sum (page 42023) 64 32 (-22591) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42023x3_4 : Sum (page 42023) 96 19 33643 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42023x2_4 : Sum (page 42023) 64 51 11052 := join (a:=64) (n:=32) (m:=19) (z:=(-22591)) (w:=33643) p42023x2_3 p42023x3_4
private theorem p42023x0_4 : Sum (page 42023) 0 115 15421 := join (a:=0) (n:=64) (m:=51) (z:=4369) (w:=11052) p42023x0_2 p42023x2_4
private theorem r42023 : Mixed 42023 42024 := rect_one (certify (K:=202) (blocks:=115) (s:=(-270)) (t:=15421) (by decide +kernel) s42023x0_2 p42023x0_4 (by decide +kernel))
private theorem g42023 : Mixed 42024 42043 := from_sparse (skip_interval (n:=19) (w:=0x8220856808fe04028080610058081a04018083208) (by decide +kernel))
private theorem s42043x0_1 : Sum (candidate 42043) 1 192 (-1059) := checked (by decide +kernel)
private theorem s42043x1_2 : Sum (candidate 42043) 193 9 770 := checked (by decide +kernel)
private theorem s42043x0_2 : Sum (candidate 42043) 1 201 (-289) := join (a:=1) (n:=192) (m:=9) (z:=(-1059)) (w:=770) s42043x0_1 s42043x1_2
private theorem p42043x0_1 : Sum (page 42043) 0 32 21896 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42043x1_2 : Sum (page 42043) 32 32 (-17638) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42043x0_2 : Sum (page 42043) 0 64 4258 := join (a:=0) (n:=32) (m:=32) (z:=21896) (w:=(-17638)) p42043x0_1 p42043x1_2
private theorem p42043x2_3 : Sum (page 42043) 64 32 (-22502) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42043x3_4 : Sum (page 42043) 96 19 33609 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42043x2_4 : Sum (page 42043) 64 51 11107 := join (a:=64) (n:=32) (m:=19) (z:=(-22502)) (w:=33609) p42043x2_3 p42043x3_4
private theorem p42043x0_4 : Sum (page 42043) 0 115 15365 := join (a:=0) (n:=64) (m:=51) (z:=4258) (w:=11107) p42043x0_2 p42043x2_4
private theorem r42043 : Mixed 42043 42044 := rect_one (certify (K:=201) (blocks:=115) (s:=(-289)) (t:=15365) (by decide +kernel) s42043x0_2 p42043x0_4 (by decide +kernel))
private theorem g42043 : Mixed 42044 42061 := from_sparse (skip_interval (n:=17) (w:=0x4448081208028081604018080e40098080604) (by decide +kernel))
private theorem s42061x0_1 : Sum (candidate 42061) 1 192 (-1045) := checked (by decide +kernel)
private theorem s42061x1_2 : Sum (candidate 42061) 193 9 782 := checked (by decide +kernel)
private theorem s42061x0_2 : Sum (candidate 42061) 1 201 (-263) := join (a:=1) (n:=192) (m:=9) (z:=(-1045)) (w:=782) s42061x0_1 s42061x1_2
private theorem p42061x0_1 : Sum (page 42061) 0 32 21894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42061x1_2 : Sum (page 42061) 32 32 (-17659) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42061x0_2 : Sum (page 42061) 0 64 4235 := join (a:=0) (n:=32) (m:=32) (z:=21894) (w:=(-17659)) p42061x0_1 p42061x1_2
private theorem p42061x2_3 : Sum (page 42061) 64 32 (-22485) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42061x3_4 : Sum (page 42061) 96 19 33589 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42061x2_4 : Sum (page 42061) 64 51 11104 := join (a:=64) (n:=32) (m:=19) (z:=(-22485)) (w:=33589) p42061x2_3 p42061x3_4
private theorem p42061x0_4 : Sum (page 42061) 0 115 15339 := join (a:=0) (n:=64) (m:=51) (z:=4235) (w:=11104) p42061x0_2 p42061x2_4
private theorem r42061 : Mixed 42061 42062 := rect_one (certify (K:=201) (blocks:=115) (s:=(-263)) (t:=15339) (by decide +kernel) s42061x0_2 p42061x0_4 (by decide +kernel))
private theorem g42061 : Mixed 42062 42071 := from_sparse (skip_interval (n:=9) (w:=0x2018102e02028400602) (by decide +kernel))
private theorem s42071x0_1 : Sum (candidate 42071) 1 192 (-986) := checked (by decide +kernel)
private theorem s42071x1_2 : Sum (candidate 42071) 193 9 768 := checked (by decide +kernel)
private theorem s42071x0_2 : Sum (candidate 42071) 1 201 (-218) := join (a:=1) (n:=192) (m:=9) (z:=(-986)) (w:=768) s42071x0_1 s42071x1_2
private theorem p42071x0_1 : Sum (page 42071) 0 32 21909 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42071x1_2 : Sum (page 42071) 32 32 (-17722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42071x0_2 : Sum (page 42071) 0 64 4187 := join (a:=0) (n:=32) (m:=32) (z:=21909) (w:=(-17722)) p42071x0_1 p42071x1_2
private theorem p42071x2_3 : Sum (page 42071) 64 32 (-22478) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42071x3_4 : Sum (page 42071) 96 19 33585 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42071x2_4 : Sum (page 42071) 64 51 11107 := join (a:=64) (n:=32) (m:=19) (z:=(-22478)) (w:=33585) p42071x2_3 p42071x3_4
private theorem p42071x0_4 : Sum (page 42071) 0 115 15294 := join (a:=0) (n:=64) (m:=51) (z:=4187) (w:=11107) p42071x0_2 p42071x2_4
private theorem r42071 : Mixed 42071 42072 := rect_one (certify (K:=201) (blocks:=115) (s:=(-218)) (t:=15294) (by decide +kernel) s42071x0_2 p42071x0_4 (by decide +kernel))
private theorem g42071 : Mixed 42072 42073 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s42073x0_1 : Sum (candidate 42073) 1 192 (-977) := checked (by decide +kernel)
private theorem s42073x1_2 : Sum (candidate 42073) 193 9 775 := checked (by decide +kernel)
private theorem s42073x0_2 : Sum (candidate 42073) 1 201 (-202) := join (a:=1) (n:=192) (m:=9) (z:=(-977)) (w:=775) s42073x0_1 s42073x1_2
private theorem p42073x0_1 : Sum (page 42073) 0 32 21875 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42073x1_2 : Sum (page 42073) 32 32 (-17710) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42073x0_2 : Sum (page 42073) 0 64 4165 := join (a:=0) (n:=32) (m:=32) (z:=21875) (w:=(-17710)) p42073x0_1 p42073x1_2
private theorem p42073x2_3 : Sum (page 42073) 64 32 (-22473) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42073x3_4 : Sum (page 42073) 96 19 33586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42073x2_4 : Sum (page 42073) 64 51 11113 := join (a:=64) (n:=32) (m:=19) (z:=(-22473)) (w:=33586) p42073x2_3 p42073x3_4
private theorem p42073x0_4 : Sum (page 42073) 0 115 15278 := join (a:=0) (n:=64) (m:=51) (z:=4165) (w:=11113) p42073x0_2 p42073x2_4
private theorem r42073 : Mixed 42073 42074 := rect_one (certify (K:=201) (blocks:=115) (s:=(-202)) (t:=15278) (by decide +kernel) s42073x0_2 p42073x0_4 (by decide +kernel))
private theorem g42073 : Mixed 42074 42083 := from_sparse (skip_interval (n:=9) (w:=0x2018803a02038101202) (by decide +kernel))
private theorem s42083x0_1 : Sum (candidate 42083) 1 192 (-1001) := checked (by decide +kernel)
private theorem s42083x1_2 : Sum (candidate 42083) 193 9 767 := checked (by decide +kernel)
private theorem s42083x0_2 : Sum (candidate 42083) 1 201 (-234) := join (a:=1) (n:=192) (m:=9) (z:=(-1001)) (w:=767) s42083x0_1 s42083x1_2
private theorem p42083x0_1 : Sum (page 42083) 0 32 21881 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42083x1_2 : Sum (page 42083) 32 32 (-17679) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42083x0_2 : Sum (page 42083) 0 64 4202 := join (a:=0) (n:=32) (m:=32) (z:=21881) (w:=(-17679)) p42083x0_1 p42083x1_2
private theorem p42083x2_3 : Sum (page 42083) 64 32 (-22470) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42083x3_4 : Sum (page 42083) 96 19 33578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42083x2_4 : Sum (page 42083) 64 51 11108 := join (a:=64) (n:=32) (m:=19) (z:=(-22470)) (w:=33578) p42083x2_3 p42083x3_4
private theorem p42083x0_4 : Sum (page 42083) 0 115 15310 := join (a:=0) (n:=64) (m:=51) (z:=4202) (w:=11108) p42083x0_2 p42083x2_4
private theorem r42083 : Mixed 42083 42084 := rect_one (certify (K:=201) (blocks:=115) (s:=(-234)) (t:=15310) (by decide +kernel) s42083x0_2 p42083x0_4 (by decide +kernel))
private theorem g42083 : Mixed 42084 42089 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s42089x0_1 : Sum (candidate 42089) 1 192 (-998) := checked (by decide +kernel)
private theorem s42089x1_2 : Sum (candidate 42089) 193 9 757 := checked (by decide +kernel)
private theorem s42089x0_2 : Sum (candidate 42089) 1 201 (-241) := join (a:=1) (n:=192) (m:=9) (z:=(-998)) (w:=757) s42089x0_1 s42089x1_2
private theorem p42089x0_1 : Sum (page 42089) 0 32 21910 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42089x1_2 : Sum (page 42089) 32 32 (-17688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42089x0_2 : Sum (page 42089) 0 64 4222 := join (a:=0) (n:=32) (m:=32) (z:=21910) (w:=(-17688)) p42089x0_1 p42089x1_2
private theorem p42089x2_3 : Sum (page 42089) 64 32 (-22490) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42089x3_4 : Sum (page 42089) 96 19 33585 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42089x2_4 : Sum (page 42089) 64 51 11095 := join (a:=64) (n:=32) (m:=19) (z:=(-22490)) (w:=33585) p42089x2_3 p42089x3_4
private theorem p42089x0_4 : Sum (page 42089) 0 115 15317 := join (a:=0) (n:=64) (m:=51) (z:=4222) (w:=11095) p42089x0_2 p42089x2_4
private theorem r42089 : Mixed 42089 42090 := rect_one (certify (K:=201) (blocks:=115) (s:=(-241)) (t:=15317) (by decide +kernel) s42089x0_2 p42089x0_4 (by decide +kernel))
private theorem g42089 : Mixed 42090 42101 := from_sparse (skip_interval (n:=11) (w:=0x100602058400a020d8106202) (by decide +kernel))
private theorem s42101x0_1 : Sum (candidate 42101) 1 192 (-1020) := checked (by decide +kernel)
private theorem s42101x1_2 : Sum (candidate 42101) 193 9 747 := checked (by decide +kernel)
private theorem s42101x0_2 : Sum (candidate 42101) 1 201 (-273) := join (a:=1) (n:=192) (m:=9) (z:=(-1020)) (w:=747) s42101x0_1 s42101x1_2
private theorem p42101x0_1 : Sum (page 42101) 0 32 21869 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42101x1_2 : Sum (page 42101) 32 32 (-17685) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42101x0_2 : Sum (page 42101) 0 64 4184 := join (a:=0) (n:=32) (m:=32) (z:=21869) (w:=(-17685)) p42101x0_1 p42101x1_2
private theorem p42101x2_3 : Sum (page 42101) 64 32 (-22421) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42101x3_4 : Sum (page 42101) 96 19 33586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42101x2_4 : Sum (page 42101) 64 51 11165 := join (a:=64) (n:=32) (m:=19) (z:=(-22421)) (w:=33586) p42101x2_3 p42101x3_4
private theorem p42101x0_4 : Sum (page 42101) 0 115 15349 := join (a:=0) (n:=64) (m:=51) (z:=4184) (w:=11165) p42101x0_2 p42101x2_4
private theorem r42101 : Mixed 42101 42102 := rect_one (certify (K:=201) (blocks:=115) (s:=(-273)) (t:=15349) (by decide +kernel) s42101x0_2 p42101x0_4 (by decide +kernel))
private theorem g42101 : Mixed 42102 42131 := from_sparse (skip_interval (n:=29) (w:=0x204840ce023e8100602248200e02018100a020ba001202088101a02018208e02) (by decide +kernel))
private theorem s42131x0_1 : Sum (candidate 42131) 1 192 (-1069) := checked (by decide +kernel)
private theorem s42131x1_2 : Sum (candidate 42131) 193 9 719 := checked (by decide +kernel)
private theorem s42131x0_2 : Sum (candidate 42131) 1 201 (-350) := join (a:=1) (n:=192) (m:=9) (z:=(-1069)) (w:=719) s42131x0_1 s42131x1_2
private theorem p42131x0_1 : Sum (page 42131) 0 32 21865 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42131x1_2 : Sum (page 42131) 32 32 (-17527) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42131x0_2 : Sum (page 42131) 0 64 4338 := join (a:=0) (n:=32) (m:=32) (z:=21865) (w:=(-17527)) p42131x0_1 p42131x1_2
private theorem p42131x2_3 : Sum (page 42131) 64 32 (-22501) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42131x3_4 : Sum (page 42131) 96 19 33589 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42131x2_4 : Sum (page 42131) 64 51 11088 := join (a:=64) (n:=32) (m:=19) (z:=(-22501)) (w:=33589) p42131x2_3 p42131x3_4
private theorem p42131x0_4 : Sum (page 42131) 0 115 15426 := join (a:=0) (n:=64) (m:=51) (z:=4338) (w:=11088) p42131x0_2 p42131x2_4
private theorem r42131 : Mixed 42131 42132 := rect_one (certify (K:=201) (blocks:=115) (s:=(-350)) (t:=15426) (by decide +kernel) s42131x0_2 p42131x0_4 (by decide +kernel))
private theorem g42131 : Mixed 42132 42139 := from_sparse (skip_interval (n:=7) (w:=0x83a08018080e04) (by decide +kernel))
private theorem s42139x0_1 : Sum (candidate 42139) 1 192 (-1093) := checked (by decide +kernel)
private theorem s42139x1_2 : Sum (candidate 42139) 193 9 720 := checked (by decide +kernel)
private theorem s42139x0_2 : Sum (candidate 42139) 1 201 (-373) := join (a:=1) (n:=192) (m:=9) (z:=(-1093)) (w:=720) s42139x0_1 s42139x1_2
private theorem p42139x0_1 : Sum (page 42139) 0 32 21890 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42139x1_2 : Sum (page 42139) 32 32 (-17535) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42139x0_2 : Sum (page 42139) 0 64 4355 := join (a:=0) (n:=32) (m:=32) (z:=21890) (w:=(-17535)) p42139x0_1 p42139x1_2
private theorem p42139x2_3 : Sum (page 42139) 64 32 (-22526) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42139x3_4 : Sum (page 42139) 96 19 33620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42139x2_4 : Sum (page 42139) 64 51 11094 := join (a:=64) (n:=32) (m:=19) (z:=(-22526)) (w:=33620) p42139x2_3 p42139x3_4
private theorem p42139x0_4 : Sum (page 42139) 0 115 15449 := join (a:=0) (n:=64) (m:=51) (z:=4355) (w:=11094) p42139x0_2 p42139x2_4
private theorem r42139 : Mixed 42139 42140 := rect_one (certify (K:=201) (blocks:=115) (s:=(-373)) (t:=15449) (by decide +kernel) s42139x0_2 p42139x0_4 (by decide +kernel))
private theorem g42139 : Mixed 42140 42157 := from_sparse (skip_interval (n:=17) (w:=0x40280806081e808e2040d8080a20088080604) (by decide +kernel))
private theorem s42157x0_1 : Sum (candidate 42157) 1 192 (-996) := checked (by decide +kernel)
private theorem s42157x1_2 : Sum (candidate 42157) 193 9 731 := checked (by decide +kernel)
private theorem s42157x0_2 : Sum (candidate 42157) 1 201 (-265) := join (a:=1) (n:=192) (m:=9) (z:=(-996)) (w:=731) s42157x0_1 s42157x1_2
private theorem p42157x0_1 : Sum (page 42157) 0 32 21818 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42157x1_2 : Sum (page 42157) 32 32 (-17638) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42157x0_2 : Sum (page 42157) 0 64 4180 := join (a:=0) (n:=32) (m:=32) (z:=21818) (w:=(-17638)) p42157x0_1 p42157x1_2
private theorem p42157x2_3 : Sum (page 42157) 64 32 (-22480) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42157x3_4 : Sum (page 42157) 96 19 33641 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42157x2_4 : Sum (page 42157) 64 51 11161 := join (a:=64) (n:=32) (m:=19) (z:=(-22480)) (w:=33641) p42157x2_3 p42157x3_4
private theorem p42157x0_4 : Sum (page 42157) 0 115 15341 := join (a:=0) (n:=64) (m:=51) (z:=4180) (w:=11161) p42157x0_2 p42157x2_4
private theorem r42157 : Mixed 42157 42158 := rect_one (certify (K:=201) (blocks:=115) (s:=(-265)) (t:=15341) (by decide +kernel) s42157x0_2 p42157x0_4 (by decide +kernel))
private theorem g42157 : Mixed 42158 42169 := from_sparse (skip_interval (n:=11) (w:=0x212a02048101602038400602) (by decide +kernel))
private theorem s42169x0_1 : Sum (candidate 42169) 1 192 (-957) := checked (by decide +kernel)
private theorem s42169x1_2 : Sum (candidate 42169) 193 9 778 := checked (by decide +kernel)
private theorem s42169x0_2 : Sum (candidate 42169) 1 201 (-179) := join (a:=1) (n:=192) (m:=9) (z:=(-957)) (w:=778) s42169x0_1 s42169x1_2
private theorem p42169x0_1 : Sum (page 42169) 0 32 21789 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42169x1_2 : Sum (page 42169) 32 32 (-17654) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42169x0_2 : Sum (page 42169) 0 64 4135 := join (a:=0) (n:=32) (m:=32) (z:=21789) (w:=(-17654)) p42169x0_1 p42169x1_2
private theorem p42169x2_3 : Sum (page 42169) 64 32 (-22492) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42169x3_4 : Sum (page 42169) 96 19 33612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42169x2_4 : Sum (page 42169) 64 51 11120 := join (a:=64) (n:=32) (m:=19) (z:=(-22492)) (w:=33612) p42169x2_3 p42169x3_4
private theorem p42169x0_4 : Sum (page 42169) 0 115 15255 := join (a:=0) (n:=64) (m:=51) (z:=4135) (w:=11120) p42169x0_2 p42169x2_4
private theorem r42169 : Mixed 42169 42170 := rect_one (certify (K:=201) (blocks:=115) (s:=(-179)) (t:=15255) (by decide +kernel) s42169x0_2 p42169x0_4 (by decide +kernel))
private theorem g42169 : Mixed 42170 42179 := from_sparse (skip_interval (n:=9) (w:=0x20190032025a8100602) (by decide +kernel))
private theorem s42179x0_1 : Sum (candidate 42179) 1 192 (-1024) := checked (by decide +kernel)
private theorem s42179x1_2 : Sum (candidate 42179) 193 9 796 := checked (by decide +kernel)
private theorem s42179x0_2 : Sum (candidate 42179) 1 201 (-228) := join (a:=1) (n:=192) (m:=9) (z:=(-1024)) (w:=796) s42179x0_1 s42179x1_2
private theorem p42179x0_1 : Sum (page 42179) 0 32 21884 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42179x1_2 : Sum (page 42179) 32 32 (-17729) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42179x0_2 : Sum (page 42179) 0 64 4155 := join (a:=0) (n:=32) (m:=32) (z:=21884) (w:=(-17729)) p42179x0_1 p42179x1_2
private theorem p42179x2_3 : Sum (page 42179) 64 32 (-22450) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42179x3_4 : Sum (page 42179) 96 19 33599 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42179x2_4 : Sum (page 42179) 64 51 11149 := join (a:=64) (n:=32) (m:=19) (z:=(-22450)) (w:=33599) p42179x2_3 p42179x3_4
private theorem p42179x0_4 : Sum (page 42179) 0 115 15304 := join (a:=0) (n:=64) (m:=51) (z:=4155) (w:=11149) p42179x0_2 p42179x2_4
private theorem r42179 : Mixed 42179 42180 := rect_one (certify (K:=201) (blocks:=115) (s:=(-228)) (t:=15304) (by decide +kernel) s42179x0_2 p42179x0_4 (by decide +kernel))
private theorem g42179 : Mixed 42180 42181 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s42181x0_1 : Sum (candidate 42181) 1 192 (-991) := checked (by decide +kernel)
private theorem s42181x1_2 : Sum (candidate 42181) 193 9 798 := checked (by decide +kernel)
private theorem s42181x0_2 : Sum (candidate 42181) 1 201 (-193) := join (a:=1) (n:=192) (m:=9) (z:=(-991)) (w:=798) s42181x0_1 s42181x1_2
private theorem p42181x0_1 : Sum (page 42181) 0 32 21876 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42181x1_2 : Sum (page 42181) 32 32 (-17708) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42181x0_2 : Sum (page 42181) 0 64 4168 := join (a:=0) (n:=32) (m:=32) (z:=21876) (w:=(-17708)) p42181x0_1 p42181x1_2
private theorem p42181x2_3 : Sum (page 42181) 64 32 (-22474) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42181x3_4 : Sum (page 42181) 96 19 33575 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42181x2_4 : Sum (page 42181) 64 51 11101 := join (a:=64) (n:=32) (m:=19) (z:=(-22474)) (w:=33575) p42181x2_3 p42181x3_4
private theorem p42181x0_4 : Sum (page 42181) 0 115 15269 := join (a:=0) (n:=64) (m:=51) (z:=4168) (w:=11101) p42181x0_2 p42181x2_4
private theorem r42181 : Mixed 42181 42182 := rect_one (certify (K:=201) (blocks:=115) (s:=(-193)) (t:=15269) (by decide +kernel) s42181x0_2 p42181x0_4 (by decide +kernel))
private theorem g42181 : Mixed 42182 42187 := from_sparse (skip_interval (n:=5) (w:=0x2028201202) (by decide +kernel))
private theorem s42187x0_1 : Sum (candidate 42187) 1 192 (-1001) := checked (by decide +kernel)
private theorem s42187x1_2 : Sum (candidate 42187) 193 9 798 := checked (by decide +kernel)
private theorem s42187x0_2 : Sum (candidate 42187) 1 201 (-203) := join (a:=1) (n:=192) (m:=9) (z:=(-1001)) (w:=798) s42187x0_1 s42187x1_2
private theorem p42187x0_1 : Sum (page 42187) 0 32 21830 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42187x1_2 : Sum (page 42187) 32 32 (-17673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42187x0_2 : Sum (page 42187) 0 64 4157 := join (a:=0) (n:=32) (m:=32) (z:=21830) (w:=(-17673)) p42187x0_1 p42187x1_2
private theorem p42187x2_3 : Sum (page 42187) 64 32 (-22443) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42187x3_4 : Sum (page 42187) 96 19 33565 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42187x2_4 : Sum (page 42187) 64 51 11122 := join (a:=64) (n:=32) (m:=19) (z:=(-22443)) (w:=33565) p42187x2_3 p42187x3_4
private theorem p42187x0_4 : Sum (page 42187) 0 115 15279 := join (a:=0) (n:=64) (m:=51) (z:=4157) (w:=11122) p42187x0_2 p42187x2_4
private theorem r42187 : Mixed 42187 42188 := rect_one (certify (K:=201) (blocks:=115) (s:=(-203)) (t:=15279) (by decide +kernel) s42187x0_2 p42187x0_4 (by decide +kernel))
private theorem g42187 : Mixed 42188 42193 := from_sparse (skip_interval (n:=5) (w:=0x100f8080604) (by decide +kernel))
private theorem s42193x0_1 : Sum (candidate 42193) 1 192 (-1027) := checked (by decide +kernel)
private theorem s42193x1_2 : Sum (candidate 42193) 193 9 776 := checked (by decide +kernel)
private theorem s42193x0_2 : Sum (candidate 42193) 1 201 (-251) := join (a:=1) (n:=192) (m:=9) (z:=(-1027)) (w:=776) s42193x0_1 s42193x1_2
private theorem p42193x0_1 : Sum (page 42193) 0 32 21849 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42193x1_2 : Sum (page 42193) 32 32 (-17607) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42193x0_2 : Sum (page 42193) 0 64 4242 := join (a:=0) (n:=32) (m:=32) (z:=21849) (w:=(-17607)) p42193x0_1 p42193x1_2
private theorem p42193x2_3 : Sum (page 42193) 64 32 (-22468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42193x3_4 : Sum (page 42193) 96 19 33553 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42193x2_4 : Sum (page 42193) 64 51 11085 := join (a:=64) (n:=32) (m:=19) (z:=(-22468)) (w:=33553) p42193x2_3 p42193x3_4
private theorem p42193x0_4 : Sum (page 42193) 0 115 15327 := join (a:=0) (n:=64) (m:=51) (z:=4242) (w:=11085) p42193x0_2 p42193x2_4
private theorem r42193 : Mixed 42193 42194 := rect_one (certify (K:=201) (blocks:=115) (s:=(-251)) (t:=15327) (by decide +kernel) s42193x0_2 p42193x0_4 (by decide +kernel))
private theorem g42193 : Mixed 42194 42197 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s42197x0_1 : Sum (candidate 42197) 1 192 (-1045) := checked (by decide +kernel)
private theorem s42197x1_2 : Sum (candidate 42197) 193 9 784 := checked (by decide +kernel)
private theorem s42197x0_2 : Sum (candidate 42197) 1 201 (-261) := join (a:=1) (n:=192) (m:=9) (z:=(-1045)) (w:=784) s42197x0_1 s42197x1_2
private theorem p42197x0_1 : Sum (page 42197) 0 32 21807 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42197x1_2 : Sum (page 42197) 32 32 (-17586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42197x0_2 : Sum (page 42197) 0 64 4221 := join (a:=0) (n:=32) (m:=32) (z:=21807) (w:=(-17586)) p42197x0_1 p42197x1_2
private theorem p42197x2_3 : Sum (page 42197) 64 32 (-22420) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42197x3_4 : Sum (page 42197) 96 19 33536 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42197x2_4 : Sum (page 42197) 64 51 11116 := join (a:=64) (n:=32) (m:=19) (z:=(-22420)) (w:=33536) p42197x2_3 p42197x3_4
private theorem p42197x0_4 : Sum (page 42197) 0 115 15337 := join (a:=0) (n:=64) (m:=51) (z:=4221) (w:=11116) p42197x0_2 p42197x2_4
private theorem r42197 : Mixed 42197 42198 := rect_one (certify (K:=201) (blocks:=115) (s:=(-261)) (t:=15337) (by decide +kernel) s42197x0_2 p42197x0_4 (by decide +kernel))
private theorem g42197 : Mixed 42198 42209 := from_sparse (skip_interval (n:=11) (w:=0x800602028100e02288202602) (by decide +kernel))
private theorem s42209x0_1 : Sum (candidate 42209) 1 192 (-1112) := checked (by decide +kernel)
private theorem s42209x1_2 : Sum (candidate 42209) 193 9 798 := checked (by decide +kernel)
private theorem s42209x0_2 : Sum (candidate 42209) 1 201 (-314) := join (a:=1) (n:=192) (m:=9) (z:=(-1112)) (w:=798) s42209x0_1 s42209x1_2
private theorem p42209x0_1 : Sum (page 42209) 0 32 21811 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42209x1_2 : Sum (page 42209) 32 32 (-17546) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42209x0_2 : Sum (page 42209) 0 64 4265 := join (a:=0) (n:=32) (m:=32) (z:=21811) (w:=(-17546)) p42209x0_1 p42209x1_2
private theorem p42209x2_3 : Sum (page 42209) 64 32 (-22391) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42209x3_4 : Sum (page 42209) 96 19 33516 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42209x2_4 : Sum (page 42209) 64 51 11125 := join (a:=64) (n:=32) (m:=19) (z:=(-22391)) (w:=33516) p42209x2_3 p42209x3_4
private theorem p42209x0_4 : Sum (page 42209) 0 115 15390 := join (a:=0) (n:=64) (m:=51) (z:=4265) (w:=11125) p42209x0_2 p42209x2_4
private theorem r42209 : Mixed 42209 42210 := rect_one (certify (K:=201) (blocks:=115) (s:=(-314)) (t:=15390) (by decide +kernel) s42209x0_2 p42209x0_4 (by decide +kernel))
private theorem g42209 : Mixed 42210 42221 := from_sparse (skip_interval (n:=11) (w:=0x101202038200a02018101a02) (by decide +kernel))
private theorem s42221x0_1 : Sum (candidate 42221) 1 192 (-1053) := checked (by decide +kernel)
private theorem s42221x1_2 : Sum (candidate 42221) 193 9 801 := checked (by decide +kernel)
private theorem s42221x0_2 : Sum (candidate 42221) 1 201 (-252) := join (a:=1) (n:=192) (m:=9) (z:=(-1053)) (w:=801) s42221x0_1 s42221x1_2
private theorem p42221x0_1 : Sum (page 42221) 0 32 21799 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42221x1_2 : Sum (page 42221) 32 32 (-17547) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42221x0_2 : Sum (page 42221) 0 64 4252 := join (a:=0) (n:=32) (m:=32) (z:=21799) (w:=(-17547)) p42221x0_1 p42221x1_2
private theorem p42221x2_3 : Sum (page 42221) 64 32 (-22418) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42221x3_4 : Sum (page 42221) 96 19 33494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42221x2_4 : Sum (page 42221) 64 51 11076 := join (a:=64) (n:=32) (m:=19) (z:=(-22418)) (w:=33494) p42221x2_3 p42221x3_4
private theorem p42221x0_4 : Sum (page 42221) 0 115 15328 := join (a:=0) (n:=64) (m:=51) (z:=4252) (w:=11076) p42221x0_2 p42221x2_4
private theorem r42221 : Mixed 42221 42222 := rect_one (certify (K:=201) (blocks:=115) (s:=(-252)) (t:=15328) (by decide +kernel) s42221x0_2 p42221x0_4 (by decide +kernel))
private theorem g42221 : Mixed 42222 42223 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s42223x0_1 : Sum (candidate 42223) 1 192 (-1092) := checked (by decide +kernel)
private theorem s42223x1_2 : Sum (candidate 42223) 193 9 801 := checked (by decide +kernel)
private theorem s42223x0_2 : Sum (candidate 42223) 1 201 (-291) := join (a:=1) (n:=192) (m:=9) (z:=(-1092)) (w:=801) s42223x0_1 s42223x1_2
private theorem p42223x0_1 : Sum (page 42223) 0 32 21800 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42223x1_2 : Sum (page 42223) 32 32 (-17520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42223x0_2 : Sum (page 42223) 0 64 4280 := join (a:=0) (n:=32) (m:=32) (z:=21800) (w:=(-17520)) p42223x0_1 p42223x1_2
private theorem p42223x2_3 : Sum (page 42223) 64 32 (-22414) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42223x3_4 : Sum (page 42223) 96 19 33501 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42223x2_4 : Sum (page 42223) 64 51 11087 := join (a:=64) (n:=32) (m:=19) (z:=(-22414)) (w:=33501) p42223x2_3 p42223x3_4
private theorem p42223x0_4 : Sum (page 42223) 0 115 15367 := join (a:=0) (n:=64) (m:=51) (z:=4280) (w:=11087) p42223x0_2 p42223x2_4
private theorem r42223 : Mixed 42223 42224 := rect_one (certify (K:=201) (blocks:=115) (s:=(-291)) (t:=15367) (by decide +kernel) s42223x0_2 p42223x0_4 (by decide +kernel))
private theorem g42223 : Mixed 42224 42227 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s42227x0_1 : Sum (candidate 42227) 1 192 (-1060) := checked (by decide +kernel)
private theorem s42227x1_2 : Sum (candidate 42227) 193 9 797 := checked (by decide +kernel)
private theorem s42227x0_2 : Sum (candidate 42227) 1 201 (-263) := join (a:=1) (n:=192) (m:=9) (z:=(-1060)) (w:=797) s42227x0_1 s42227x1_2
private theorem p42227x0_1 : Sum (page 42227) 0 32 21803 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42227x1_2 : Sum (page 42227) 32 32 (-17535) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42227x0_2 : Sum (page 42227) 0 64 4268 := join (a:=0) (n:=32) (m:=32) (z:=21803) (w:=(-17535)) p42227x0_1 p42227x1_2
private theorem p42227x2_3 : Sum (page 42227) 64 32 (-22425) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42227x3_4 : Sum (page 42227) 96 19 33496 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42227x2_4 : Sum (page 42227) 64 51 11071 := join (a:=64) (n:=32) (m:=19) (z:=(-22425)) (w:=33496) p42227x2_3 p42227x3_4
private theorem p42227x0_4 : Sum (page 42227) 0 115 15339 := join (a:=0) (n:=64) (m:=51) (z:=4268) (w:=11071) p42227x0_2 p42227x2_4
private theorem r42227 : Mixed 42227 42228 := rect_one (certify (K:=201) (blocks:=115) (s:=(-263)) (t:=15339) (by decide +kernel) s42227x0_2 p42227x0_4 (by decide +kernel))
private theorem g42227 : Mixed 42228 42239 := from_sparse (skip_interval (n:=11) (w:=0x81204028093a0801808f204) (by decide +kernel))
private theorem s42239x0_1 : Sum (candidate 42239) 1 192 (-1001) := checked (by decide +kernel)
private theorem s42239x1_2 : Sum (candidate 42239) 193 9 789 := checked (by decide +kernel)
private theorem s42239x0_2 : Sum (candidate 42239) 1 201 (-212) := join (a:=1) (n:=192) (m:=9) (z:=(-1001)) (w:=789) s42239x0_1 s42239x1_2
private theorem p42239x0_1 : Sum (page 42239) 0 32 21795 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42239x1_2 : Sum (page 42239) 32 32 (-17522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42239x0_2 : Sum (page 42239) 0 64 4273 := join (a:=0) (n:=32) (m:=32) (z:=21795) (w:=(-17522)) p42239x0_1 p42239x1_2
private theorem p42239x2_3 : Sum (page 42239) 64 32 (-22424) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42239x3_4 : Sum (page 42239) 96 19 33439 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42239x2_4 : Sum (page 42239) 64 51 11015 := join (a:=64) (n:=32) (m:=19) (z:=(-22424)) (w:=33439) p42239x2_3 p42239x3_4
private theorem p42239x0_4 : Sum (page 42239) 0 115 15288 := join (a:=0) (n:=64) (m:=51) (z:=4273) (w:=11015) p42239x0_2 p42239x2_4
private theorem r42239 : Mixed 42239 42240 := rect_one (certify (K:=201) (blocks:=115) (s:=(-212)) (t:=15288) (by decide +kernel) s42239x0_2 p42239x0_4 (by decide +kernel))
private theorem g42239 : Mixed 42240 42257 := from_sparse (skip_interval (n:=17) (w:=0x100d8083a04058080608298080a04018086aa5) (by decide +kernel))
private theorem s42257x0_1 : Sum (candidate 42257) 1 192 (-997) := checked (by decide +kernel)
private theorem s42257x1_2 : Sum (candidate 42257) 193 10 874 := checked (by decide +kernel)
private theorem s42257x0_2 : Sum (candidate 42257) 1 202 (-123) := join (a:=1) (n:=192) (m:=10) (z:=(-997)) (w:=874) s42257x0_1 s42257x1_2
private theorem p42257x0_1 : Sum (page 42257) 0 32 21795 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42257x1_2 : Sum (page 42257) 32 32 (-17497) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42257x0_2 : Sum (page 42257) 0 64 4298 := join (a:=0) (n:=32) (m:=32) (z:=21795) (w:=(-17497)) p42257x0_1 p42257x1_2
private theorem p42257x2_3 : Sum (page 42257) 64 32 (-22421) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42257x3_4 : Sum (page 42257) 96 18 38447 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42257x2_4 : Sum (page 42257) 64 50 16026 := join (a:=64) (n:=32) (m:=18) (z:=(-22421)) (w:=38447) p42257x2_3 p42257x3_4
private theorem p42257x0_4 : Sum (page 42257) 0 114 20324 := join (a:=0) (n:=64) (m:=50) (z:=4298) (w:=16026) p42257x0_2 p42257x2_4
private theorem r42257 : Mixed 42257 42258 := rect_one (certify (K:=202) (blocks:=114) (s:=(-123)) (t:=20324) (by decide +kernel) s42257x0_2 p42257x0_4 (by decide +kernel))
private theorem g42257 : Mixed 42258 42281 := from_sparse (skip_interval (n:=23) (w:=0x200602218103202048805202158100602028201a02018100e02) (by decide +kernel))
private theorem s42281x0_1 : Sum (candidate 42281) 1 192 (-921) := checked (by decide +kernel)
private theorem s42281x1_2 : Sum (candidate 42281) 193 10 897 := checked (by decide +kernel)
private theorem s42281x0_2 : Sum (candidate 42281) 1 202 (-24) := join (a:=1) (n:=192) (m:=10) (z:=(-921)) (w:=897) s42281x0_1 s42281x1_2
private theorem p42281x0_1 : Sum (page 42281) 0 32 21794 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42281x1_2 : Sum (page 42281) 32 32 (-17642) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42281x0_2 : Sum (page 42281) 0 64 4152 := join (a:=0) (n:=32) (m:=32) (z:=21794) (w:=(-17642)) p42281x0_1 p42281x1_2
private theorem p42281x2_3 : Sum (page 42281) 64 32 (-22388) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42281x3_4 : Sum (page 42281) 96 18 38461 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42281x2_4 : Sum (page 42281) 64 50 16073 := join (a:=64) (n:=32) (m:=18) (z:=(-22388)) (w:=38461) p42281x2_3 p42281x3_4
private theorem p42281x0_4 : Sum (page 42281) 0 114 20225 := join (a:=0) (n:=64) (m:=50) (z:=4152) (w:=16073) p42281x0_2 p42281x2_4
private theorem r42281 : Mixed 42281 42282 := rect_one (certify (K:=202) (blocks:=114) (s:=(-24)) (t:=20225) (by decide +kernel) s42281x0_2 p42281x0_4 (by decide +kernel))
private theorem g42281 : Mixed 42282 42283 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s42283x0_1 : Sum (candidate 42283) 1 192 (-885) := checked (by decide +kernel)
private theorem s42283x1_2 : Sum (candidate 42283) 193 10 893 := checked (by decide +kernel)
private theorem s42283x0_2 : Sum (candidate 42283) 1 202 8 := join (a:=1) (n:=192) (m:=10) (z:=(-885)) (w:=893) s42283x0_1 s42283x1_2
private theorem p42283x0_1 : Sum (page 42283) 0 32 21744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42283x1_2 : Sum (page 42283) 32 32 (-17652) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42283x0_2 : Sum (page 42283) 0 64 4092 := join (a:=0) (n:=32) (m:=32) (z:=21744) (w:=(-17652)) p42283x0_1 p42283x1_2
private theorem p42283x2_3 : Sum (page 42283) 64 32 (-22356) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42283x3_4 : Sum (page 42283) 96 18 38457 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42283x2_4 : Sum (page 42283) 64 50 16101 := join (a:=64) (n:=32) (m:=18) (z:=(-22356)) (w:=38457) p42283x2_3 p42283x3_4
private theorem p42283x0_4 : Sum (page 42283) 0 114 20193 := join (a:=0) (n:=64) (m:=50) (z:=4092) (w:=16101) p42283x0_2 p42283x2_4
private theorem r42283 : Mixed 42283 42284 := rect_one (certify (K:=202) (blocks:=114) (s:=8) (t:=20193) (by decide +kernel) s42283x0_2 p42283x0_4 (by decide +kernel))
private theorem g42283 : Mixed 42284 42293 := from_sparse (skip_interval (n:=9) (w:=0x4048081a10188080604) (by decide +kernel))
private theorem s42293x0_1 : Sum (candidate 42293) 1 192 (-857) := checked (by decide +kernel)
private theorem s42293x1_2 : Sum (candidate 42293) 193 10 890 := checked (by decide +kernel)
private theorem s42293x0_2 : Sum (candidate 42293) 1 202 33 := join (a:=1) (n:=192) (m:=10) (z:=(-857)) (w:=890) s42293x0_1 s42293x1_2
private theorem p42293x0_1 : Sum (page 42293) 0 32 21787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42293x1_2 : Sum (page 42293) 32 32 (-17646) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42293x0_2 : Sum (page 42293) 0 64 4141 := join (a:=0) (n:=32) (m:=32) (z:=21787) (w:=(-17646)) p42293x0_1 p42293x1_2
private theorem p42293x2_3 : Sum (page 42293) 64 32 (-22392) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42293x3_4 : Sum (page 42293) 96 18 38419 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42293x2_4 : Sum (page 42293) 64 50 16027 := join (a:=64) (n:=32) (m:=18) (z:=(-22392)) (w:=38419) p42293x2_3 p42293x3_4
private theorem p42293x0_4 : Sum (page 42293) 0 114 20168 := join (a:=0) (n:=64) (m:=50) (z:=4141) (w:=16027) p42293x0_2 p42293x2_4
private theorem r42293 : Mixed 42293 42294 := rect_one (certify (K:=202) (blocks:=114) (s:=33) (t:=20168) (by decide +kernel) s42293x0_2 p42293x0_4 (by decide +kernel))
private theorem g42293 : Mixed 42294 42299 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s42299x0_1 : Sum (candidate 42299) 1 192 (-966) := checked (by decide +kernel)
private theorem s42299x1_2 : Sum (candidate 42299) 193 10 909 := checked (by decide +kernel)
private theorem s42299x0_2 : Sum (candidate 42299) 1 202 (-57) := join (a:=1) (n:=192) (m:=10) (z:=(-966)) (w:=909) s42299x0_1 s42299x1_2
private theorem p42299x0_1 : Sum (page 42299) 0 32 21789 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42299x1_2 : Sum (page 42299) 32 32 (-17575) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42299x0_2 : Sum (page 42299) 0 64 4214 := join (a:=0) (n:=32) (m:=32) (z:=21789) (w:=(-17575)) p42299x0_1 p42299x1_2
private theorem p42299x2_3 : Sum (page 42299) 64 32 (-22387) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42299x3_4 : Sum (page 42299) 96 18 38431 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42299x2_4 : Sum (page 42299) 64 50 16044 := join (a:=64) (n:=32) (m:=18) (z:=(-22387)) (w:=38431) p42299x2_3 p42299x3_4
private theorem p42299x0_4 : Sum (page 42299) 0 114 20258 := join (a:=0) (n:=64) (m:=50) (z:=4214) (w:=16044) p42299x0_2 p42299x2_4
private theorem r42299 : Mixed 42299 42300 := rect_one (certify (K:=202) (blocks:=114) (s:=(-57)) (t:=20258) (by decide +kernel) s42299x0_2 p42299x0_4 (by decide +kernel))
private theorem g42299 : Mixed 42300 42307 := from_sparse (skip_interval (n:=7) (w:=0x80a40018080e04) (by decide +kernel))
private theorem s42307x0_1 : Sum (candidate 42307) 1 192 (-981) := checked (by decide +kernel)
private theorem s42307x1_2 : Sum (candidate 42307) 193 10 899 := checked (by decide +kernel)
private theorem s42307x0_2 : Sum (candidate 42307) 1 202 (-82) := join (a:=1) (n:=192) (m:=10) (z:=(-981)) (w:=899) s42307x0_1 s42307x1_2
private theorem p42307x0_1 : Sum (page 42307) 0 32 21799 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42307x1_2 : Sum (page 42307) 32 32 (-17566) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42307x0_2 : Sum (page 42307) 0 64 4233 := join (a:=0) (n:=32) (m:=32) (z:=21799) (w:=(-17566)) p42307x0_1 p42307x1_2
private theorem p42307x2_3 : Sum (page 42307) 64 32 (-22388) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42307x3_4 : Sum (page 42307) 96 18 38438 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42307x2_4 : Sum (page 42307) 64 50 16050 := join (a:=64) (n:=32) (m:=18) (z:=(-22388)) (w:=38438) p42307x2_3 p42307x3_4
private theorem p42307x0_4 : Sum (page 42307) 0 114 20283 := join (a:=0) (n:=64) (m:=50) (z:=4233) (w:=16050) p42307x0_2 p42307x2_4
private theorem r42307 : Mixed 42307 42308 := rect_one (certify (K:=202) (blocks:=114) (s:=(-82)) (t:=20283) (by decide +kernel) s42307x0_2 p42307x0_4 (by decide +kernel))
private theorem g42307 : Mixed 42308 42323 := from_sparse (skip_interval (n:=15) (w:=0x806103280816040180822080e8083604) (by decide +kernel))
private theorem s42323x0_1 : Sum (candidate 42323) 1 192 (-1026) := checked (by decide +kernel)
private theorem s42323x1_2 : Sum (candidate 42323) 193 10 884 := checked (by decide +kernel)
private theorem s42323x0_2 : Sum (candidate 42323) 1 202 (-142) := join (a:=1) (n:=192) (m:=10) (z:=(-1026)) (w:=884) s42323x0_1 s42323x1_2
private theorem p42323x0_1 : Sum (page 42323) 0 32 21742 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42323x1_2 : Sum (page 42323) 32 32 (-17503) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42323x0_2 : Sum (page 42323) 0 64 4239 := join (a:=0) (n:=32) (m:=32) (z:=21742) (w:=(-17503)) p42323x0_1 p42323x1_2
private theorem p42323x2_3 : Sum (page 42323) 64 32 (-22352) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42323x3_4 : Sum (page 42323) 96 18 38456 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42323x2_4 : Sum (page 42323) 64 50 16104 := join (a:=64) (n:=32) (m:=18) (z:=(-22352)) (w:=38456) p42323x2_3 p42323x3_4
private theorem p42323x0_4 : Sum (page 42323) 0 114 20343 := join (a:=0) (n:=64) (m:=50) (z:=4239) (w:=16104) p42323x0_2 p42323x2_4
private theorem r42323 : Mixed 42323 42324 := rect_one (certify (K:=202) (blocks:=114) (s:=(-142)) (t:=20343) (by decide +kernel) s42323x0_2 p42323x0_4 (by decide +kernel))
private theorem g42323 : Mixed 42324 42331 := from_sparse (skip_interval (n:=7) (w:=0x80e08048083204) (by decide +kernel))
private theorem s42331x0_1 : Sum (candidate 42331) 1 192 (-1025) := checked (by decide +kernel)
private theorem s42331x1_2 : Sum (candidate 42331) 193 10 878 := checked (by decide +kernel)
private theorem s42331x0_2 : Sum (candidate 42331) 1 202 (-147) := join (a:=1) (n:=192) (m:=10) (z:=(-1025)) (w:=878) s42331x0_1 s42331x1_2
private theorem p42331x0_1 : Sum (page 42331) 0 32 21710 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42331x1_2 : Sum (page 42331) 32 32 (-17477) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42331x0_2 : Sum (page 42331) 0 64 4233 := join (a:=0) (n:=32) (m:=32) (z:=21710) (w:=(-17477)) p42331x0_1 p42331x1_2
private theorem p42331x2_3 : Sum (page 42331) 64 32 (-22335) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42331x3_4 : Sum (page 42331) 96 18 38450 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42331x2_4 : Sum (page 42331) 64 50 16115 := join (a:=64) (n:=32) (m:=18) (z:=(-22335)) (w:=38450) p42331x2_3 p42331x3_4
private theorem p42331x0_4 : Sum (page 42331) 0 114 20348 := join (a:=0) (n:=64) (m:=50) (z:=4233) (w:=16115) p42331x0_2 p42331x2_4
private theorem r42331 : Mixed 42331 42332 := rect_one (certify (K:=202) (blocks:=114) (s:=(-147)) (t:=20348) (by decide +kernel) s42331x0_2 p42331x0_4 (by decide +kernel))
private theorem g42331 : Mixed 42332 42337 := from_sparse (skip_interval (n:=5) (w:=0x20028080604) (by decide +kernel))
private theorem s42337x0_1 : Sum (candidate 42337) 1 192 (-1047) := checked (by decide +kernel)
private theorem s42337x1_2 : Sum (candidate 42337) 193 10 883 := checked (by decide +kernel)
private theorem s42337x0_2 : Sum (candidate 42337) 1 202 (-164) := join (a:=1) (n:=192) (m:=10) (z:=(-1047)) (w:=883) s42337x0_1 s42337x1_2
private theorem p42337x0_1 : Sum (page 42337) 0 32 21722 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42337x1_2 : Sum (page 42337) 32 32 (-17461) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42337x0_2 : Sum (page 42337) 0 64 4261 := join (a:=0) (n:=32) (m:=32) (z:=21722) (w:=(-17461)) p42337x0_1 p42337x1_2
private theorem p42337x2_3 : Sum (page 42337) 64 32 (-22372) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42337x3_4 : Sum (page 42337) 96 18 38476 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42337x2_4 : Sum (page 42337) 64 50 16104 := join (a:=64) (n:=32) (m:=18) (z:=(-22372)) (w:=38476) p42337x2_3 p42337x3_4
private theorem p42337x0_4 : Sum (page 42337) 0 114 20365 := join (a:=0) (n:=64) (m:=50) (z:=4261) (w:=16104) p42337x0_2 p42337x2_4
private theorem r42337 : Mixed 42337 42338 := rect_one (certify (K:=202) (blocks:=114) (s:=(-164)) (t:=20365) (by decide +kernel) s42337x0_2 p42337x0_4 (by decide +kernel))
private theorem g42337 : Mixed 42338 42349 := from_sparse (skip_interval (n:=11) (w:=0x102202048200e02068100602) (by decide +kernel))
private theorem s42349x0_1 : Sum (candidate 42349) 1 192 (-1045) := checked (by decide +kernel)
private theorem s42349x1_2 : Sum (candidate 42349) 193 10 889 := checked (by decide +kernel)
private theorem s42349x0_2 : Sum (candidate 42349) 1 202 (-156) := join (a:=1) (n:=192) (m:=10) (z:=(-1045)) (w:=889) s42349x0_1 s42349x1_2
private theorem p42349x0_1 : Sum (page 42349) 0 32 21768 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42349x1_2 : Sum (page 42349) 32 32 (-17482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42349x0_2 : Sum (page 42349) 0 64 4286 := join (a:=0) (n:=32) (m:=32) (z:=21768) (w:=(-17482)) p42349x0_1 p42349x1_2
private theorem p42349x2_3 : Sum (page 42349) 64 32 (-22385) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42349x3_4 : Sum (page 42349) 96 18 38456 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42349x2_4 : Sum (page 42349) 64 50 16071 := join (a:=64) (n:=32) (m:=18) (z:=(-22385)) (w:=38456) p42349x2_3 p42349x3_4
private theorem p42349x0_4 : Sum (page 42349) 0 114 20357 := join (a:=0) (n:=64) (m:=50) (z:=4286) (w:=16071) p42349x0_2 p42349x2_4
private theorem r42349 : Mixed 42349 42350 := rect_one (certify (K:=202) (blocks:=114) (s:=(-156)) (t:=20357) (by decide +kernel) s42349x0_2 p42349x0_4 (by decide +kernel))
private theorem g42349 : Mixed 42350 42359 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02148400602) (by decide +kernel))
private theorem s42359x0_1 : Sum (candidate 42359) 1 192 (-1068) := checked (by decide +kernel)
private theorem s42359x1_2 : Sum (candidate 42359) 193 10 880 := checked (by decide +kernel)
private theorem s42359x0_2 : Sum (candidate 42359) 1 202 (-188) := join (a:=1) (n:=192) (m:=10) (z:=(-1068)) (w:=880) s42359x0_1 s42359x1_2
private theorem p42359x0_1 : Sum (page 42359) 0 32 21719 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42359x1_2 : Sum (page 42359) 32 32 (-17509) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42359x0_2 : Sum (page 42359) 0 64 4210 := join (a:=0) (n:=32) (m:=32) (z:=21719) (w:=(-17509)) p42359x0_1 p42359x1_2
private theorem p42359x2_3 : Sum (page 42359) 64 32 (-22310) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42359x3_4 : Sum (page 42359) 96 18 38489 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42359x2_4 : Sum (page 42359) 64 50 16179 := join (a:=64) (n:=32) (m:=18) (z:=(-22310)) (w:=38489) p42359x2_3 p42359x3_4
private theorem p42359x0_4 : Sum (page 42359) 0 114 20389 := join (a:=0) (n:=64) (m:=50) (z:=4210) (w:=16179) p42359x0_2 p42359x2_4
private theorem r42359 : Mixed 42359 42360 := rect_one (certify (K:=202) (blocks:=114) (s:=(-188)) (t:=20389) (by decide +kernel) s42359x0_2 p42359x0_4 (by decide +kernel))
private theorem g42359 : Mixed 42360 42373 := from_sparse (skip_interval (n:=13) (w:=0x4038080680068080a04288081608) (by decide +kernel))
private theorem s42373x0_1 : Sum (candidate 42373) 1 192 (-996) := checked (by decide +kernel)
private theorem s42373x1_2 : Sum (candidate 42373) 193 10 891 := checked (by decide +kernel)
private theorem s42373x0_2 : Sum (candidate 42373) 1 202 (-105) := join (a:=1) (n:=192) (m:=10) (z:=(-996)) (w:=891) s42373x0_1 s42373x1_2
private theorem p42373x0_1 : Sum (page 42373) 0 32 21735 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42373x1_2 : Sum (page 42373) 32 32 (-17494) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42373x0_2 : Sum (page 42373) 0 64 4241 := join (a:=0) (n:=32) (m:=32) (z:=21735) (w:=(-17494)) p42373x0_1 p42373x1_2
private theorem p42373x2_3 : Sum (page 42373) 64 32 (-22375) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42373x3_4 : Sum (page 42373) 96 18 38440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42373x2_4 : Sum (page 42373) 64 50 16065 := join (a:=64) (n:=32) (m:=18) (z:=(-22375)) (w:=38440) p42373x2_3 p42373x3_4
private theorem p42373x0_4 : Sum (page 42373) 0 114 20306 := join (a:=0) (n:=64) (m:=50) (z:=4241) (w:=16065) p42373x0_2 p42373x2_4
private theorem r42373 : Mixed 42373 42374 := rect_one (certify (K:=202) (blocks:=114) (s:=(-105)) (t:=20306) (by decide +kernel) s42373x0_2 p42373x0_4 (by decide +kernel))
private theorem g42373 : Mixed 42374 42379 := from_sparse (skip_interval (n:=5) (w:=0x20f8200602) (by decide +kernel))
private theorem s42379x0_1 : Sum (candidate 42379) 1 192 (-953) := checked (by decide +kernel)
private theorem s42379x1_2 : Sum (candidate 42379) 193 10 917 := checked (by decide +kernel)
private theorem s42379x0_2 : Sum (candidate 42379) 1 202 (-36) := join (a:=1) (n:=192) (m:=10) (z:=(-953)) (w:=917) s42379x0_1 s42379x1_2
private theorem p42379x0_1 : Sum (page 42379) 0 32 21720 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42379x1_2 : Sum (page 42379) 32 32 (-17492) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42379x0_2 : Sum (page 42379) 0 64 4228 := join (a:=0) (n:=32) (m:=32) (z:=21720) (w:=(-17492)) p42379x0_1 p42379x1_2
private theorem p42379x2_3 : Sum (page 42379) 64 32 (-22417) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42379x3_4 : Sum (page 42379) 96 18 38426 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42379x2_4 : Sum (page 42379) 64 50 16009 := join (a:=64) (n:=32) (m:=18) (z:=(-22417)) (w:=38426) p42379x2_3 p42379x3_4
private theorem p42379x0_4 : Sum (page 42379) 0 114 20237 := join (a:=0) (n:=64) (m:=50) (z:=4228) (w:=16009) p42379x0_2 p42379x2_4
private theorem r42379 : Mixed 42379 42380 := rect_one (certify (K:=202) (blocks:=114) (s:=(-36)) (t:=20237) (by decide +kernel) s42379x0_2 p42379x0_4 (by decide +kernel))
private theorem g42379 : Mixed 42380 42391 := from_sparse (skip_interval (n:=11) (w:=0x82604018080a10058081204) (by decide +kernel))
private theorem h0_1 : Mixed 41927 41928 := r41927
private theorem h1_2 : Mixed 41928 41941 := g41927
private theorem h2_3 : Mixed 41941 41942 := r41941
private theorem h1_3 : Mixed 41928 41942 := mixed_join (b:=41941) h1_2 h2_3
private theorem h0_3 : Mixed 41927 41942 := mixed_join (b:=41928) h0_1 h1_3
private theorem h3_4 : Mixed 41942 41947 := g41941
private theorem h4_5 : Mixed 41947 41948 := r41947
private theorem h5_6 : Mixed 41948 41953 := g41947
private theorem h4_6 : Mixed 41947 41953 := mixed_join (b:=41948) h4_5 h5_6
private theorem h3_6 : Mixed 41942 41953 := mixed_join (b:=41947) h3_4 h4_6
private theorem h0_6 : Mixed 41927 41953 := mixed_join (b:=41942) h0_3 h3_6
private theorem h6_7 : Mixed 41953 41954 := r41953
private theorem h7_8 : Mixed 41954 41957 := g41953
private theorem h8_9 : Mixed 41957 41958 := r41957
private theorem h7_9 : Mixed 41954 41958 := mixed_join (b:=41957) h7_8 h8_9
private theorem h6_9 : Mixed 41953 41958 := mixed_join (b:=41954) h6_7 h7_9
private theorem h9_10 : Mixed 41958 41959 := g41957
private theorem h10_11 : Mixed 41959 41960 := r41959
private theorem h11_12 : Mixed 41960 41969 := g41959
private theorem h10_12 : Mixed 41959 41969 := mixed_join (b:=41960) h10_11 h11_12
private theorem h9_12 : Mixed 41958 41969 := mixed_join (b:=41959) h9_10 h10_12
private theorem h6_12 : Mixed 41953 41969 := mixed_join (b:=41958) h6_9 h9_12
private theorem h0_12 : Mixed 41927 41969 := mixed_join (b:=41953) h0_6 h6_12
private theorem h12_13 : Mixed 41969 41970 := r41969
private theorem h13_14 : Mixed 41970 41981 := g41969
private theorem h14_15 : Mixed 41981 41982 := r41981
private theorem h13_15 : Mixed 41970 41982 := mixed_join (b:=41981) h13_14 h14_15
private theorem h12_15 : Mixed 41969 41982 := mixed_join (b:=41970) h12_13 h13_15
private theorem h15_16 : Mixed 41982 41983 := g41981
private theorem h16_17 : Mixed 41983 41984 := r41983
private theorem h17_18 : Mixed 41984 41999 := g41983
private theorem h16_18 : Mixed 41983 41999 := mixed_join (b:=41984) h16_17 h17_18
private theorem h15_18 : Mixed 41982 41999 := mixed_join (b:=41983) h15_16 h16_18
private theorem h12_18 : Mixed 41969 41999 := mixed_join (b:=41982) h12_15 h15_18
private theorem h18_19 : Mixed 41999 42000 := r41999
private theorem h19_20 : Mixed 42000 42013 := g41999
private theorem h20_21 : Mixed 42013 42014 := r42013
private theorem h19_21 : Mixed 42000 42014 := mixed_join (b:=42013) h19_20 h20_21
private theorem h18_21 : Mixed 41999 42014 := mixed_join (b:=42000) h18_19 h19_21
private theorem h21_22 : Mixed 42014 42017 := g42013
private theorem h22_23 : Mixed 42017 42018 := r42017
private theorem h23_24 : Mixed 42018 42019 := g42017
private theorem h22_24 : Mixed 42017 42019 := mixed_join (b:=42018) h22_23 h23_24
private theorem h21_24 : Mixed 42014 42019 := mixed_join (b:=42017) h21_22 h22_24
private theorem h18_24 : Mixed 41999 42019 := mixed_join (b:=42014) h18_21 h21_24
private theorem h12_24 : Mixed 41969 42019 := mixed_join (b:=41999) h12_18 h18_24
private theorem h0_24 : Mixed 41927 42019 := mixed_join (b:=41969) h0_12 h12_24
private theorem h24_25 : Mixed 42019 42020 := r42019
private theorem h25_26 : Mixed 42020 42023 := g42019
private theorem h26_27 : Mixed 42023 42024 := r42023
private theorem h25_27 : Mixed 42020 42024 := mixed_join (b:=42023) h25_26 h26_27
private theorem h24_27 : Mixed 42019 42024 := mixed_join (b:=42020) h24_25 h25_27
private theorem h27_28 : Mixed 42024 42043 := g42023
private theorem h28_29 : Mixed 42043 42044 := r42043
private theorem h29_30 : Mixed 42044 42061 := g42043
private theorem h28_30 : Mixed 42043 42061 := mixed_join (b:=42044) h28_29 h29_30
private theorem h27_30 : Mixed 42024 42061 := mixed_join (b:=42043) h27_28 h28_30
private theorem h24_30 : Mixed 42019 42061 := mixed_join (b:=42024) h24_27 h27_30
private theorem h30_31 : Mixed 42061 42062 := r42061
private theorem h31_32 : Mixed 42062 42071 := g42061
private theorem h32_33 : Mixed 42071 42072 := r42071
private theorem h31_33 : Mixed 42062 42072 := mixed_join (b:=42071) h31_32 h32_33
private theorem h30_33 : Mixed 42061 42072 := mixed_join (b:=42062) h30_31 h31_33
private theorem h33_34 : Mixed 42072 42073 := g42071
private theorem h34_35 : Mixed 42073 42074 := r42073
private theorem h35_36 : Mixed 42074 42083 := g42073
private theorem h34_36 : Mixed 42073 42083 := mixed_join (b:=42074) h34_35 h35_36
private theorem h33_36 : Mixed 42072 42083 := mixed_join (b:=42073) h33_34 h34_36
private theorem h30_36 : Mixed 42061 42083 := mixed_join (b:=42072) h30_33 h33_36
private theorem h24_36 : Mixed 42019 42083 := mixed_join (b:=42061) h24_30 h30_36
private theorem h36_37 : Mixed 42083 42084 := r42083
private theorem h37_38 : Mixed 42084 42089 := g42083
private theorem h38_39 : Mixed 42089 42090 := r42089
private theorem h37_39 : Mixed 42084 42090 := mixed_join (b:=42089) h37_38 h38_39
private theorem h36_39 : Mixed 42083 42090 := mixed_join (b:=42084) h36_37 h37_39
private theorem h39_40 : Mixed 42090 42101 := g42089
private theorem h40_41 : Mixed 42101 42102 := r42101
private theorem h41_42 : Mixed 42102 42131 := g42101
private theorem h40_42 : Mixed 42101 42131 := mixed_join (b:=42102) h40_41 h41_42
private theorem h39_42 : Mixed 42090 42131 := mixed_join (b:=42101) h39_40 h40_42
private theorem h36_42 : Mixed 42083 42131 := mixed_join (b:=42090) h36_39 h39_42
private theorem h42_43 : Mixed 42131 42132 := r42131
private theorem h43_44 : Mixed 42132 42139 := g42131
private theorem h44_45 : Mixed 42139 42140 := r42139
private theorem h43_45 : Mixed 42132 42140 := mixed_join (b:=42139) h43_44 h44_45
private theorem h42_45 : Mixed 42131 42140 := mixed_join (b:=42132) h42_43 h43_45
private theorem h45_46 : Mixed 42140 42157 := g42139
private theorem h46_47 : Mixed 42157 42158 := r42157
private theorem h47_48 : Mixed 42158 42169 := g42157
private theorem h46_48 : Mixed 42157 42169 := mixed_join (b:=42158) h46_47 h47_48
private theorem h45_48 : Mixed 42140 42169 := mixed_join (b:=42157) h45_46 h46_48
private theorem h42_48 : Mixed 42131 42169 := mixed_join (b:=42140) h42_45 h45_48
private theorem h36_48 : Mixed 42083 42169 := mixed_join (b:=42131) h36_42 h42_48
private theorem h24_48 : Mixed 42019 42169 := mixed_join (b:=42083) h24_36 h36_48
private theorem h0_48 : Mixed 41927 42169 := mixed_join (b:=42019) h0_24 h24_48
private theorem h48_49 : Mixed 42169 42170 := r42169
private theorem h49_50 : Mixed 42170 42179 := g42169
private theorem h50_51 : Mixed 42179 42180 := r42179
private theorem h49_51 : Mixed 42170 42180 := mixed_join (b:=42179) h49_50 h50_51
private theorem h48_51 : Mixed 42169 42180 := mixed_join (b:=42170) h48_49 h49_51
private theorem h51_52 : Mixed 42180 42181 := g42179
private theorem h52_53 : Mixed 42181 42182 := r42181
private theorem h53_54 : Mixed 42182 42187 := g42181
private theorem h52_54 : Mixed 42181 42187 := mixed_join (b:=42182) h52_53 h53_54
private theorem h51_54 : Mixed 42180 42187 := mixed_join (b:=42181) h51_52 h52_54
private theorem h48_54 : Mixed 42169 42187 := mixed_join (b:=42180) h48_51 h51_54
private theorem h54_55 : Mixed 42187 42188 := r42187
private theorem h55_56 : Mixed 42188 42193 := g42187
private theorem h56_57 : Mixed 42193 42194 := r42193
private theorem h55_57 : Mixed 42188 42194 := mixed_join (b:=42193) h55_56 h56_57
private theorem h54_57 : Mixed 42187 42194 := mixed_join (b:=42188) h54_55 h55_57
private theorem h57_58 : Mixed 42194 42197 := g42193
private theorem h58_59 : Mixed 42197 42198 := r42197
private theorem h59_60 : Mixed 42198 42209 := g42197
private theorem h58_60 : Mixed 42197 42209 := mixed_join (b:=42198) h58_59 h59_60
private theorem h57_60 : Mixed 42194 42209 := mixed_join (b:=42197) h57_58 h58_60
private theorem h54_60 : Mixed 42187 42209 := mixed_join (b:=42194) h54_57 h57_60
private theorem h48_60 : Mixed 42169 42209 := mixed_join (b:=42187) h48_54 h54_60
private theorem h60_61 : Mixed 42209 42210 := r42209
private theorem h61_62 : Mixed 42210 42221 := g42209
private theorem h62_63 : Mixed 42221 42222 := r42221
private theorem h61_63 : Mixed 42210 42222 := mixed_join (b:=42221) h61_62 h62_63
private theorem h60_63 : Mixed 42209 42222 := mixed_join (b:=42210) h60_61 h61_63
private theorem h63_64 : Mixed 42222 42223 := g42221
private theorem h64_65 : Mixed 42223 42224 := r42223
private theorem h65_66 : Mixed 42224 42227 := g42223
private theorem h64_66 : Mixed 42223 42227 := mixed_join (b:=42224) h64_65 h65_66
private theorem h63_66 : Mixed 42222 42227 := mixed_join (b:=42223) h63_64 h64_66
private theorem h60_66 : Mixed 42209 42227 := mixed_join (b:=42222) h60_63 h63_66
private theorem h66_67 : Mixed 42227 42228 := r42227
private theorem h67_68 : Mixed 42228 42239 := g42227
private theorem h68_69 : Mixed 42239 42240 := r42239
private theorem h67_69 : Mixed 42228 42240 := mixed_join (b:=42239) h67_68 h68_69
private theorem h66_69 : Mixed 42227 42240 := mixed_join (b:=42228) h66_67 h67_69
private theorem h69_70 : Mixed 42240 42257 := g42239
private theorem h70_71 : Mixed 42257 42258 := r42257
private theorem h71_72 : Mixed 42258 42281 := g42257
private theorem h70_72 : Mixed 42257 42281 := mixed_join (b:=42258) h70_71 h71_72
private theorem h69_72 : Mixed 42240 42281 := mixed_join (b:=42257) h69_70 h70_72
private theorem h66_72 : Mixed 42227 42281 := mixed_join (b:=42240) h66_69 h69_72
private theorem h60_72 : Mixed 42209 42281 := mixed_join (b:=42227) h60_66 h66_72
private theorem h48_72 : Mixed 42169 42281 := mixed_join (b:=42209) h48_60 h60_72
private theorem h72_73 : Mixed 42281 42282 := r42281
private theorem h73_74 : Mixed 42282 42283 := g42281
private theorem h74_75 : Mixed 42283 42284 := r42283
private theorem h73_75 : Mixed 42282 42284 := mixed_join (b:=42283) h73_74 h74_75
private theorem h72_75 : Mixed 42281 42284 := mixed_join (b:=42282) h72_73 h73_75
private theorem h75_76 : Mixed 42284 42293 := g42283
private theorem h76_77 : Mixed 42293 42294 := r42293
private theorem h77_78 : Mixed 42294 42299 := g42293
private theorem h76_78 : Mixed 42293 42299 := mixed_join (b:=42294) h76_77 h77_78
private theorem h75_78 : Mixed 42284 42299 := mixed_join (b:=42293) h75_76 h76_78
private theorem h72_78 : Mixed 42281 42299 := mixed_join (b:=42284) h72_75 h75_78
private theorem h78_79 : Mixed 42299 42300 := r42299
private theorem h79_80 : Mixed 42300 42307 := g42299
private theorem h80_81 : Mixed 42307 42308 := r42307
private theorem h79_81 : Mixed 42300 42308 := mixed_join (b:=42307) h79_80 h80_81
private theorem h78_81 : Mixed 42299 42308 := mixed_join (b:=42300) h78_79 h79_81
private theorem h81_82 : Mixed 42308 42323 := g42307
private theorem h82_83 : Mixed 42323 42324 := r42323
private theorem h83_84 : Mixed 42324 42331 := g42323
private theorem h82_84 : Mixed 42323 42331 := mixed_join (b:=42324) h82_83 h83_84
private theorem h81_84 : Mixed 42308 42331 := mixed_join (b:=42323) h81_82 h82_84
private theorem h78_84 : Mixed 42299 42331 := mixed_join (b:=42308) h78_81 h81_84
private theorem h72_84 : Mixed 42281 42331 := mixed_join (b:=42299) h72_78 h78_84
private theorem h84_85 : Mixed 42331 42332 := r42331
private theorem h85_86 : Mixed 42332 42337 := g42331
private theorem h86_87 : Mixed 42337 42338 := r42337
private theorem h85_87 : Mixed 42332 42338 := mixed_join (b:=42337) h85_86 h86_87
private theorem h84_87 : Mixed 42331 42338 := mixed_join (b:=42332) h84_85 h85_87
private theorem h87_88 : Mixed 42338 42349 := g42337
private theorem h88_89 : Mixed 42349 42350 := r42349
private theorem h89_90 : Mixed 42350 42359 := g42349
private theorem h88_90 : Mixed 42349 42359 := mixed_join (b:=42350) h88_89 h89_90
private theorem h87_90 : Mixed 42338 42359 := mixed_join (b:=42349) h87_88 h88_90
private theorem h84_90 : Mixed 42331 42359 := mixed_join (b:=42338) h84_87 h87_90
private theorem h90_91 : Mixed 42359 42360 := r42359
private theorem h91_92 : Mixed 42360 42373 := g42359
private theorem h92_93 : Mixed 42373 42374 := r42373
private theorem h91_93 : Mixed 42360 42374 := mixed_join (b:=42373) h91_92 h92_93
private theorem h90_93 : Mixed 42359 42374 := mixed_join (b:=42360) h90_91 h91_93
private theorem h93_94 : Mixed 42374 42379 := g42373
private theorem h94_95 : Mixed 42379 42380 := r42379
private theorem h95_96 : Mixed 42380 42391 := g42379
private theorem h94_96 : Mixed 42379 42391 := mixed_join (b:=42380) h94_95 h95_96
private theorem h93_96 : Mixed 42374 42391 := mixed_join (b:=42379) h93_94 h94_96
private theorem h90_96 : Mixed 42359 42391 := mixed_join (b:=42374) h90_93 h93_96
private theorem h84_96 : Mixed 42331 42391 := mixed_join (b:=42359) h84_90 h90_96
private theorem h72_96 : Mixed 42281 42391 := mixed_join (b:=42331) h72_84 h84_96
private theorem h48_96 : Mixed 42169 42391 := mixed_join (b:=42281) h48_72 h72_96
private theorem h0_96 : Mixed 41927 42391 := mixed_join (b:=42169) h0_48 h48_96
public theorem rows : Mixed 41927 42391 := h0_96
end ButheNumeric.Rect.RectGroup093
