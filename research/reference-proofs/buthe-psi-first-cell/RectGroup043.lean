module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup043
private theorem s17401x0_1 : Sum (candidate 17401) 1 192 (-451) := checked (by decide +kernel)
private theorem s17401x1_2 : Sum (candidate 17401) 193 123 (-368) := checked (by decide +kernel)
private theorem s17401x0_2 : Sum (candidate 17401) 1 315 (-819) := join (a:=1) (n:=192) (m:=123) (z:=(-451)) (w:=(-368)) s17401x0_1 s17401x1_2
private theorem p17401x0_1 : Sum (page 17401) 0 32 52911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17401x1_2 : Sum (page 17401) 32 32 (-42664) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17401x2_3 : Sum (page 17401) 64 32 (-54476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17401x1_3 : Sum (page 17401) 32 64 (-97140) := join (a:=32) (n:=32) (m:=32) (z:=(-42664)) (w:=(-54476)) p17401x1_2 p17401x2_3
private theorem p17401x0_3 : Sum (page 17401) 0 96 (-44229) := join (a:=0) (n:=32) (m:=64) (z:=52911) (w:=(-97140)) p17401x0_1 p17401x1_3
private theorem p17401x3_4 : Sum (page 17401) 96 32 38615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17401x4_5 : Sum (page 17401) 128 32 5737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17401x5_6 : Sum (page 17401) 160 18 15502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17401x4_6 : Sum (page 17401) 128 50 21239 := join (a:=128) (n:=32) (m:=18) (z:=5737) (w:=15502) p17401x4_5 p17401x5_6
private theorem p17401x3_6 : Sum (page 17401) 96 82 59854 := join (a:=96) (n:=32) (m:=50) (z:=38615) (w:=21239) p17401x3_4 p17401x4_6
private theorem p17401x0_6 : Sum (page 17401) 0 178 15625 := join (a:=0) (n:=96) (m:=82) (z:=(-44229)) (w:=59854) p17401x0_3 p17401x3_6
private theorem r17401 : Mixed 17401 17402 := rect_one (certify (K:=315) (blocks:=178) (s:=(-819)) (t:=15625) (by decide +kernel) s17401x0_2 p17401x0_6 (by decide +kernel))
private theorem g17401 : Mixed 17402 17417 := from_sparse (skip_interval (n:=15) (w:=0x20a202058102e0201844ce02028100602) (by decide +kernel))
private theorem s17417x0_1 : Sum (candidate 17417) 1 192 (-496) := checked (by decide +kernel)
private theorem s17417x1_2 : Sum (candidate 17417) 193 122 (-488) := checked (by decide +kernel)
private theorem s17417x0_2 : Sum (candidate 17417) 1 314 (-984) := join (a:=1) (n:=192) (m:=122) (z:=(-496)) (w:=(-488)) s17417x0_1 s17417x1_2
private theorem p17417x0_1 : Sum (page 17417) 0 32 52938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17417x1_2 : Sum (page 17417) 32 32 (-42680) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17417x2_3 : Sum (page 17417) 64 32 (-54398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17417x1_3 : Sum (page 17417) 32 64 (-97078) := join (a:=32) (n:=32) (m:=32) (z:=(-42680)) (w:=(-54398)) p17417x1_2 p17417x2_3
private theorem p17417x0_3 : Sum (page 17417) 0 96 (-44140) := join (a:=0) (n:=32) (m:=64) (z:=52938) (w:=(-97078)) p17417x0_1 p17417x1_3
private theorem p17417x3_4 : Sum (page 17417) 96 32 38591 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17417x4_5 : Sum (page 17417) 128 32 5782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17417x5_6 : Sum (page 17417) 160 18 15510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17417x4_6 : Sum (page 17417) 128 50 21292 := join (a:=128) (n:=32) (m:=18) (z:=5782) (w:=15510) p17417x4_5 p17417x5_6
private theorem p17417x3_6 : Sum (page 17417) 96 82 59883 := join (a:=96) (n:=32) (m:=50) (z:=38591) (w:=21292) p17417x3_4 p17417x4_6
private theorem p17417x0_6 : Sum (page 17417) 0 178 15743 := join (a:=0) (n:=96) (m:=82) (z:=(-44140)) (w:=59883) p17417x0_3 p17417x3_6
private theorem r17417 : Mixed 17417 17418 := rect_one (certify (K:=314) (blocks:=178) (s:=(-984)) (t:=15743) (by decide +kernel) s17417x0_2 p17417x0_6 (by decide +kernel))
private theorem g17417 : Mixed 17418 17419 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s17419x0_1 : Sum (candidate 17419) 1 192 (-526) := checked (by decide +kernel)
private theorem s17419x1_2 : Sum (candidate 17419) 193 122 (-556) := checked (by decide +kernel)
private theorem s17419x0_2 : Sum (candidate 17419) 1 314 (-1082) := join (a:=1) (n:=192) (m:=122) (z:=(-526)) (w:=(-556)) s17419x0_1 s17419x1_2
private theorem p17419x0_1 : Sum (page 17419) 0 32 52862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17419x1_2 : Sum (page 17419) 32 32 (-42587) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17419x2_3 : Sum (page 17419) 64 32 (-54335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17419x1_3 : Sum (page 17419) 32 64 (-96922) := join (a:=32) (n:=32) (m:=32) (z:=(-42587)) (w:=(-54335)) p17419x1_2 p17419x2_3
private theorem p17419x0_3 : Sum (page 17419) 0 96 (-44060) := join (a:=0) (n:=32) (m:=64) (z:=52862) (w:=(-96922)) p17419x0_1 p17419x1_3
private theorem p17419x3_4 : Sum (page 17419) 96 32 38622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17419x4_5 : Sum (page 17419) 128 32 5783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17419x5_6 : Sum (page 17419) 160 18 15496 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17419x4_6 : Sum (page 17419) 128 50 21279 := join (a:=128) (n:=32) (m:=18) (z:=5783) (w:=15496) p17419x4_5 p17419x5_6
private theorem p17419x3_6 : Sum (page 17419) 96 82 59901 := join (a:=96) (n:=32) (m:=50) (z:=38622) (w:=21279) p17419x3_4 p17419x4_6
private theorem p17419x0_6 : Sum (page 17419) 0 178 15841 := join (a:=0) (n:=96) (m:=82) (z:=(-44060)) (w:=59901) p17419x0_3 p17419x3_6
private theorem r17419 : Mixed 17419 17420 := rect_one (certify (K:=314) (blocks:=178) (s:=(-1082)) (t:=15841) (by decide +kernel) s17419x0_2 p17419x0_6 (by decide +kernel))
private theorem g17419 : Mixed 17420 17431 := from_sparse (skip_interval (n:=11) (w:=0x83a04018083210038080604) (by decide +kernel))
private theorem s17431x0_1 : Sum (candidate 17431) 1 192 (-534) := checked (by decide +kernel)
private theorem s17431x1_2 : Sum (candidate 17431) 193 122 (-370) := checked (by decide +kernel)
private theorem s17431x0_2 : Sum (candidate 17431) 1 314 (-904) := join (a:=1) (n:=192) (m:=122) (z:=(-534)) (w:=(-370)) s17431x0_1 s17431x1_2
private theorem p17431x0_1 : Sum (page 17431) 0 32 52813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17431x1_2 : Sum (page 17431) 32 32 (-42646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17431x2_3 : Sum (page 17431) 64 32 (-54339) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17431x1_3 : Sum (page 17431) 32 64 (-96985) := join (a:=32) (n:=32) (m:=32) (z:=(-42646)) (w:=(-54339)) p17431x1_2 p17431x2_3
private theorem p17431x0_3 : Sum (page 17431) 0 96 (-44172) := join (a:=0) (n:=32) (m:=64) (z:=52813) (w:=(-96985)) p17431x0_1 p17431x1_3
private theorem p17431x3_4 : Sum (page 17431) 96 32 38591 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17431x4_5 : Sum (page 17431) 128 32 5756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17431x5_6 : Sum (page 17431) 160 18 15488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17431x4_6 : Sum (page 17431) 128 50 21244 := join (a:=128) (n:=32) (m:=18) (z:=5756) (w:=15488) p17431x4_5 p17431x5_6
private theorem p17431x3_6 : Sum (page 17431) 96 82 59835 := join (a:=96) (n:=32) (m:=50) (z:=38591) (w:=21244) p17431x3_4 p17431x4_6
private theorem p17431x0_6 : Sum (page 17431) 0 178 15663 := join (a:=0) (n:=96) (m:=82) (z:=(-44172)) (w:=59835) p17431x0_3 p17431x3_6
private theorem r17431 : Mixed 17431 17432 := rect_one (certify (K:=314) (blocks:=178) (s:=(-904)) (t:=15663) (by decide +kernel) s17431x0_2 p17431x0_6 (by decide +kernel))
private theorem g17431 : Mixed 17432 17443 := from_sparse (skip_interval (n:=11) (w:=0x8d620018080e04028081208) (by decide +kernel))
private theorem s17443x0_1 : Sum (candidate 17443) 1 192 (-464) := checked (by decide +kernel)
private theorem s17443x1_2 : Sum (candidate 17443) 193 122 (-377) := checked (by decide +kernel)
private theorem s17443x0_2 : Sum (candidate 17443) 1 314 (-841) := join (a:=1) (n:=192) (m:=122) (z:=(-464)) (w:=(-377)) s17443x0_1 s17443x1_2
private theorem p17443x0_1 : Sum (page 17443) 0 32 52845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17443x1_2 : Sum (page 17443) 32 32 (-42600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17443x2_3 : Sum (page 17443) 64 32 (-54293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17443x1_3 : Sum (page 17443) 32 64 (-96893) := join (a:=32) (n:=32) (m:=32) (z:=(-42600)) (w:=(-54293)) p17443x1_2 p17443x2_3
private theorem p17443x0_3 : Sum (page 17443) 0 96 (-44048) := join (a:=0) (n:=32) (m:=64) (z:=52845) (w:=(-96893)) p17443x0_1 p17443x1_3
private theorem p17443x3_4 : Sum (page 17443) 96 32 38492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17443x4_5 : Sum (page 17443) 128 32 5692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17443x5_6 : Sum (page 17443) 160 18 15464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17443x4_6 : Sum (page 17443) 128 50 21156 := join (a:=128) (n:=32) (m:=18) (z:=5692) (w:=15464) p17443x4_5 p17443x5_6
private theorem p17443x3_6 : Sum (page 17443) 96 82 59648 := join (a:=96) (n:=32) (m:=50) (z:=38492) (w:=21156) p17443x3_4 p17443x4_6
private theorem p17443x0_6 : Sum (page 17443) 0 178 15600 := join (a:=0) (n:=96) (m:=82) (z:=(-44048)) (w:=59648) p17443x0_3 p17443x3_6
private theorem r17443 : Mixed 17443 17444 := rect_one (certify (K:=314) (blocks:=178) (s:=(-841)) (t:=15600) (by decide +kernel) s17443x0_2 p17443x0_6 (by decide +kernel))
private theorem g17443 : Mixed 17444 17449 := from_sparse (skip_interval (n:=5) (w:=0x8248080604) (by decide +kernel))
private theorem s17449x0_1 : Sum (candidate 17449) 1 192 (-399) := checked (by decide +kernel)
private theorem s17449x1_2 : Sum (candidate 17449) 193 122 (-450) := checked (by decide +kernel)
private theorem s17449x0_2 : Sum (candidate 17449) 1 314 (-849) := join (a:=1) (n:=192) (m:=122) (z:=(-399)) (w:=(-450)) s17449x0_1 s17449x1_2
private theorem p17449x0_1 : Sum (page 17449) 0 32 52801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17449x1_2 : Sum (page 17449) 32 32 (-42537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17449x2_3 : Sum (page 17449) 64 32 (-54325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17449x1_3 : Sum (page 17449) 32 64 (-96862) := join (a:=32) (n:=32) (m:=32) (z:=(-42537)) (w:=(-54325)) p17449x1_2 p17449x2_3
private theorem p17449x0_3 : Sum (page 17449) 0 96 (-44061) := join (a:=0) (n:=32) (m:=64) (z:=52801) (w:=(-96862)) p17449x0_1 p17449x1_3
private theorem p17449x3_4 : Sum (page 17449) 96 32 38521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17449x4_5 : Sum (page 17449) 128 32 5700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17449x5_6 : Sum (page 17449) 160 18 15448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17449x4_6 : Sum (page 17449) 128 50 21148 := join (a:=128) (n:=32) (m:=18) (z:=5700) (w:=15448) p17449x4_5 p17449x5_6
private theorem p17449x3_6 : Sum (page 17449) 96 82 59669 := join (a:=96) (n:=32) (m:=50) (z:=38521) (w:=21148) p17449x3_4 p17449x4_6
private theorem p17449x0_6 : Sum (page 17449) 0 178 15608 := join (a:=0) (n:=96) (m:=82) (z:=(-44061)) (w:=59669) p17449x0_3 p17449x3_6
private theorem r17449 : Mixed 17449 17450 := rect_one (certify (K:=314) (blocks:=178) (s:=(-849)) (t:=15608) (by decide +kernel) s17449x0_2 p17449x0_6 (by decide +kernel))
private theorem g17449 : Mixed 17450 17467 := from_sparse (skip_interval (n:=17) (w:=0x2028200602098101a02018400a020f8101202) (by decide +kernel))
private theorem s17467x0_1 : Sum (candidate 17467) 1 192 (-399) := checked (by decide +kernel)
private theorem s17467x1_2 : Sum (candidate 17467) 193 122 (-568) := checked (by decide +kernel)
private theorem s17467x0_2 : Sum (candidate 17467) 1 314 (-967) := join (a:=1) (n:=192) (m:=122) (z:=(-399)) (w:=(-568)) s17467x0_1 s17467x1_2
private theorem p17467x0_1 : Sum (page 17467) 0 32 52703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17467x1_2 : Sum (page 17467) 32 32 (-42494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17467x2_3 : Sum (page 17467) 64 32 (-54256) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17467x1_3 : Sum (page 17467) 32 64 (-96750) := join (a:=32) (n:=32) (m:=32) (z:=(-42494)) (w:=(-54256)) p17467x1_2 p17467x2_3
private theorem p17467x0_3 : Sum (page 17467) 0 96 (-44047) := join (a:=0) (n:=32) (m:=64) (z:=52703) (w:=(-96750)) p17467x0_1 p17467x1_3
private theorem p17467x3_4 : Sum (page 17467) 96 32 38528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17467x4_5 : Sum (page 17467) 128 32 5765 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17467x5_6 : Sum (page 17467) 160 18 15480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17467x4_6 : Sum (page 17467) 128 50 21245 := join (a:=128) (n:=32) (m:=18) (z:=5765) (w:=15480) p17467x4_5 p17467x5_6
private theorem p17467x3_6 : Sum (page 17467) 96 82 59773 := join (a:=96) (n:=32) (m:=50) (z:=38528) (w:=21245) p17467x3_4 p17467x4_6
private theorem p17467x0_6 : Sum (page 17467) 0 178 15726 := join (a:=0) (n:=96) (m:=82) (z:=(-44047)) (w:=59773) p17467x0_3 p17467x3_6
private theorem r17467 : Mixed 17467 17468 := rect_one (certify (K:=314) (blocks:=178) (s:=(-967)) (t:=15726) (by decide +kernel) s17467x0_2 p17467x0_6 (by decide +kernel))
private theorem g17467 : Mixed 17468 17471 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s17471x0_1 : Sum (candidate 17471) 1 192 (-344) := checked (by decide +kernel)
private theorem s17471x1_2 : Sum (candidate 17471) 193 122 (-589) := checked (by decide +kernel)
private theorem s17471x0_2 : Sum (candidate 17471) 1 314 (-933) := join (a:=1) (n:=192) (m:=122) (z:=(-344)) (w:=(-589)) s17471x0_1 s17471x1_2
private theorem p17471x0_1 : Sum (page 17471) 0 32 52759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17471x1_2 : Sum (page 17471) 32 32 (-42501) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17471x2_3 : Sum (page 17471) 64 32 (-54190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17471x1_3 : Sum (page 17471) 32 64 (-96691) := join (a:=32) (n:=32) (m:=32) (z:=(-42501)) (w:=(-54190)) p17471x1_2 p17471x2_3
private theorem p17471x0_3 : Sum (page 17471) 0 96 (-43932) := join (a:=0) (n:=32) (m:=64) (z:=52759) (w:=(-96691)) p17471x0_1 p17471x1_3
private theorem p17471x3_4 : Sum (page 17471) 96 32 38412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17471x4_5 : Sum (page 17471) 128 32 5760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17471x5_6 : Sum (page 17471) 160 18 15452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17471x4_6 : Sum (page 17471) 128 50 21212 := join (a:=128) (n:=32) (m:=18) (z:=5760) (w:=15452) p17471x4_5 p17471x5_6
private theorem p17471x3_6 : Sum (page 17471) 96 82 59624 := join (a:=96) (n:=32) (m:=50) (z:=38412) (w:=21212) p17471x3_4 p17471x4_6
private theorem p17471x0_6 : Sum (page 17471) 0 178 15692 := join (a:=0) (n:=96) (m:=82) (z:=(-43932)) (w:=59624) p17471x0_3 p17471x3_6
private theorem r17471 : Mixed 17471 17472 := rect_one (certify (K:=314) (blocks:=178) (s:=(-933)) (t:=15692) (by decide +kernel) s17471x0_2 p17471x0_6 (by decide +kernel))
private theorem g17471 : Mixed 17472 17477 := from_sparse (skip_interval (n:=5) (w:=0x401808ca40) (by decide +kernel))
private theorem s17477x0_1 : Sum (candidate 17477) 1 192 (-251) := checked (by decide +kernel)
private theorem s17477x1_2 : Sum (candidate 17477) 193 121 (-609) := checked (by decide +kernel)
private theorem s17477x0_2 : Sum (candidate 17477) 1 313 (-860) := join (a:=1) (n:=192) (m:=121) (z:=(-251)) (w:=(-609)) s17477x0_1 s17477x1_2
private theorem p17477x0_1 : Sum (page 17477) 0 32 52708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17477x1_2 : Sum (page 17477) 32 32 (-42444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17477x2_3 : Sum (page 17477) 64 32 (-54240) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17477x1_3 : Sum (page 17477) 32 64 (-96684) := join (a:=32) (n:=32) (m:=32) (z:=(-42444)) (w:=(-54240)) p17477x1_2 p17477x2_3
private theorem p17477x0_3 : Sum (page 17477) 0 96 (-43976) := join (a:=0) (n:=32) (m:=64) (z:=52708) (w:=(-96684)) p17477x0_1 p17477x1_3
private theorem p17477x3_4 : Sum (page 17477) 96 32 38425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17477x4_5 : Sum (page 17477) 128 32 5672 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17477x5_6 : Sum (page 17477) 160 18 15451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17477x4_6 : Sum (page 17477) 128 50 21123 := join (a:=128) (n:=32) (m:=18) (z:=5672) (w:=15451) p17477x4_5 p17477x5_6
private theorem p17477x3_6 : Sum (page 17477) 96 82 59548 := join (a:=96) (n:=32) (m:=50) (z:=38425) (w:=21123) p17477x3_4 p17477x4_6
private theorem p17477x0_6 : Sum (page 17477) 0 178 15572 := join (a:=0) (n:=96) (m:=82) (z:=(-43976)) (w:=59548) p17477x0_3 p17477x3_6
private theorem r17477 : Mixed 17477 17478 := rect_one (certify (K:=313) (blocks:=178) (s:=(-860)) (t:=15572) (by decide +kernel) s17477x0_2 p17477x0_6 (by decide +kernel))
private theorem g17477 : Mixed 17478 17483 := from_sparse (skip_interval (n:=5) (w:=0x2018200e02) (by decide +kernel))
private theorem s17483x0_1 : Sum (candidate 17483) 1 192 (-238) := checked (by decide +kernel)
private theorem s17483x1_2 : Sum (candidate 17483) 193 121 (-547) := checked (by decide +kernel)
private theorem s17483x0_2 : Sum (candidate 17483) 1 313 (-785) := join (a:=1) (n:=192) (m:=121) (z:=(-238)) (w:=(-547)) s17483x0_1 s17483x1_2
private theorem p17483x0_1 : Sum (page 17483) 0 32 52661 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17483x1_2 : Sum (page 17483) 32 32 (-42396) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17483x2_3 : Sum (page 17483) 64 32 (-54290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17483x1_3 : Sum (page 17483) 32 64 (-96686) := join (a:=32) (n:=32) (m:=32) (z:=(-42396)) (w:=(-54290)) p17483x1_2 p17483x2_3
private theorem p17483x0_3 : Sum (page 17483) 0 96 (-44025) := join (a:=0) (n:=32) (m:=64) (z:=52661) (w:=(-96686)) p17483x0_1 p17483x1_3
private theorem p17483x3_4 : Sum (page 17483) 96 32 38443 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17483x4_5 : Sum (page 17483) 128 32 5657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17483x5_6 : Sum (page 17483) 160 18 15422 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17483x4_6 : Sum (page 17483) 128 50 21079 := join (a:=128) (n:=32) (m:=18) (z:=5657) (w:=15422) p17483x4_5 p17483x5_6
private theorem p17483x3_6 : Sum (page 17483) 96 82 59522 := join (a:=96) (n:=32) (m:=50) (z:=38443) (w:=21079) p17483x3_4 p17483x4_6
private theorem p17483x0_6 : Sum (page 17483) 0 178 15497 := join (a:=0) (n:=96) (m:=82) (z:=(-44025)) (w:=59522) p17483x0_3 p17483x3_6
private theorem r17483 : Mixed 17483 17484 := rect_one (certify (K:=313) (blocks:=178) (s:=(-785)) (t:=15497) (by decide +kernel) s17483x0_2 p17483x0_6 (by decide +kernel))
private theorem g17483 : Mixed 17484 17489 := from_sparse (skip_interval (n:=5) (w:=0x10048080a04) (by decide +kernel))
private theorem s17489x0_1 : Sum (candidate 17489) 1 192 (-302) := checked (by decide +kernel)
private theorem s17489x1_2 : Sum (candidate 17489) 193 121 (-580) := checked (by decide +kernel)
private theorem s17489x0_2 : Sum (candidate 17489) 1 313 (-882) := join (a:=1) (n:=192) (m:=121) (z:=(-302)) (w:=(-580)) s17489x0_1 s17489x1_2
private theorem p17489x0_1 : Sum (page 17489) 0 32 52664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17489x1_2 : Sum (page 17489) 32 32 (-42481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17489x2_3 : Sum (page 17489) 64 32 (-54118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17489x1_3 : Sum (page 17489) 32 64 (-96599) := join (a:=32) (n:=32) (m:=32) (z:=(-42481)) (w:=(-54118)) p17489x1_2 p17489x2_3
private theorem p17489x0_3 : Sum (page 17489) 0 96 (-43935) := join (a:=0) (n:=32) (m:=64) (z:=52664) (w:=(-96599)) p17489x0_1 p17489x1_3
private theorem p17489x3_4 : Sum (page 17489) 96 32 38463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17489x4_5 : Sum (page 17489) 128 32 5632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17489x5_6 : Sum (page 17489) 160 18 15434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17489x4_6 : Sum (page 17489) 128 50 21066 := join (a:=128) (n:=32) (m:=18) (z:=5632) (w:=15434) p17489x4_5 p17489x5_6
private theorem p17489x3_6 : Sum (page 17489) 96 82 59529 := join (a:=96) (n:=32) (m:=50) (z:=38463) (w:=21066) p17489x3_4 p17489x4_6
private theorem p17489x0_6 : Sum (page 17489) 0 178 15594 := join (a:=0) (n:=96) (m:=82) (z:=(-43935)) (w:=59529) p17489x0_3 p17489x3_6
private theorem r17489 : Mixed 17489 17490 := rect_one (certify (K:=313) (blocks:=178) (s:=(-882)) (t:=15594) (by decide +kernel) s17489x0_2 p17489x0_6 (by decide +kernel))
private theorem g17489 : Mixed 17490 17491 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s17491x0_1 : Sum (candidate 17491) 1 192 (-313) := checked (by decide +kernel)
private theorem s17491x1_2 : Sum (candidate 17491) 193 121 (-594) := checked (by decide +kernel)
private theorem s17491x0_2 : Sum (candidate 17491) 1 313 (-907) := join (a:=1) (n:=192) (m:=121) (z:=(-313)) (w:=(-594)) s17491x0_1 s17491x1_2
private theorem p17491x0_1 : Sum (page 17491) 0 32 52674 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17491x1_2 : Sum (page 17491) 32 32 (-42430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17491x2_3 : Sum (page 17491) 64 32 (-54207) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17491x1_3 : Sum (page 17491) 32 64 (-96637) := join (a:=32) (n:=32) (m:=32) (z:=(-42430)) (w:=(-54207)) p17491x1_2 p17491x2_3
private theorem p17491x0_3 : Sum (page 17491) 0 96 (-43963) := join (a:=0) (n:=32) (m:=64) (z:=52674) (w:=(-96637)) p17491x0_1 p17491x1_3
private theorem p17491x3_4 : Sum (page 17491) 96 32 38477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17491x4_5 : Sum (page 17491) 128 32 5655 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17491x5_6 : Sum (page 17491) 160 18 15450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17491x4_6 : Sum (page 17491) 128 50 21105 := join (a:=128) (n:=32) (m:=18) (z:=5655) (w:=15450) p17491x4_5 p17491x5_6
private theorem p17491x3_6 : Sum (page 17491) 96 82 59582 := join (a:=96) (n:=32) (m:=50) (z:=38477) (w:=21105) p17491x3_4 p17491x4_6
private theorem p17491x0_6 : Sum (page 17491) 0 178 15619 := join (a:=0) (n:=96) (m:=82) (z:=(-43963)) (w:=59582) p17491x0_3 p17491x3_6
private theorem r17491 : Mixed 17491 17492 := rect_one (certify (K:=313) (blocks:=178) (s:=(-907)) (t:=15619) (by decide +kernel) s17491x0_2 p17491x0_6 (by decide +kernel))
private theorem g17491 : Mixed 17492 17497 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s17497x0_1 : Sum (candidate 17497) 1 192 (-369) := checked (by decide +kernel)
private theorem s17497x1_2 : Sum (candidate 17497) 193 121 (-572) := checked (by decide +kernel)
private theorem s17497x0_2 : Sum (candidate 17497) 1 313 (-941) := join (a:=1) (n:=192) (m:=121) (z:=(-369)) (w:=(-572)) s17497x0_1 s17497x1_2
private theorem p17497x0_1 : Sum (page 17497) 0 32 52609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17497x1_2 : Sum (page 17497) 32 32 (-42470) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17497x2_3 : Sum (page 17497) 64 32 (-54117) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17497x1_3 : Sum (page 17497) 32 64 (-96587) := join (a:=32) (n:=32) (m:=32) (z:=(-42470)) (w:=(-54117)) p17497x1_2 p17497x2_3
private theorem p17497x0_3 : Sum (page 17497) 0 96 (-43978) := join (a:=0) (n:=32) (m:=64) (z:=52609) (w:=(-96587)) p17497x0_1 p17497x1_3
private theorem p17497x3_4 : Sum (page 17497) 96 32 38499 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17497x4_5 : Sum (page 17497) 128 32 5734 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17497x5_6 : Sum (page 17497) 160 18 15398 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17497x4_6 : Sum (page 17497) 128 50 21132 := join (a:=128) (n:=32) (m:=18) (z:=5734) (w:=15398) p17497x4_5 p17497x5_6
private theorem p17497x3_6 : Sum (page 17497) 96 82 59631 := join (a:=96) (n:=32) (m:=50) (z:=38499) (w:=21132) p17497x3_4 p17497x4_6
private theorem p17497x0_6 : Sum (page 17497) 0 178 15653 := join (a:=0) (n:=96) (m:=82) (z:=(-43978)) (w:=59631) p17497x0_3 p17497x3_6
private theorem r17497 : Mixed 17497 17498 := rect_one (certify (K:=313) (blocks:=178) (s:=(-941)) (t:=15653) (by decide +kernel) s17497x0_2 p17497x0_6 (by decide +kernel))
private theorem g17497 : Mixed 17498 17509 := from_sparse (skip_interval (n:=11) (w:=0x100e02048802e02058100602) (by decide +kernel))
private theorem s17509x0_1 : Sum (candidate 17509) 1 192 (-414) := checked (by decide +kernel)
private theorem s17509x1_2 : Sum (candidate 17509) 193 121 (-371) := checked (by decide +kernel)
private theorem s17509x0_2 : Sum (candidate 17509) 1 313 (-785) := join (a:=1) (n:=192) (m:=121) (z:=(-414)) (w:=(-371)) s17509x0_1 s17509x1_2
private theorem p17509x0_1 : Sum (page 17509) 0 32 52582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17509x1_2 : Sum (page 17509) 32 32 (-42454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17509x2_3 : Sum (page 17509) 64 32 (-54150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17509x1_3 : Sum (page 17509) 32 64 (-96604) := join (a:=32) (n:=32) (m:=32) (z:=(-42454)) (w:=(-54150)) p17509x1_2 p17509x2_3
private theorem p17509x0_3 : Sum (page 17509) 0 96 (-44022) := join (a:=0) (n:=32) (m:=64) (z:=52582) (w:=(-96604)) p17509x0_1 p17509x1_3
private theorem p17509x3_4 : Sum (page 17509) 96 32 38365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17509x4_5 : Sum (page 17509) 128 32 5707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17509x5_6 : Sum (page 17509) 160 18 15447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17509x4_6 : Sum (page 17509) 128 50 21154 := join (a:=128) (n:=32) (m:=18) (z:=5707) (w:=15447) p17509x4_5 p17509x5_6
private theorem p17509x3_6 : Sum (page 17509) 96 82 59519 := join (a:=96) (n:=32) (m:=50) (z:=38365) (w:=21154) p17509x3_4 p17509x4_6
private theorem p17509x0_6 : Sum (page 17509) 0 178 15497 := join (a:=0) (n:=96) (m:=82) (z:=(-44022)) (w:=59519) p17509x0_3 p17509x3_6
private theorem r17509 : Mixed 17509 17510 := rect_one (certify (K:=313) (blocks:=178) (s:=(-785)) (t:=15497) (by decide +kernel) s17509x0_2 p17509x0_6 (by decide +kernel))
private theorem g17509 : Mixed 17510 17519 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02298200602) (by decide +kernel))
private theorem s17519x0_1 : Sum (candidate 17519) 1 192 (-384) := checked (by decide +kernel)
private theorem s17519x1_2 : Sum (candidate 17519) 193 121 (-541) := checked (by decide +kernel)
private theorem s17519x0_2 : Sum (candidate 17519) 1 313 (-925) := join (a:=1) (n:=192) (m:=121) (z:=(-384)) (w:=(-541)) s17519x0_1 s17519x1_2
private theorem p17519x0_1 : Sum (page 17519) 0 32 52541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17519x1_2 : Sum (page 17519) 32 32 (-42345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17519x2_3 : Sum (page 17519) 64 32 (-54055) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17519x1_3 : Sum (page 17519) 32 64 (-96400) := join (a:=32) (n:=32) (m:=32) (z:=(-42345)) (w:=(-54055)) p17519x1_2 p17519x2_3
private theorem p17519x0_3 : Sum (page 17519) 0 96 (-43859) := join (a:=0) (n:=32) (m:=64) (z:=52541) (w:=(-96400)) p17519x0_1 p17519x1_3
private theorem p17519x3_4 : Sum (page 17519) 96 32 38356 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17519x4_5 : Sum (page 17519) 128 32 5724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17519x5_6 : Sum (page 17519) 160 18 15416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17519x4_6 : Sum (page 17519) 128 50 21140 := join (a:=128) (n:=32) (m:=18) (z:=5724) (w:=15416) p17519x4_5 p17519x5_6
private theorem p17519x3_6 : Sum (page 17519) 96 82 59496 := join (a:=96) (n:=32) (m:=50) (z:=38356) (w:=21140) p17519x3_4 p17519x4_6
private theorem p17519x0_6 : Sum (page 17519) 0 178 15637 := join (a:=0) (n:=96) (m:=82) (z:=(-43859)) (w:=59496) p17519x0_3 p17519x3_6
private theorem r17519 : Mixed 17519 17520 := rect_one (certify (K:=313) (blocks:=178) (s:=(-925)) (t:=15637) (by decide +kernel) s17519x0_2 p17519x0_6 (by decide +kernel))
private theorem g17519 : Mixed 17520 17539 := from_sparse (skip_interval (n:=19) (w:=0x81a8001808b2041780806080880832040d8080e10) (by decide +kernel))
private theorem s17539x0_1 : Sum (candidate 17539) 1 192 (-193) := checked (by decide +kernel)
private theorem s17539x1_2 : Sum (candidate 17539) 193 122 (-567) := checked (by decide +kernel)
private theorem s17539x0_2 : Sum (candidate 17539) 1 314 (-760) := join (a:=1) (n:=192) (m:=122) (z:=(-193)) (w:=(-567)) s17539x0_1 s17539x1_2
private theorem p17539x0_1 : Sum (page 17539) 0 32 52532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17539x1_2 : Sum (page 17539) 32 32 (-42303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17539x2_3 : Sum (page 17539) 64 32 (-53996) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17539x1_3 : Sum (page 17539) 32 64 (-96299) := join (a:=32) (n:=32) (m:=32) (z:=(-42303)) (w:=(-53996)) p17539x1_2 p17539x2_3
private theorem p17539x0_3 : Sum (page 17539) 0 96 (-43767) := join (a:=0) (n:=32) (m:=64) (z:=52532) (w:=(-96299)) p17539x0_1 p17539x1_3
private theorem p17539x3_4 : Sum (page 17539) 96 32 38276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17539x4_5 : Sum (page 17539) 128 32 5648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17539x5_6 : Sum (page 17539) 160 17 22584 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17539x4_6 : Sum (page 17539) 128 49 28232 := join (a:=128) (n:=32) (m:=17) (z:=5648) (w:=22584) p17539x4_5 p17539x5_6
private theorem p17539x3_6 : Sum (page 17539) 96 81 66508 := join (a:=96) (n:=32) (m:=49) (z:=38276) (w:=28232) p17539x3_4 p17539x4_6
private theorem p17539x0_6 : Sum (page 17539) 0 177 22741 := join (a:=0) (n:=96) (m:=81) (z:=(-43767)) (w:=66508) p17539x0_3 p17539x3_6
private theorem r17539 : Mixed 17539 17540 := rect_one (certify (K:=314) (blocks:=177) (s:=(-760)) (t:=22741) (by decide +kernel) s17539x0_2 p17539x0_6 (by decide +kernel))
private theorem g17539 : Mixed 17540 17551 := from_sparse (skip_interval (n:=11) (w:=0x80e04018080a081a8081204) (by decide +kernel))
private theorem s17551x0_1 : Sum (candidate 17551) 1 192 (-52) := checked (by decide +kernel)
private theorem s17551x1_2 : Sum (candidate 17551) 193 122 (-576) := checked (by decide +kernel)
private theorem s17551x0_2 : Sum (candidate 17551) 1 314 (-628) := join (a:=1) (n:=192) (m:=122) (z:=(-52)) (w:=(-576)) s17551x0_1 s17551x1_2
private theorem p17551x0_1 : Sum (page 17551) 0 32 52474 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17551x1_2 : Sum (page 17551) 32 32 (-42332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17551x2_3 : Sum (page 17551) 64 32 (-54025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17551x1_3 : Sum (page 17551) 32 64 (-96357) := join (a:=32) (n:=32) (m:=32) (z:=(-42332)) (w:=(-54025)) p17551x1_2 p17551x2_3
private theorem p17551x0_3 : Sum (page 17551) 0 96 (-43883) := join (a:=0) (n:=32) (m:=64) (z:=52474) (w:=(-96357)) p17551x0_1 p17551x1_3
private theorem p17551x3_4 : Sum (page 17551) 96 32 38271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17551x4_5 : Sum (page 17551) 128 32 5690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17551x5_6 : Sum (page 17551) 160 17 22531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17551x4_6 : Sum (page 17551) 128 49 28221 := join (a:=128) (n:=32) (m:=17) (z:=5690) (w:=22531) p17551x4_5 p17551x5_6
private theorem p17551x3_6 : Sum (page 17551) 96 81 66492 := join (a:=96) (n:=32) (m:=49) (z:=38271) (w:=28221) p17551x3_4 p17551x4_6
private theorem p17551x0_6 : Sum (page 17551) 0 177 22609 := join (a:=0) (n:=96) (m:=81) (z:=(-43883)) (w:=66492) p17551x0_3 p17551x3_6
private theorem r17551 : Mixed 17551 17552 := rect_one (certify (K:=314) (blocks:=177) (s:=(-628)) (t:=22609) (by decide +kernel) s17551x0_2 p17551x0_6 (by decide +kernel))
private theorem g17551 : Mixed 17552 17569 := from_sparse (skip_interval (n:=17) (w:=0x2005808060403808220804808c204028080610) (by decide +kernel))
private theorem s17569x0_1 : Sum (candidate 17569) 1 192 (-315) := checked (by decide +kernel)
private theorem s17569x1_2 : Sum (candidate 17569) 193 122 (-491) := checked (by decide +kernel)
private theorem s17569x0_2 : Sum (candidate 17569) 1 314 (-806) := join (a:=1) (n:=192) (m:=122) (z:=(-315)) (w:=(-491)) s17569x0_1 s17569x1_2
private theorem p17569x0_1 : Sum (page 17569) 0 32 52471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17569x1_2 : Sum (page 17569) 32 32 (-42292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17569x2_3 : Sum (page 17569) 64 32 (-53932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17569x1_3 : Sum (page 17569) 32 64 (-96224) := join (a:=32) (n:=32) (m:=32) (z:=(-42292)) (w:=(-53932)) p17569x1_2 p17569x2_3
private theorem p17569x0_3 : Sum (page 17569) 0 96 (-43753) := join (a:=0) (n:=32) (m:=64) (z:=52471) (w:=(-96224)) p17569x0_1 p17569x1_3
private theorem p17569x3_4 : Sum (page 17569) 96 32 38309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17569x4_5 : Sum (page 17569) 128 32 5669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17569x5_6 : Sum (page 17569) 160 17 22562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17569x4_6 : Sum (page 17569) 128 49 28231 := join (a:=128) (n:=32) (m:=17) (z:=5669) (w:=22562) p17569x4_5 p17569x5_6
private theorem p17569x3_6 : Sum (page 17569) 96 81 66540 := join (a:=96) (n:=32) (m:=49) (z:=38309) (w:=28231) p17569x3_4 p17569x4_6
private theorem p17569x0_6 : Sum (page 17569) 0 177 22787 := join (a:=0) (n:=96) (m:=81) (z:=(-43753)) (w:=66540) p17569x0_3 p17569x3_6
private theorem r17569 : Mixed 17569 17570 := rect_one (certify (K:=314) (blocks:=177) (s:=(-806)) (t:=22787) (by decide +kernel) s17569x0_2 p17569x0_6 (by decide +kernel))
private theorem g17569 : Mixed 17570 17573 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s17573x0_1 : Sum (candidate 17573) 1 192 (-228) := checked (by decide +kernel)
private theorem s17573x1_2 : Sum (candidate 17573) 193 121 (-587) := checked (by decide +kernel)
private theorem s17573x0_2 : Sum (candidate 17573) 1 313 (-815) := join (a:=1) (n:=192) (m:=121) (z:=(-228)) (w:=(-587)) s17573x0_1 s17573x1_2
private theorem p17573x0_1 : Sum (page 17573) 0 32 52382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17573x1_2 : Sum (page 17573) 32 32 (-42161) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17573x2_3 : Sum (page 17573) 64 32 (-53910) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17573x1_3 : Sum (page 17573) 32 64 (-96071) := join (a:=32) (n:=32) (m:=32) (z:=(-42161)) (w:=(-53910)) p17573x1_2 p17573x2_3
private theorem p17573x0_3 : Sum (page 17573) 0 96 (-43689) := join (a:=0) (n:=32) (m:=64) (z:=52382) (w:=(-96071)) p17573x0_1 p17573x1_3
private theorem p17573x3_4 : Sum (page 17573) 96 32 38229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17573x4_5 : Sum (page 17573) 128 32 5635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17573x5_6 : Sum (page 17573) 160 17 22551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17573x4_6 : Sum (page 17573) 128 49 28186 := join (a:=128) (n:=32) (m:=17) (z:=5635) (w:=22551) p17573x4_5 p17573x5_6
private theorem p17573x3_6 : Sum (page 17573) 96 81 66415 := join (a:=96) (n:=32) (m:=49) (z:=38229) (w:=28186) p17573x3_4 p17573x4_6
private theorem p17573x0_6 : Sum (page 17573) 0 177 22726 := join (a:=0) (n:=96) (m:=81) (z:=(-43689)) (w:=66415) p17573x0_3 p17573x3_6
private theorem r17573 : Mixed 17573 17574 := rect_one (certify (K:=313) (blocks:=177) (s:=(-815)) (t:=22726) (by decide +kernel) s17573x0_2 p17573x0_6 (by decide +kernel))
private theorem g17573 : Mixed 17574 17579 := from_sparse (skip_interval (n:=5) (w:=0x2288203202) (by decide +kernel))
private theorem s17579x0_1 : Sum (candidate 17579) 1 192 (-130) := checked (by decide +kernel)
private theorem s17579x1_2 : Sum (candidate 17579) 193 121 (-495) := checked (by decide +kernel)
private theorem s17579x0_2 : Sum (candidate 17579) 1 313 (-625) := join (a:=1) (n:=192) (m:=121) (z:=(-130)) (w:=(-495)) s17579x0_1 s17579x1_2
private theorem p17579x0_1 : Sum (page 17579) 0 32 52376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17579x1_2 : Sum (page 17579) 32 32 (-42296) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17579x2_3 : Sum (page 17579) 64 32 (-53961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17579x1_3 : Sum (page 17579) 32 64 (-96257) := join (a:=32) (n:=32) (m:=32) (z:=(-42296)) (w:=(-53961)) p17579x1_2 p17579x2_3
private theorem p17579x0_3 : Sum (page 17579) 0 96 (-43881) := join (a:=0) (n:=32) (m:=64) (z:=52376) (w:=(-96257)) p17579x0_1 p17579x1_3
private theorem p17579x3_4 : Sum (page 17579) 96 32 38218 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17579x4_5 : Sum (page 17579) 128 32 5631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17579x5_6 : Sum (page 17579) 160 17 22568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17579x4_6 : Sum (page 17579) 128 49 28199 := join (a:=128) (n:=32) (m:=17) (z:=5631) (w:=22568) p17579x4_5 p17579x5_6
private theorem p17579x3_6 : Sum (page 17579) 96 81 66417 := join (a:=96) (n:=32) (m:=49) (z:=38218) (w:=28199) p17579x3_4 p17579x4_6
private theorem p17579x0_6 : Sum (page 17579) 0 177 22536 := join (a:=0) (n:=96) (m:=81) (z:=(-43881)) (w:=66417) p17579x0_3 p17579x3_6
private theorem r17579 : Mixed 17579 17580 := rect_one (certify (K:=313) (blocks:=177) (s:=(-625)) (t:=22536) (by decide +kernel) s17579x0_2 p17579x0_6 (by decide +kernel))
private theorem g17579 : Mixed 17580 17581 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s17581x0_1 : Sum (candidate 17581) 1 192 (-121) := checked (by decide +kernel)
private theorem s17581x1_2 : Sum (candidate 17581) 193 121 (-526) := checked (by decide +kernel)
private theorem s17581x0_2 : Sum (candidate 17581) 1 313 (-647) := join (a:=1) (n:=192) (m:=121) (z:=(-121)) (w:=(-526)) s17581x0_1 s17581x1_2
private theorem p17581x0_1 : Sum (page 17581) 0 32 52366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17581x1_2 : Sum (page 17581) 32 32 (-42244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17581x2_3 : Sum (page 17581) 64 32 (-53956) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17581x1_3 : Sum (page 17581) 32 64 (-96200) := join (a:=32) (n:=32) (m:=32) (z:=(-42244)) (w:=(-53956)) p17581x1_2 p17581x2_3
private theorem p17581x0_3 : Sum (page 17581) 0 96 (-43834) := join (a:=0) (n:=32) (m:=64) (z:=52366) (w:=(-96200)) p17581x0_1 p17581x1_3
private theorem p17581x3_4 : Sum (page 17581) 96 32 38199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17581x4_5 : Sum (page 17581) 128 32 5654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17581x5_6 : Sum (page 17581) 160 17 22539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17581x4_6 : Sum (page 17581) 128 49 28193 := join (a:=128) (n:=32) (m:=17) (z:=5654) (w:=22539) p17581x4_5 p17581x5_6
private theorem p17581x3_6 : Sum (page 17581) 96 81 66392 := join (a:=96) (n:=32) (m:=49) (z:=38199) (w:=28193) p17581x3_4 p17581x4_6
private theorem p17581x0_6 : Sum (page 17581) 0 177 22558 := join (a:=0) (n:=96) (m:=81) (z:=(-43834)) (w:=66392) p17581x0_3 p17581x3_6
private theorem r17581 : Mixed 17581 17582 := rect_one (certify (K:=313) (blocks:=177) (s:=(-647)) (t:=22558) (by decide +kernel) s17581x0_2 p17581x0_6 (by decide +kernel))
private theorem g17581 : Mixed 17582 17597 := from_sparse (skip_interval (n:=15) (w:=0x101202248206202018105602028400602) (by decide +kernel))
private theorem s17597x0_1 : Sum (candidate 17597) 1 192 (-273) := checked (by decide +kernel)
private theorem s17597x1_2 : Sum (candidate 17597) 193 121 (-699) := checked (by decide +kernel)
private theorem s17597x0_2 : Sum (candidate 17597) 1 313 (-972) := join (a:=1) (n:=192) (m:=121) (z:=(-273)) (w:=(-699)) s17597x0_1 s17597x1_2
private theorem p17597x0_1 : Sum (page 17597) 0 32 52359 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17597x1_2 : Sum (page 17597) 32 32 (-42148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17597x2_3 : Sum (page 17597) 64 32 (-53826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17597x1_3 : Sum (page 17597) 32 64 (-95974) := join (a:=32) (n:=32) (m:=32) (z:=(-42148)) (w:=(-53826)) p17597x1_2 p17597x2_3
private theorem p17597x0_3 : Sum (page 17597) 0 96 (-43615) := join (a:=0) (n:=32) (m:=64) (z:=52359) (w:=(-95974)) p17597x0_1 p17597x1_3
private theorem p17597x3_4 : Sum (page 17597) 96 32 38267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17597x4_5 : Sum (page 17597) 128 32 5697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17597x5_6 : Sum (page 17597) 160 17 22534 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17597x4_6 : Sum (page 17597) 128 49 28231 := join (a:=128) (n:=32) (m:=17) (z:=5697) (w:=22534) p17597x4_5 p17597x5_6
private theorem p17597x3_6 : Sum (page 17597) 96 81 66498 := join (a:=96) (n:=32) (m:=49) (z:=38267) (w:=28231) p17597x3_4 p17597x4_6
private theorem p17597x0_6 : Sum (page 17597) 0 177 22883 := join (a:=0) (n:=96) (m:=81) (z:=(-43615)) (w:=66498) p17597x0_3 p17597x3_6
private theorem r17597 : Mixed 17597 17598 := rect_one (certify (K:=313) (blocks:=177) (s:=(-972)) (t:=22883) (by decide +kernel) s17597x0_2 p17597x0_6 (by decide +kernel))
private theorem g17597 : Mixed 17598 17599 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s17599x0_1 : Sum (candidate 17599) 1 192 (-249) := checked (by decide +kernel)
private theorem s17599x1_2 : Sum (candidate 17599) 193 121 (-644) := checked (by decide +kernel)
private theorem s17599x0_2 : Sum (candidate 17599) 1 313 (-893) := join (a:=1) (n:=192) (m:=121) (z:=(-249)) (w:=(-644)) s17599x0_1 s17599x1_2
private theorem p17599x0_1 : Sum (page 17599) 0 32 52312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17599x1_2 : Sum (page 17599) 32 32 (-42196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17599x2_3 : Sum (page 17599) 64 32 (-53838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17599x1_3 : Sum (page 17599) 32 64 (-96034) := join (a:=32) (n:=32) (m:=32) (z:=(-42196)) (w:=(-53838)) p17599x1_2 p17599x2_3
private theorem p17599x0_3 : Sum (page 17599) 0 96 (-43722) := join (a:=0) (n:=32) (m:=64) (z:=52312) (w:=(-96034)) p17599x0_1 p17599x1_3
private theorem p17599x3_4 : Sum (page 17599) 96 32 38286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17599x4_5 : Sum (page 17599) 128 32 5735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17599x5_6 : Sum (page 17599) 160 17 22505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17599x4_6 : Sum (page 17599) 128 49 28240 := join (a:=128) (n:=32) (m:=17) (z:=5735) (w:=22505) p17599x4_5 p17599x5_6
private theorem p17599x3_6 : Sum (page 17599) 96 81 66526 := join (a:=96) (n:=32) (m:=49) (z:=38286) (w:=28240) p17599x3_4 p17599x4_6
private theorem p17599x0_6 : Sum (page 17599) 0 177 22804 := join (a:=0) (n:=96) (m:=81) (z:=(-43722)) (w:=66526) p17599x0_3 p17599x3_6
private theorem r17599 : Mixed 17599 17600 := rect_one (certify (K:=313) (blocks:=177) (s:=(-893)) (t:=22804) (by decide +kernel) s17599x0_2 p17599x0_6 (by decide +kernel))
private theorem g17599 : Mixed 17600 17609 := from_sparse (skip_interval (n:=9) (w:=0x8018080a040e8080640) (by decide +kernel))
private theorem s17609x0_1 : Sum (candidate 17609) 1 192 (-131) := checked (by decide +kernel)
private theorem s17609x1_2 : Sum (candidate 17609) 193 121 (-554) := checked (by decide +kernel)
private theorem s17609x0_2 : Sum (candidate 17609) 1 313 (-685) := join (a:=1) (n:=192) (m:=121) (z:=(-131)) (w:=(-554)) s17609x0_1 s17609x1_2
private theorem p17609x0_1 : Sum (page 17609) 0 32 52286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17609x1_2 : Sum (page 17609) 32 32 (-42123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17609x2_3 : Sum (page 17609) 64 32 (-53858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17609x1_3 : Sum (page 17609) 32 64 (-95981) := join (a:=32) (n:=32) (m:=32) (z:=(-42123)) (w:=(-53858)) p17609x1_2 p17609x2_3
private theorem p17609x0_3 : Sum (page 17609) 0 96 (-43695) := join (a:=0) (n:=32) (m:=64) (z:=52286) (w:=(-95981)) p17609x0_1 p17609x1_3
private theorem p17609x3_4 : Sum (page 17609) 96 32 38166 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17609x4_5 : Sum (page 17609) 128 32 5652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17609x5_6 : Sum (page 17609) 160 17 22473 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17609x4_6 : Sum (page 17609) 128 49 28125 := join (a:=128) (n:=32) (m:=17) (z:=5652) (w:=22473) p17609x4_5 p17609x5_6
private theorem p17609x3_6 : Sum (page 17609) 96 81 66291 := join (a:=96) (n:=32) (m:=49) (z:=38166) (w:=28125) p17609x3_4 p17609x4_6
private theorem p17609x0_6 : Sum (page 17609) 0 177 22596 := join (a:=0) (n:=96) (m:=81) (z:=(-43695)) (w:=66291) p17609x0_3 p17609x3_6
private theorem r17609 : Mixed 17609 17610 := rect_one (certify (K:=313) (blocks:=177) (s:=(-685)) (t:=22596) (by decide +kernel) s17609x0_2 p17609x0_6 (by decide +kernel))
private theorem g17609 : Mixed 17610 17623 := from_sparse (skip_interval (n:=13) (w:=0x2218100602278400a02048101602) (by decide +kernel))
private theorem s17623x0_1 : Sum (candidate 17623) 1 192 0 := checked (by decide +kernel)
private theorem s17623x1_2 : Sum (candidate 17623) 193 121 (-734) := checked (by decide +kernel)
private theorem s17623x0_2 : Sum (candidate 17623) 1 313 (-734) := join (a:=1) (n:=192) (m:=121) (z:=0) (w:=(-734)) s17623x0_1 s17623x1_2
private theorem p17623x0_1 : Sum (page 17623) 0 32 52290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17623x1_2 : Sum (page 17623) 32 32 (-42137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17623x2_3 : Sum (page 17623) 64 32 (-53741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17623x1_3 : Sum (page 17623) 32 64 (-95878) := join (a:=32) (n:=32) (m:=32) (z:=(-42137)) (w:=(-53741)) p17623x1_2 p17623x2_3
private theorem p17623x0_3 : Sum (page 17623) 0 96 (-43588) := join (a:=0) (n:=32) (m:=64) (z:=52290) (w:=(-95878)) p17623x0_1 p17623x1_3
private theorem p17623x3_4 : Sum (page 17623) 96 32 38139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17623x4_5 : Sum (page 17623) 128 32 5609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17623x5_6 : Sum (page 17623) 160 17 22485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17623x4_6 : Sum (page 17623) 128 49 28094 := join (a:=128) (n:=32) (m:=17) (z:=5609) (w:=22485) p17623x4_5 p17623x5_6
private theorem p17623x3_6 : Sum (page 17623) 96 81 66233 := join (a:=96) (n:=32) (m:=49) (z:=38139) (w:=28094) p17623x3_4 p17623x4_6
private theorem p17623x0_6 : Sum (page 17623) 0 177 22645 := join (a:=0) (n:=96) (m:=81) (z:=(-43588)) (w:=66233) p17623x0_3 p17623x3_6
private theorem r17623 : Mixed 17623 17624 := rect_one (certify (K:=313) (blocks:=177) (s:=(-734)) (t:=22645) (by decide +kernel) s17623x0_2 p17623x0_6 (by decide +kernel))
private theorem g17623 : Mixed 17624 17627 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s17627x0_1 : Sum (candidate 17627) 1 192 (-43) := checked (by decide +kernel)
private theorem s17627x1_2 : Sum (candidate 17627) 193 121 (-715) := checked (by decide +kernel)
private theorem s17627x0_2 : Sum (candidate 17627) 1 313 (-758) := join (a:=1) (n:=192) (m:=121) (z:=(-43)) (w:=(-715)) s17627x0_1 s17627x1_2
private theorem p17627x0_1 : Sum (page 17627) 0 32 52196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17627x1_2 : Sum (page 17627) 32 32 (-42077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17627x2_3 : Sum (page 17627) 64 32 (-53771) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17627x1_3 : Sum (page 17627) 32 64 (-95848) := join (a:=32) (n:=32) (m:=32) (z:=(-42077)) (w:=(-53771)) p17627x1_2 p17627x2_3
private theorem p17627x0_3 : Sum (page 17627) 0 96 (-43652) := join (a:=0) (n:=32) (m:=64) (z:=52196) (w:=(-95848)) p17627x0_1 p17627x1_3
private theorem p17627x3_4 : Sum (page 17627) 96 32 38211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17627x4_5 : Sum (page 17627) 128 32 5633 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17627x5_6 : Sum (page 17627) 160 17 22477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17627x4_6 : Sum (page 17627) 128 49 28110 := join (a:=128) (n:=32) (m:=17) (z:=5633) (w:=22477) p17627x4_5 p17627x5_6
private theorem p17627x3_6 : Sum (page 17627) 96 81 66321 := join (a:=96) (n:=32) (m:=49) (z:=38211) (w:=28110) p17627x3_4 p17627x4_6
private theorem p17627x0_6 : Sum (page 17627) 0 177 22669 := join (a:=0) (n:=96) (m:=81) (z:=(-43652)) (w:=66321) p17627x0_3 p17627x3_6
private theorem r17627 : Mixed 17627 17628 := rect_one (certify (K:=313) (blocks:=177) (s:=(-758)) (t:=22669) (by decide +kernel) s17627x0_2 p17627x0_6 (by decide +kernel))
private theorem g17627 : Mixed 17628 17657 := from_sparse (skip_interval (n:=29) (w:=0x801808fe04098081210038080a04018081a080f8080604028080e200d8087a04) (by decide +kernel))
private theorem s17657x0_1 : Sum (candidate 17657) 1 192 (-85) := checked (by decide +kernel)
private theorem s17657x1_2 : Sum (candidate 17657) 193 120 (-615) := checked (by decide +kernel)
private theorem s17657x0_2 : Sum (candidate 17657) 1 312 (-700) := join (a:=1) (n:=192) (m:=120) (z:=(-85)) (w:=(-615)) s17657x0_1 s17657x1_2
private theorem p17657x0_1 : Sum (page 17657) 0 32 52140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17657x1_2 : Sum (page 17657) 32 32 (-42036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17657x2_3 : Sum (page 17657) 64 32 (-53693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17657x1_3 : Sum (page 17657) 32 64 (-95729) := join (a:=32) (n:=32) (m:=32) (z:=(-42036)) (w:=(-53693)) p17657x1_2 p17657x2_3
private theorem p17657x0_3 : Sum (page 17657) 0 96 (-43589) := join (a:=0) (n:=32) (m:=64) (z:=52140) (w:=(-95729)) p17657x0_1 p17657x1_3
private theorem p17657x3_4 : Sum (page 17657) 96 32 38079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17657x4_5 : Sum (page 17657) 128 32 5646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17657x5_6 : Sum (page 17657) 160 17 22405 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17657x4_6 : Sum (page 17657) 128 49 28051 := join (a:=128) (n:=32) (m:=17) (z:=5646) (w:=22405) p17657x4_5 p17657x5_6
private theorem p17657x3_6 : Sum (page 17657) 96 81 66130 := join (a:=96) (n:=32) (m:=49) (z:=38079) (w:=28051) p17657x3_4 p17657x4_6
private theorem p17657x0_6 : Sum (page 17657) 0 177 22541 := join (a:=0) (n:=96) (m:=81) (z:=(-43589)) (w:=66130) p17657x0_3 p17657x3_6
private theorem r17657 : Mixed 17657 17658 := rect_one (certify (K:=312) (blocks:=177) (s:=(-700)) (t:=22541) (by decide +kernel) s17657x0_2 p17657x0_6 (by decide +kernel))
private theorem g17657 : Mixed 17658 17659 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s17659x0_1 : Sum (candidate 17659) 1 192 (-80) := checked (by decide +kernel)
private theorem s17659x1_2 : Sum (candidate 17659) 193 120 (-612) := checked (by decide +kernel)
private theorem s17659x0_2 : Sum (candidate 17659) 1 312 (-692) := join (a:=1) (n:=192) (m:=120) (z:=(-80)) (w:=(-612)) s17659x0_1 s17659x1_2
private theorem p17659x0_1 : Sum (page 17659) 0 32 52177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17659x1_2 : Sum (page 17659) 32 32 (-42110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17659x2_3 : Sum (page 17659) 64 32 (-53695) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17659x1_3 : Sum (page 17659) 32 64 (-95805) := join (a:=32) (n:=32) (m:=32) (z:=(-42110)) (w:=(-53695)) p17659x1_2 p17659x2_3
private theorem p17659x0_3 : Sum (page 17659) 0 96 (-43628) := join (a:=0) (n:=32) (m:=64) (z:=52177) (w:=(-95805)) p17659x0_1 p17659x1_3
private theorem p17659x3_4 : Sum (page 17659) 96 32 38105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17659x4_5 : Sum (page 17659) 128 32 5646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17659x5_6 : Sum (page 17659) 160 17 22410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17659x4_6 : Sum (page 17659) 128 49 28056 := join (a:=128) (n:=32) (m:=17) (z:=5646) (w:=22410) p17659x4_5 p17659x5_6
private theorem p17659x3_6 : Sum (page 17659) 96 81 66161 := join (a:=96) (n:=32) (m:=49) (z:=38105) (w:=28056) p17659x3_4 p17659x4_6
private theorem p17659x0_6 : Sum (page 17659) 0 177 22533 := join (a:=0) (n:=96) (m:=81) (z:=(-43628)) (w:=66161) p17659x0_3 p17659x3_6
private theorem r17659 : Mixed 17659 17660 := rect_one (certify (K:=312) (blocks:=177) (s:=(-692)) (t:=22533) (by decide +kernel) s17659x0_2 p17659x0_6 (by decide +kernel))
private theorem g17659 : Mixed 17660 17669 := from_sparse (skip_interval (n:=9) (w:=0x4048080a45088080604) (by decide +kernel))
private theorem s17669x0_1 : Sum (candidate 17669) 1 192 (-72) := checked (by decide +kernel)
private theorem s17669x1_2 : Sum (candidate 17669) 193 120 (-673) := checked (by decide +kernel)
private theorem s17669x0_2 : Sum (candidate 17669) 1 312 (-745) := join (a:=1) (n:=192) (m:=120) (z:=(-72)) (w:=(-673)) s17669x0_1 s17669x1_2
private theorem p17669x0_1 : Sum (page 17669) 0 32 52128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17669x1_2 : Sum (page 17669) 32 32 (-42021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17669x2_3 : Sum (page 17669) 64 32 (-53648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17669x1_3 : Sum (page 17669) 32 64 (-95669) := join (a:=32) (n:=32) (m:=32) (z:=(-42021)) (w:=(-53648)) p17669x1_2 p17669x2_3
private theorem p17669x0_3 : Sum (page 17669) 0 96 (-43541) := join (a:=0) (n:=32) (m:=64) (z:=52128) (w:=(-95669)) p17669x0_1 p17669x1_3
private theorem p17669x3_4 : Sum (page 17669) 96 32 38053 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17669x4_5 : Sum (page 17669) 128 32 5637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17669x5_6 : Sum (page 17669) 160 17 22437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17669x4_6 : Sum (page 17669) 128 49 28074 := join (a:=128) (n:=32) (m:=17) (z:=5637) (w:=22437) p17669x4_5 p17669x5_6
private theorem p17669x3_6 : Sum (page 17669) 96 81 66127 := join (a:=96) (n:=32) (m:=49) (z:=38053) (w:=28074) p17669x3_4 p17669x4_6
private theorem p17669x0_6 : Sum (page 17669) 0 177 22586 := join (a:=0) (n:=96) (m:=81) (z:=(-43541)) (w:=66127) p17669x0_3 p17669x3_6
private theorem r17669 : Mixed 17669 17670 := rect_one (certify (K:=312) (blocks:=177) (s:=(-745)) (t:=22586) (by decide +kernel) s17669x0_2 p17669x0_6 (by decide +kernel))
private theorem g17669 : Mixed 17670 17681 := from_sparse (skip_interval (n:=11) (w:=0x400602058103202018205202) (by decide +kernel))
private theorem s17681x0_1 : Sum (candidate 17681) 1 192 (-88) := checked (by decide +kernel)
private theorem s17681x1_2 : Sum (candidate 17681) 193 120 (-617) := checked (by decide +kernel)
private theorem s17681x0_2 : Sum (candidate 17681) 1 312 (-705) := join (a:=1) (n:=192) (m:=120) (z:=(-88)) (w:=(-617)) s17681x0_1 s17681x1_2
private theorem p17681x0_1 : Sum (page 17681) 0 32 52110 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17681x1_2 : Sum (page 17681) 32 32 (-42033) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17681x2_3 : Sum (page 17681) 64 32 (-53640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17681x1_3 : Sum (page 17681) 32 64 (-95673) := join (a:=32) (n:=32) (m:=32) (z:=(-42033)) (w:=(-53640)) p17681x1_2 p17681x2_3
private theorem p17681x0_3 : Sum (page 17681) 0 96 (-43563) := join (a:=0) (n:=32) (m:=64) (z:=52110) (w:=(-95673)) p17681x0_1 p17681x1_3
private theorem p17681x3_4 : Sum (page 17681) 96 32 38061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17681x4_5 : Sum (page 17681) 128 32 5631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17681x5_6 : Sum (page 17681) 160 17 22417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17681x4_6 : Sum (page 17681) 128 49 28048 := join (a:=128) (n:=32) (m:=17) (z:=5631) (w:=22417) p17681x4_5 p17681x5_6
private theorem p17681x3_6 : Sum (page 17681) 96 81 66109 := join (a:=96) (n:=32) (m:=49) (z:=38061) (w:=28048) p17681x3_4 p17681x4_6
private theorem p17681x0_6 : Sum (page 17681) 0 177 22546 := join (a:=0) (n:=96) (m:=81) (z:=(-43563)) (w:=66109) p17681x0_3 p17681x3_6
private theorem r17681 : Mixed 17681 17682 := rect_one (certify (K:=312) (blocks:=177) (s:=(-705)) (t:=22546) (by decide +kernel) s17681x0_2 p17681x0_6 (by decide +kernel))
private theorem g17681 : Mixed 17682 17683 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s17683x0_1 : Sum (candidate 17683) 1 192 67 := checked (by decide +kernel)
private theorem s17683x1_2 : Sum (candidate 17683) 193 120 (-754) := checked (by decide +kernel)
private theorem s17683x0_2 : Sum (candidate 17683) 1 312 (-687) := join (a:=1) (n:=192) (m:=120) (z:=67) (w:=(-754)) s17683x0_1 s17683x1_2
private theorem p17683x0_1 : Sum (page 17683) 0 32 52101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17683x1_2 : Sum (page 17683) 32 32 (-42007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17683x2_3 : Sum (page 17683) 64 32 (-53617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17683x1_3 : Sum (page 17683) 32 64 (-95624) := join (a:=32) (n:=32) (m:=32) (z:=(-42007)) (w:=(-53617)) p17683x1_2 p17683x2_3
private theorem p17683x0_3 : Sum (page 17683) 0 96 (-43523) := join (a:=0) (n:=32) (m:=64) (z:=52101) (w:=(-95624)) p17683x0_1 p17683x1_3
private theorem p17683x3_4 : Sum (page 17683) 96 32 38027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17683x4_5 : Sum (page 17683) 128 32 5605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17683x5_6 : Sum (page 17683) 160 17 22419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17683x4_6 : Sum (page 17683) 128 49 28024 := join (a:=128) (n:=32) (m:=17) (z:=5605) (w:=22419) p17683x4_5 p17683x5_6
private theorem p17683x3_6 : Sum (page 17683) 96 81 66051 := join (a:=96) (n:=32) (m:=49) (z:=38027) (w:=28024) p17683x3_4 p17683x4_6
private theorem p17683x0_6 : Sum (page 17683) 0 177 22528 := join (a:=0) (n:=96) (m:=81) (z:=(-43523)) (w:=66051) p17683x0_3 p17683x3_6
private theorem r17683 : Mixed 17683 17684 := rect_one (certify (K:=312) (blocks:=177) (s:=(-687)) (t:=22528) (by decide +kernel) s17683x0_2 p17683x0_6 (by decide +kernel))
private theorem g17683 : Mixed 17684 17707 := from_sparse (skip_interval (n:=23) (w:=0x80a08048083e04058080620028081a040180862080b8083604) (by decide +kernel))
private theorem s17707x0_1 : Sum (candidate 17707) 1 192 38 := checked (by decide +kernel)
private theorem s17707x1_2 : Sum (candidate 17707) 193 119 (-714) := checked (by decide +kernel)
private theorem s17707x0_2 : Sum (candidate 17707) 1 311 (-676) := join (a:=1) (n:=192) (m:=119) (z:=38) (w:=(-714)) s17707x0_1 s17707x1_2
private theorem p17707x0_1 : Sum (page 17707) 0 32 51981 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17707x1_2 : Sum (page 17707) 32 32 (-41881) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17707x2_3 : Sum (page 17707) 64 32 (-53556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17707x1_3 : Sum (page 17707) 32 64 (-95437) := join (a:=32) (n:=32) (m:=32) (z:=(-41881)) (w:=(-53556)) p17707x1_2 p17707x2_3
private theorem p17707x0_3 : Sum (page 17707) 0 96 (-43456) := join (a:=0) (n:=32) (m:=64) (z:=51981) (w:=(-95437)) p17707x0_1 p17707x1_3
private theorem p17707x3_4 : Sum (page 17707) 96 32 37911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17707x4_5 : Sum (page 17707) 128 32 5613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17707x5_6 : Sum (page 17707) 160 17 22379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17707x4_6 : Sum (page 17707) 128 49 27992 := join (a:=128) (n:=32) (m:=17) (z:=5613) (w:=22379) p17707x4_5 p17707x5_6
private theorem p17707x3_6 : Sum (page 17707) 96 81 65903 := join (a:=96) (n:=32) (m:=49) (z:=37911) (w:=27992) p17707x3_4 p17707x4_6
private theorem p17707x0_6 : Sum (page 17707) 0 177 22447 := join (a:=0) (n:=96) (m:=81) (z:=(-43456)) (w:=65903) p17707x0_3 p17707x3_6
private theorem r17707 : Mixed 17707 17708 := rect_one (certify (K:=311) (blocks:=177) (s:=(-676)) (t:=22447) (by decide +kernel) s17707x0_2 p17707x0_6 (by decide +kernel))
private theorem g17707 : Mixed 17708 17713 := from_sparse (skip_interval (n:=5) (w:=0x102c8080604) (by decide +kernel))
private theorem s17713x0_1 : Sum (candidate 17713) 1 192 (-64) := checked (by decide +kernel)
private theorem s17713x1_2 : Sum (candidate 17713) 193 119 (-670) := checked (by decide +kernel)
private theorem s17713x0_2 : Sum (candidate 17713) 1 311 (-734) := join (a:=1) (n:=192) (m:=119) (z:=(-64)) (w:=(-670)) s17713x0_1 s17713x1_2
private theorem p17713x0_1 : Sum (page 17713) 0 32 51990 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17713x1_2 : Sum (page 17713) 32 32 (-41912) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17713x2_3 : Sum (page 17713) 64 32 (-53510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17713x1_3 : Sum (page 17713) 32 64 (-95422) := join (a:=32) (n:=32) (m:=32) (z:=(-41912)) (w:=(-53510)) p17713x1_2 p17713x2_3
private theorem p17713x0_3 : Sum (page 17713) 0 96 (-43432) := join (a:=0) (n:=32) (m:=64) (z:=51990) (w:=(-95422)) p17713x0_1 p17713x1_3
private theorem p17713x3_4 : Sum (page 17713) 96 32 37950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17713x4_5 : Sum (page 17713) 128 32 5638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17713x5_6 : Sum (page 17713) 160 17 22349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17713x4_6 : Sum (page 17713) 128 49 27987 := join (a:=128) (n:=32) (m:=17) (z:=5638) (w:=22349) p17713x4_5 p17713x5_6
private theorem p17713x3_6 : Sum (page 17713) 96 81 65937 := join (a:=96) (n:=32) (m:=49) (z:=37950) (w:=27987) p17713x3_4 p17713x4_6
private theorem p17713x0_6 : Sum (page 17713) 0 177 22505 := join (a:=0) (n:=96) (m:=81) (z:=(-43432)) (w:=65937) p17713x0_3 p17713x3_6
private theorem r17713 : Mixed 17713 17714 := rect_one (certify (K:=311) (blocks:=177) (s:=(-734)) (t:=22505) (by decide +kernel) s17713x0_2 p17713x0_6 (by decide +kernel))
private theorem g17713 : Mixed 17714 17729 := from_sparse (skip_interval (n:=15) (w:=0x10006020c8104a02048201a02038100602) (by decide +kernel))
private theorem s17729x0_1 : Sum (candidate 17729) 1 192 16 := checked (by decide +kernel)
private theorem s17729x1_2 : Sum (candidate 17729) 193 119 (-753) := checked (by decide +kernel)
private theorem s17729x0_2 : Sum (candidate 17729) 1 311 (-737) := join (a:=1) (n:=192) (m:=119) (z:=16) (w:=(-753)) s17729x0_1 s17729x1_2
private theorem p17729x0_1 : Sum (page 17729) 0 32 51948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17729x1_2 : Sum (page 17729) 32 32 (-41861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17729x2_3 : Sum (page 17729) 64 32 (-53517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17729x1_3 : Sum (page 17729) 32 64 (-95378) := join (a:=32) (n:=32) (m:=32) (z:=(-41861)) (w:=(-53517)) p17729x1_2 p17729x2_3
private theorem p17729x0_3 : Sum (page 17729) 0 96 (-43430) := join (a:=0) (n:=32) (m:=64) (z:=51948) (w:=(-95378)) p17729x0_1 p17729x1_3
private theorem p17729x3_4 : Sum (page 17729) 96 32 37959 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17729x4_5 : Sum (page 17729) 128 32 5625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17729x5_6 : Sum (page 17729) 160 17 22354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17729x4_6 : Sum (page 17729) 128 49 27979 := join (a:=128) (n:=32) (m:=17) (z:=5625) (w:=22354) p17729x4_5 p17729x5_6
private theorem p17729x3_6 : Sum (page 17729) 96 81 65938 := join (a:=96) (n:=32) (m:=49) (z:=37959) (w:=27979) p17729x3_4 p17729x4_6
private theorem p17729x0_6 : Sum (page 17729) 0 177 22508 := join (a:=0) (n:=96) (m:=81) (z:=(-43430)) (w:=65938) p17729x0_3 p17729x3_6
private theorem r17729 : Mixed 17729 17730 := rect_one (certify (K:=311) (blocks:=177) (s:=(-737)) (t:=22508) (by decide +kernel) s17729x0_2 p17729x0_6 (by decide +kernel))
private theorem g17729 : Mixed 17730 17737 := from_sparse (skip_interval (n:=7) (w:=0x200a02018100e02) (by decide +kernel))
private theorem s17737x0_1 : Sum (candidate 17737) 1 192 1 := checked (by decide +kernel)
private theorem s17737x1_2 : Sum (candidate 17737) 193 120 (-643) := checked (by decide +kernel)
private theorem s17737x0_2 : Sum (candidate 17737) 1 312 (-642) := join (a:=1) (n:=192) (m:=120) (z:=1) (w:=(-643)) s17737x0_1 s17737x1_2
private theorem p17737x0_1 : Sum (page 17737) 0 32 51919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17737x1_2 : Sum (page 17737) 32 32 (-41848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17737x2_3 : Sum (page 17737) 64 32 (-53406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17737x1_3 : Sum (page 17737) 32 64 (-95254) := join (a:=32) (n:=32) (m:=32) (z:=(-41848)) (w:=(-53406)) p17737x1_2 p17737x2_3
private theorem p17737x0_3 : Sum (page 17737) 0 96 (-43335) := join (a:=0) (n:=32) (m:=64) (z:=51919) (w:=(-95254)) p17737x0_1 p17737x1_3
private theorem p17737x3_4 : Sum (page 17737) 96 32 37865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17737x4_5 : Sum (page 17737) 128 32 5624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17737x5_6 : Sum (page 17737) 160 16 20457 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17737x4_6 : Sum (page 17737) 128 48 26081 := join (a:=128) (n:=32) (m:=16) (z:=5624) (w:=20457) p17737x4_5 p17737x5_6
private theorem p17737x3_6 : Sum (page 17737) 96 80 63946 := join (a:=96) (n:=32) (m:=48) (z:=37865) (w:=26081) p17737x3_4 p17737x4_6
private theorem p17737x0_6 : Sum (page 17737) 0 176 20611 := join (a:=0) (n:=96) (m:=80) (z:=(-43335)) (w:=63946) p17737x0_3 p17737x3_6
private theorem r17737 : Mixed 17737 17738 := rect_one (certify (K:=312) (blocks:=176) (s:=(-642)) (t:=20611) (by decide +kernel) s17737x0_2 p17737x0_6 (by decide +kernel))
private theorem g17737 : Mixed 17738 17747 := from_sparse (skip_interval (n:=9) (w:=0x2018401602388109202) (by decide +kernel))
private theorem s17747x0_1 : Sum (candidate 17747) 1 192 3 := checked (by decide +kernel)
private theorem s17747x1_2 : Sum (candidate 17747) 193 120 (-702) := checked (by decide +kernel)
private theorem s17747x0_2 : Sum (candidate 17747) 1 312 (-699) := join (a:=1) (n:=192) (m:=120) (z:=3) (w:=(-702)) s17747x0_1 s17747x1_2
private theorem p17747x0_1 : Sum (page 17747) 0 32 51900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17747x1_2 : Sum (page 17747) 32 32 (-41805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17747x2_3 : Sum (page 17747) 64 32 (-53370) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17747x1_3 : Sum (page 17747) 32 64 (-95175) := join (a:=32) (n:=32) (m:=32) (z:=(-41805)) (w:=(-53370)) p17747x1_2 p17747x2_3
private theorem p17747x0_3 : Sum (page 17747) 0 96 (-43275) := join (a:=0) (n:=32) (m:=64) (z:=51900) (w:=(-95175)) p17747x0_1 p17747x1_3
private theorem p17747x3_4 : Sum (page 17747) 96 32 37827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17747x4_5 : Sum (page 17747) 128 32 5658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17747x5_6 : Sum (page 17747) 160 16 20458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17747x4_6 : Sum (page 17747) 128 48 26116 := join (a:=128) (n:=32) (m:=16) (z:=5658) (w:=20458) p17747x4_5 p17747x5_6
private theorem p17747x3_6 : Sum (page 17747) 96 80 63943 := join (a:=96) (n:=32) (m:=48) (z:=37827) (w:=26116) p17747x3_4 p17747x4_6
private theorem p17747x0_6 : Sum (page 17747) 0 176 20668 := join (a:=0) (n:=96) (m:=80) (z:=(-43275)) (w:=63943) p17747x0_3 p17747x3_6
private theorem r17747 : Mixed 17747 17748 := rect_one (certify (K:=312) (blocks:=176) (s:=(-699)) (t:=20668) (by decide +kernel) s17747x0_2 p17747x0_6 (by decide +kernel))
private theorem g17747 : Mixed 17748 17749 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s17749x0_1 : Sum (candidate 17749) 1 192 86 := checked (by decide +kernel)
private theorem s17749x1_2 : Sum (candidate 17749) 193 120 (-704) := checked (by decide +kernel)
private theorem s17749x0_2 : Sum (candidate 17749) 1 312 (-618) := join (a:=1) (n:=192) (m:=120) (z:=86) (w:=(-704)) s17749x0_1 s17749x1_2
private theorem p17749x0_1 : Sum (page 17749) 0 32 51869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17749x1_2 : Sum (page 17749) 32 32 (-41836) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17749x2_3 : Sum (page 17749) 64 32 (-53395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17749x1_3 : Sum (page 17749) 32 64 (-95231) := join (a:=32) (n:=32) (m:=32) (z:=(-41836)) (w:=(-53395)) p17749x1_2 p17749x2_3
private theorem p17749x0_3 : Sum (page 17749) 0 96 (-43362) := join (a:=0) (n:=32) (m:=64) (z:=51869) (w:=(-95231)) p17749x0_1 p17749x1_3
private theorem p17749x3_4 : Sum (page 17749) 96 32 37869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17749x4_5 : Sum (page 17749) 128 32 5657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17749x5_6 : Sum (page 17749) 160 16 20423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17749x4_6 : Sum (page 17749) 128 48 26080 := join (a:=128) (n:=32) (m:=16) (z:=5657) (w:=20423) p17749x4_5 p17749x5_6
private theorem p17749x3_6 : Sum (page 17749) 96 80 63949 := join (a:=96) (n:=32) (m:=48) (z:=37869) (w:=26080) p17749x3_4 p17749x4_6
private theorem p17749x0_6 : Sum (page 17749) 0 176 20587 := join (a:=0) (n:=96) (m:=80) (z:=(-43362)) (w:=63949) p17749x0_3 p17749x3_6
private theorem r17749 : Mixed 17749 17750 := rect_one (certify (K:=312) (blocks:=176) (s:=(-618)) (t:=20587) (by decide +kernel) s17749x0_2 p17749x0_6 (by decide +kernel))
private theorem g17749 : Mixed 17750 17761 := from_sparse (skip_interval (n:=11) (w:=0x800e02048100a02148200602) (by decide +kernel))
private theorem s17761x0_1 : Sum (candidate 17761) 1 192 64 := checked (by decide +kernel)
private theorem s17761x1_2 : Sum (candidate 17761) 193 120 (-723) := checked (by decide +kernel)
private theorem s17761x0_2 : Sum (candidate 17761) 1 312 (-659) := join (a:=1) (n:=192) (m:=120) (z:=64) (w:=(-723)) s17761x0_1 s17761x1_2
private theorem p17761x0_1 : Sum (page 17761) 0 32 51874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17761x1_2 : Sum (page 17761) 32 32 (-41768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17761x2_3 : Sum (page 17761) 64 32 (-53376) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17761x1_3 : Sum (page 17761) 32 64 (-95144) := join (a:=32) (n:=32) (m:=32) (z:=(-41768)) (w:=(-53376)) p17761x1_2 p17761x2_3
private theorem p17761x0_3 : Sum (page 17761) 0 96 (-43270) := join (a:=0) (n:=32) (m:=64) (z:=51874) (w:=(-95144)) p17761x0_1 p17761x1_3
private theorem p17761x3_4 : Sum (page 17761) 96 32 37900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17761x4_5 : Sum (page 17761) 128 32 5557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17761x5_6 : Sum (page 17761) 160 16 20441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17761x4_6 : Sum (page 17761) 128 48 25998 := join (a:=128) (n:=32) (m:=16) (z:=5557) (w:=20441) p17761x4_5 p17761x5_6
private theorem p17761x3_6 : Sum (page 17761) 96 80 63898 := join (a:=96) (n:=32) (m:=48) (z:=37900) (w:=25998) p17761x3_4 p17761x4_6
private theorem p17761x0_6 : Sum (page 17761) 0 176 20628 := join (a:=0) (n:=96) (m:=80) (z:=(-43270)) (w:=63898) p17761x0_3 p17761x3_6
private theorem r17761 : Mixed 17761 17762 := rect_one (certify (K:=312) (blocks:=176) (s:=(-659)) (t:=20628) (by decide +kernel) s17761x0_2 p17761x0_6 (by decide +kernel))
private theorem g17761 : Mixed 17762 17783 := from_sparse (skip_interval (n:=21) (w:=0x2018102e020e8401202038101a0201820da02028100602) (by decide +kernel))
private theorem s17783x0_1 : Sum (candidate 17783) 1 192 (-2) := checked (by decide +kernel)
private theorem s17783x1_2 : Sum (candidate 17783) 193 120 (-648) := checked (by decide +kernel)
private theorem s17783x0_2 : Sum (candidate 17783) 1 312 (-650) := join (a:=1) (n:=192) (m:=120) (z:=(-2)) (w:=(-648)) s17783x0_1 s17783x1_2
private theorem p17783x0_1 : Sum (page 17783) 0 32 51804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17783x1_2 : Sum (page 17783) 32 32 (-41695) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17783x2_3 : Sum (page 17783) 64 32 (-53337) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17783x1_3 : Sum (page 17783) 32 64 (-95032) := join (a:=32) (n:=32) (m:=32) (z:=(-41695)) (w:=(-53337)) p17783x1_2 p17783x2_3
private theorem p17783x0_3 : Sum (page 17783) 0 96 (-43228) := join (a:=0) (n:=32) (m:=64) (z:=51804) (w:=(-95032)) p17783x0_1 p17783x1_3
private theorem p17783x3_4 : Sum (page 17783) 96 32 37804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17783x4_5 : Sum (page 17783) 128 32 5624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17783x5_6 : Sum (page 17783) 160 16 20419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17783x4_6 : Sum (page 17783) 128 48 26043 := join (a:=128) (n:=32) (m:=16) (z:=5624) (w:=20419) p17783x4_5 p17783x5_6
private theorem p17783x3_6 : Sum (page 17783) 96 80 63847 := join (a:=96) (n:=32) (m:=48) (z:=37804) (w:=26043) p17783x3_4 p17783x4_6
private theorem p17783x0_6 : Sum (page 17783) 0 176 20619 := join (a:=0) (n:=96) (m:=80) (z:=(-43228)) (w:=63847) p17783x0_3 p17783x3_6
private theorem r17783 : Mixed 17783 17784 := rect_one (certify (K:=312) (blocks:=176) (s:=(-650)) (t:=20619) (by decide +kernel) s17783x0_2 p17783x0_6 (by decide +kernel))
private theorem g17783 : Mixed 17784 17789 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s17789x0_1 : Sum (candidate 17789) 1 192 52 := checked (by decide +kernel)
private theorem s17789x1_2 : Sum (candidate 17789) 193 119 (-793) := checked (by decide +kernel)
private theorem s17789x0_2 : Sum (candidate 17789) 1 311 (-741) := join (a:=1) (n:=192) (m:=119) (z:=52) (w:=(-793)) s17789x0_1 s17789x1_2
private theorem p17789x0_1 : Sum (page 17789) 0 32 51791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17789x1_2 : Sum (page 17789) 32 32 (-41767) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17789x2_3 : Sum (page 17789) 64 32 (-53251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17789x1_3 : Sum (page 17789) 32 64 (-95018) := join (a:=32) (n:=32) (m:=32) (z:=(-41767)) (w:=(-53251)) p17789x1_2 p17789x2_3
private theorem p17789x0_3 : Sum (page 17789) 0 96 (-43227) := join (a:=0) (n:=32) (m:=64) (z:=51791) (w:=(-95018)) p17789x0_1 p17789x1_3
private theorem p17789x3_4 : Sum (page 17789) 96 32 37816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17789x4_5 : Sum (page 17789) 128 32 5625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17789x5_6 : Sum (page 17789) 160 16 20432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17789x4_6 : Sum (page 17789) 128 48 26057 := join (a:=128) (n:=32) (m:=16) (z:=5625) (w:=20432) p17789x4_5 p17789x5_6
private theorem p17789x3_6 : Sum (page 17789) 96 80 63873 := join (a:=96) (n:=32) (m:=48) (z:=37816) (w:=26057) p17789x3_4 p17789x4_6
private theorem p17789x0_6 : Sum (page 17789) 0 176 20646 := join (a:=0) (n:=96) (m:=80) (z:=(-43227)) (w:=63873) p17789x0_3 p17789x3_6
private theorem r17789 : Mixed 17789 17790 := rect_one (certify (K:=311) (blocks:=176) (s:=(-741)) (t:=20646) (by decide +kernel) s17789x0_2 p17789x0_6 (by decide +kernel))
private theorem g17789 : Mixed 17790 17791 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s17791x0_1 : Sum (candidate 17791) 1 192 108 := checked (by decide +kernel)
private theorem s17791x1_2 : Sum (candidate 17791) 193 119 (-821) := checked (by decide +kernel)
private theorem s17791x0_2 : Sum (candidate 17791) 1 311 (-713) := join (a:=1) (n:=192) (m:=119) (z:=108) (w:=(-821)) s17791x0_1 s17791x1_2
private theorem p17791x0_1 : Sum (page 17791) 0 32 51755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17791x1_2 : Sum (page 17791) 32 32 (-41823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17791x2_3 : Sum (page 17791) 64 32 (-53261) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17791x1_3 : Sum (page 17791) 32 64 (-95084) := join (a:=32) (n:=32) (m:=32) (z:=(-41823)) (w:=(-53261)) p17791x1_2 p17791x2_3
private theorem p17791x0_3 : Sum (page 17791) 0 96 (-43329) := join (a:=0) (n:=32) (m:=64) (z:=51755) (w:=(-95084)) p17791x0_1 p17791x1_3
private theorem p17791x3_4 : Sum (page 17791) 96 32 37866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17791x4_5 : Sum (page 17791) 128 32 5651 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17791x5_6 : Sum (page 17791) 160 16 20430 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17791x4_6 : Sum (page 17791) 128 48 26081 := join (a:=128) (n:=32) (m:=16) (z:=5651) (w:=20430) p17791x4_5 p17791x5_6
private theorem p17791x3_6 : Sum (page 17791) 96 80 63947 := join (a:=96) (n:=32) (m:=48) (z:=37866) (w:=26081) p17791x3_4 p17791x4_6
private theorem p17791x0_6 : Sum (page 17791) 0 176 20618 := join (a:=0) (n:=96) (m:=80) (z:=(-43329)) (w:=63947) p17791x0_3 p17791x3_6
private theorem r17791 : Mixed 17791 17792 := rect_one (certify (K:=311) (blocks:=176) (s:=(-713)) (t:=20618) (by decide +kernel) s17791x0_2 p17791x0_6 (by decide +kernel))
private theorem g17791 : Mixed 17792 17807 := from_sparse (skip_interval (n:=15) (w:=0x80604098080e08018081a04028083680) (by decide +kernel))
private theorem s17807x0_1 : Sum (candidate 17807) 1 192 168 := checked (by decide +kernel)
private theorem s17807x1_2 : Sum (candidate 17807) 193 119 (-802) := checked (by decide +kernel)
private theorem s17807x0_2 : Sum (candidate 17807) 1 311 (-634) := join (a:=1) (n:=192) (m:=119) (z:=168) (w:=(-802)) s17807x0_1 s17807x1_2
private theorem p17807x0_1 : Sum (page 17807) 0 32 51731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17807x1_2 : Sum (page 17807) 32 32 (-41724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17807x2_3 : Sum (page 17807) 64 32 (-53177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17807x1_3 : Sum (page 17807) 32 64 (-94901) := join (a:=32) (n:=32) (m:=32) (z:=(-41724)) (w:=(-53177)) p17807x1_2 p17807x2_3
private theorem p17807x0_3 : Sum (page 17807) 0 96 (-43170) := join (a:=0) (n:=32) (m:=64) (z:=51731) (w:=(-94901)) p17807x0_1 p17807x1_3
private theorem p17807x3_4 : Sum (page 17807) 96 32 37743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17807x4_5 : Sum (page 17807) 128 32 5579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17807x5_6 : Sum (page 17807) 160 16 20387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17807x4_6 : Sum (page 17807) 128 48 25966 := join (a:=128) (n:=32) (m:=16) (z:=5579) (w:=20387) p17807x4_5 p17807x5_6
private theorem p17807x3_6 : Sum (page 17807) 96 80 63709 := join (a:=96) (n:=32) (m:=48) (z:=37743) (w:=25966) p17807x3_4 p17807x4_6
private theorem p17807x0_6 : Sum (page 17807) 0 176 20539 := join (a:=0) (n:=96) (m:=80) (z:=(-43170)) (w:=63709) p17807x0_3 p17807x3_6
private theorem r17807 : Mixed 17807 17808 := rect_one (certify (K:=311) (blocks:=176) (s:=(-634)) (t:=20539) (by decide +kernel) s17807x0_2 p17807x0_6 (by decide +kernel))
private theorem g17807 : Mixed 17808 17827 := from_sparse (skip_interval (n:=19) (w:=0x83220018088e04338080608028085e04048081610) (by decide +kernel))
private theorem s17827x0_1 : Sum (candidate 17827) 1 192 72 := checked (by decide +kernel)
private theorem s17827x1_2 : Sum (candidate 17827) 193 119 (-760) := checked (by decide +kernel)
private theorem s17827x0_2 : Sum (candidate 17827) 1 311 (-688) := join (a:=1) (n:=192) (m:=119) (z:=72) (w:=(-760)) s17827x0_1 s17827x1_2
private theorem p17827x0_1 : Sum (page 17827) 0 32 51618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17827x1_2 : Sum (page 17827) 32 32 (-41606) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17827x2_3 : Sum (page 17827) 64 32 (-53139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17827x1_3 : Sum (page 17827) 32 64 (-94745) := join (a:=32) (n:=32) (m:=32) (z:=(-41606)) (w:=(-53139)) p17827x1_2 p17827x2_3
private theorem p17827x0_3 : Sum (page 17827) 0 96 (-43127) := join (a:=0) (n:=32) (m:=64) (z:=51618) (w:=(-94745)) p17827x0_1 p17827x1_3
private theorem p17827x3_4 : Sum (page 17827) 96 32 37763 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17827x4_5 : Sum (page 17827) 128 32 5599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17827x5_6 : Sum (page 17827) 160 16 20358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17827x4_6 : Sum (page 17827) 128 48 25957 := join (a:=128) (n:=32) (m:=16) (z:=5599) (w:=20358) p17827x4_5 p17827x5_6
private theorem p17827x3_6 : Sum (page 17827) 96 80 63720 := join (a:=96) (n:=32) (m:=48) (z:=37763) (w:=25957) p17827x3_4 p17827x4_6
private theorem p17827x0_6 : Sum (page 17827) 0 176 20593 := join (a:=0) (n:=96) (m:=80) (z:=(-43127)) (w:=63720) p17827x0_3 p17827x3_6
private theorem r17827 : Mixed 17827 17828 := rect_one (certify (K:=311) (blocks:=176) (s:=(-688)) (t:=20593) (by decide +kernel) s17827x0_2 p17827x0_6 (by decide +kernel))
private theorem g17827 : Mixed 17828 17837 := from_sparse (skip_interval (n:=9) (w:=0x4018082208058081204) (by decide +kernel))
private theorem s17837x0_1 : Sum (candidate 17837) 1 192 86 := checked (by decide +kernel)
private theorem s17837x1_2 : Sum (candidate 17837) 193 119 (-692) := checked (by decide +kernel)
private theorem s17837x0_2 : Sum (candidate 17837) 1 311 (-606) := join (a:=1) (n:=192) (m:=119) (z:=86) (w:=(-692)) s17837x0_1 s17837x1_2
private theorem p17837x0_1 : Sum (page 17837) 0 32 51612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17837x1_2 : Sum (page 17837) 32 32 (-41671) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17837x2_3 : Sum (page 17837) 64 32 (-53118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17837x1_3 : Sum (page 17837) 32 64 (-94789) := join (a:=32) (n:=32) (m:=32) (z:=(-41671)) (w:=(-53118)) p17837x1_2 p17837x2_3
private theorem p17837x0_3 : Sum (page 17837) 0 96 (-43177) := join (a:=0) (n:=32) (m:=64) (z:=51612) (w:=(-94789)) p17837x0_1 p17837x1_3
private theorem p17837x3_4 : Sum (page 17837) 96 32 37689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17837x4_5 : Sum (page 17837) 128 32 5657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17837x5_6 : Sum (page 17837) 160 16 20342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17837x4_6 : Sum (page 17837) 128 48 25999 := join (a:=128) (n:=32) (m:=16) (z:=5657) (w:=20342) p17837x4_5 p17837x5_6
private theorem p17837x3_6 : Sum (page 17837) 96 80 63688 := join (a:=96) (n:=32) (m:=48) (z:=37689) (w:=25999) p17837x3_4 p17837x4_6
private theorem p17837x0_6 : Sum (page 17837) 0 176 20511 := join (a:=0) (n:=96) (m:=80) (z:=(-43177)) (w:=63688) p17837x0_3 p17837x3_6
private theorem r17837 : Mixed 17837 17838 := rect_one (certify (K:=311) (blocks:=176) (s:=(-606)) (t:=20511) (by decide +kernel) s17837x0_2 p17837x0_6 (by decide +kernel))
private theorem g17837 : Mixed 17838 17839 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s17839x0_1 : Sum (candidate 17839) 1 192 122 := checked (by decide +kernel)
private theorem s17839x1_2 : Sum (candidate 17839) 193 119 (-634) := checked (by decide +kernel)
private theorem s17839x0_2 : Sum (candidate 17839) 1 311 (-512) := join (a:=1) (n:=192) (m:=119) (z:=122) (w:=(-634)) s17839x0_1 s17839x1_2
private theorem p17839x0_1 : Sum (page 17839) 0 32 51683 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17839x1_2 : Sum (page 17839) 32 32 (-41733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17839x2_3 : Sum (page 17839) 64 32 (-53199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17839x1_3 : Sum (page 17839) 32 64 (-94932) := join (a:=32) (n:=32) (m:=32) (z:=(-41733)) (w:=(-53199)) p17839x1_2 p17839x2_3
private theorem p17839x0_3 : Sum (page 17839) 0 96 (-43249) := join (a:=0) (n:=32) (m:=64) (z:=51683) (w:=(-94932)) p17839x0_1 p17839x1_3
private theorem p17839x3_4 : Sum (page 17839) 96 32 37684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17839x4_5 : Sum (page 17839) 128 32 5621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17839x5_6 : Sum (page 17839) 160 16 20361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17839x4_6 : Sum (page 17839) 128 48 25982 := join (a:=128) (n:=32) (m:=16) (z:=5621) (w:=20361) p17839x4_5 p17839x5_6
private theorem p17839x3_6 : Sum (page 17839) 96 80 63666 := join (a:=96) (n:=32) (m:=48) (z:=37684) (w:=25982) p17839x3_4 p17839x4_6
private theorem p17839x0_6 : Sum (page 17839) 0 176 20417 := join (a:=0) (n:=96) (m:=80) (z:=(-43249)) (w:=63666) p17839x0_3 p17839x3_6
private theorem r17839 : Mixed 17839 17840 := rect_one (certify (K:=311) (blocks:=176) (s:=(-512)) (t:=20417) (by decide +kernel) s17839x0_2 p17839x0_6 (by decide +kernel))
private theorem g17839 : Mixed 17840 17851 := from_sparse (skip_interval (n:=11) (w:=0x81a080d8080a04038080610) (by decide +kernel))
private theorem s17851x0_1 : Sum (candidate 17851) 1 192 133 := checked (by decide +kernel)
private theorem s17851x1_2 : Sum (candidate 17851) 193 118 (-829) := checked (by decide +kernel)
private theorem s17851x0_2 : Sum (candidate 17851) 1 310 (-696) := join (a:=1) (n:=192) (m:=118) (z:=133) (w:=(-829)) s17851x0_1 s17851x1_2
private theorem p17851x0_1 : Sum (page 17851) 0 32 51596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17851x1_2 : Sum (page 17851) 32 32 (-41617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17851x2_3 : Sum (page 17851) 64 32 (-53056) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17851x1_3 : Sum (page 17851) 32 64 (-94673) := join (a:=32) (n:=32) (m:=32) (z:=(-41617)) (w:=(-53056)) p17851x1_2 p17851x2_3
private theorem p17851x0_3 : Sum (page 17851) 0 96 (-43077) := join (a:=0) (n:=32) (m:=64) (z:=51596) (w:=(-94673)) p17851x0_1 p17851x1_3
private theorem p17851x3_4 : Sum (page 17851) 96 32 37645 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17851x4_5 : Sum (page 17851) 128 32 5618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17851x5_6 : Sum (page 17851) 160 16 20351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17851x4_6 : Sum (page 17851) 128 48 25969 := join (a:=128) (n:=32) (m:=16) (z:=5618) (w:=20351) p17851x4_5 p17851x5_6
private theorem p17851x3_6 : Sum (page 17851) 96 80 63614 := join (a:=96) (n:=32) (m:=48) (z:=37645) (w:=25969) p17851x3_4 p17851x4_6
private theorem p17851x0_6 : Sum (page 17851) 0 176 20537 := join (a:=0) (n:=96) (m:=80) (z:=(-43077)) (w:=63614) p17851x0_3 p17851x3_6
private theorem r17851 : Mixed 17851 17852 := rect_one (certify (K:=310) (blocks:=176) (s:=(-696)) (t:=20537) (by decide +kernel) s17851x0_2 p17851x0_6 (by decide +kernel))
private theorem g17851 : Mixed 17852 17863 := from_sparse (skip_interval (n:=11) (w:=0x86a04018080e40028080604) (by decide +kernel))
private theorem s17863x0_1 : Sum (candidate 17863) 1 192 177 := checked (by decide +kernel)
private theorem s17863x1_2 : Sum (candidate 17863) 193 118 (-779) := checked (by decide +kernel)
private theorem s17863x0_2 : Sum (candidate 17863) 1 310 (-602) := join (a:=1) (n:=192) (m:=118) (z:=177) (w:=(-779)) s17863x0_1 s17863x1_2
private theorem p17863x0_1 : Sum (page 17863) 0 32 51506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17863x1_2 : Sum (page 17863) 32 32 (-41492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17863x2_3 : Sum (page 17863) 64 32 (-53061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17863x1_3 : Sum (page 17863) 32 64 (-94553) := join (a:=32) (n:=32) (m:=32) (z:=(-41492)) (w:=(-53061)) p17863x1_2 p17863x2_3
private theorem p17863x0_3 : Sum (page 17863) 0 96 (-43047) := join (a:=0) (n:=32) (m:=64) (z:=51506) (w:=(-94553)) p17863x0_1 p17863x1_3
private theorem p17863x3_4 : Sum (page 17863) 96 32 37629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17863x4_5 : Sum (page 17863) 128 32 5547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17863x5_6 : Sum (page 17863) 160 16 20314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17863x4_6 : Sum (page 17863) 128 48 25861 := join (a:=128) (n:=32) (m:=16) (z:=5547) (w:=20314) p17863x4_5 p17863x5_6
private theorem p17863x3_6 : Sum (page 17863) 96 80 63490 := join (a:=96) (n:=32) (m:=48) (z:=37629) (w:=25861) p17863x3_4 p17863x4_6
private theorem p17863x0_6 : Sum (page 17863) 0 176 20443 := join (a:=0) (n:=96) (m:=80) (z:=(-43047)) (w:=63490) p17863x0_3 p17863x3_6
private theorem r17863 : Mixed 17863 17864 := rect_one (certify (K:=310) (blocks:=176) (s:=(-602)) (t:=20443) (by decide +kernel) s17863x0_2 p17863x0_6 (by decide +kernel))
private theorem g17863 : Mixed 17864 17881 := from_sparse (skip_interval (n:=17) (w:=0x80980806043e8087a1001808d604088081208) (by decide +kernel))
private theorem s17881x0_1 : Sum (candidate 17881) 1 192 214 := checked (by decide +kernel)
private theorem s17881x1_2 : Sum (candidate 17881) 193 118 (-964) := checked (by decide +kernel)
private theorem s17881x0_2 : Sum (candidate 17881) 1 310 (-750) := join (a:=1) (n:=192) (m:=118) (z:=214) (w:=(-964)) s17881x0_1 s17881x1_2
private theorem p17881x0_1 : Sum (page 17881) 0 32 51495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17881x1_2 : Sum (page 17881) 32 32 (-41501) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17881x2_3 : Sum (page 17881) 64 32 (-52964) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17881x1_3 : Sum (page 17881) 32 64 (-94465) := join (a:=32) (n:=32) (m:=32) (z:=(-41501)) (w:=(-52964)) p17881x1_2 p17881x2_3
private theorem p17881x0_3 : Sum (page 17881) 0 96 (-42970) := join (a:=0) (n:=32) (m:=64) (z:=51495) (w:=(-94465)) p17881x0_1 p17881x1_3
private theorem p17881x3_4 : Sum (page 17881) 96 32 37633 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17881x4_5 : Sum (page 17881) 128 32 5643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17881x5_6 : Sum (page 17881) 160 16 20285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17881x4_6 : Sum (page 17881) 128 48 25928 := join (a:=128) (n:=32) (m:=16) (z:=5643) (w:=20285) p17881x4_5 p17881x5_6
private theorem p17881x3_6 : Sum (page 17881) 96 80 63561 := join (a:=96) (n:=32) (m:=48) (z:=37633) (w:=25928) p17881x3_4 p17881x4_6
private theorem p17881x0_6 : Sum (page 17881) 0 176 20591 := join (a:=0) (n:=96) (m:=80) (z:=(-42970)) (w:=63561) p17881x0_3 p17881x3_6
private theorem r17881 : Mixed 17881 17882 := rect_one (certify (K:=310) (blocks:=176) (s:=(-750)) (t:=20591) (by decide +kernel) s17881x0_2 p17881x0_6 (by decide +kernel))
private theorem g17881 : Mixed 17882 17891 := from_sparse (skip_interval (n:=9) (w:=0x2018803e02028101202) (by decide +kernel))
private theorem h0_1 : Mixed 17401 17402 := r17401
private theorem h1_2 : Mixed 17402 17417 := g17401
private theorem h2_3 : Mixed 17417 17418 := r17417
private theorem h1_3 : Mixed 17402 17418 := mixed_join (b:=17417) h1_2 h2_3
private theorem h0_3 : Mixed 17401 17418 := mixed_join (b:=17402) h0_1 h1_3
private theorem h3_4 : Mixed 17418 17419 := g17417
private theorem h4_5 : Mixed 17419 17420 := r17419
private theorem h5_6 : Mixed 17420 17431 := g17419
private theorem h4_6 : Mixed 17419 17431 := mixed_join (b:=17420) h4_5 h5_6
private theorem h3_6 : Mixed 17418 17431 := mixed_join (b:=17419) h3_4 h4_6
private theorem h0_6 : Mixed 17401 17431 := mixed_join (b:=17418) h0_3 h3_6
private theorem h6_7 : Mixed 17431 17432 := r17431
private theorem h7_8 : Mixed 17432 17443 := g17431
private theorem h8_9 : Mixed 17443 17444 := r17443
private theorem h7_9 : Mixed 17432 17444 := mixed_join (b:=17443) h7_8 h8_9
private theorem h6_9 : Mixed 17431 17444 := mixed_join (b:=17432) h6_7 h7_9
private theorem h9_10 : Mixed 17444 17449 := g17443
private theorem h10_11 : Mixed 17449 17450 := r17449
private theorem h11_12 : Mixed 17450 17467 := g17449
private theorem h10_12 : Mixed 17449 17467 := mixed_join (b:=17450) h10_11 h11_12
private theorem h9_12 : Mixed 17444 17467 := mixed_join (b:=17449) h9_10 h10_12
private theorem h6_12 : Mixed 17431 17467 := mixed_join (b:=17444) h6_9 h9_12
private theorem h0_12 : Mixed 17401 17467 := mixed_join (b:=17431) h0_6 h6_12
private theorem h12_13 : Mixed 17467 17468 := r17467
private theorem h13_14 : Mixed 17468 17471 := g17467
private theorem h14_15 : Mixed 17471 17472 := r17471
private theorem h13_15 : Mixed 17468 17472 := mixed_join (b:=17471) h13_14 h14_15
private theorem h12_15 : Mixed 17467 17472 := mixed_join (b:=17468) h12_13 h13_15
private theorem h15_16 : Mixed 17472 17477 := g17471
private theorem h16_17 : Mixed 17477 17478 := r17477
private theorem h17_18 : Mixed 17478 17483 := g17477
private theorem h16_18 : Mixed 17477 17483 := mixed_join (b:=17478) h16_17 h17_18
private theorem h15_18 : Mixed 17472 17483 := mixed_join (b:=17477) h15_16 h16_18
private theorem h12_18 : Mixed 17467 17483 := mixed_join (b:=17472) h12_15 h15_18
private theorem h18_19 : Mixed 17483 17484 := r17483
private theorem h19_20 : Mixed 17484 17489 := g17483
private theorem h20_21 : Mixed 17489 17490 := r17489
private theorem h19_21 : Mixed 17484 17490 := mixed_join (b:=17489) h19_20 h20_21
private theorem h18_21 : Mixed 17483 17490 := mixed_join (b:=17484) h18_19 h19_21
private theorem h21_22 : Mixed 17490 17491 := g17489
private theorem h22_23 : Mixed 17491 17492 := r17491
private theorem h23_24 : Mixed 17492 17497 := g17491
private theorem h22_24 : Mixed 17491 17497 := mixed_join (b:=17492) h22_23 h23_24
private theorem h21_24 : Mixed 17490 17497 := mixed_join (b:=17491) h21_22 h22_24
private theorem h18_24 : Mixed 17483 17497 := mixed_join (b:=17490) h18_21 h21_24
private theorem h12_24 : Mixed 17467 17497 := mixed_join (b:=17483) h12_18 h18_24
private theorem h0_24 : Mixed 17401 17497 := mixed_join (b:=17467) h0_12 h12_24
private theorem h24_25 : Mixed 17497 17498 := r17497
private theorem h25_26 : Mixed 17498 17509 := g17497
private theorem h26_27 : Mixed 17509 17510 := r17509
private theorem h25_27 : Mixed 17498 17510 := mixed_join (b:=17509) h25_26 h26_27
private theorem h24_27 : Mixed 17497 17510 := mixed_join (b:=17498) h24_25 h25_27
private theorem h27_28 : Mixed 17510 17519 := g17509
private theorem h28_29 : Mixed 17519 17520 := r17519
private theorem h29_30 : Mixed 17520 17539 := g17519
private theorem h28_30 : Mixed 17519 17539 := mixed_join (b:=17520) h28_29 h29_30
private theorem h27_30 : Mixed 17510 17539 := mixed_join (b:=17519) h27_28 h28_30
private theorem h24_30 : Mixed 17497 17539 := mixed_join (b:=17510) h24_27 h27_30
private theorem h30_31 : Mixed 17539 17540 := r17539
private theorem h31_32 : Mixed 17540 17551 := g17539
private theorem h32_33 : Mixed 17551 17552 := r17551
private theorem h31_33 : Mixed 17540 17552 := mixed_join (b:=17551) h31_32 h32_33
private theorem h30_33 : Mixed 17539 17552 := mixed_join (b:=17540) h30_31 h31_33
private theorem h33_34 : Mixed 17552 17569 := g17551
private theorem h34_35 : Mixed 17569 17570 := r17569
private theorem h35_36 : Mixed 17570 17573 := g17569
private theorem h34_36 : Mixed 17569 17573 := mixed_join (b:=17570) h34_35 h35_36
private theorem h33_36 : Mixed 17552 17573 := mixed_join (b:=17569) h33_34 h34_36
private theorem h30_36 : Mixed 17539 17573 := mixed_join (b:=17552) h30_33 h33_36
private theorem h24_36 : Mixed 17497 17573 := mixed_join (b:=17539) h24_30 h30_36
private theorem h36_37 : Mixed 17573 17574 := r17573
private theorem h37_38 : Mixed 17574 17579 := g17573
private theorem h38_39 : Mixed 17579 17580 := r17579
private theorem h37_39 : Mixed 17574 17580 := mixed_join (b:=17579) h37_38 h38_39
private theorem h36_39 : Mixed 17573 17580 := mixed_join (b:=17574) h36_37 h37_39
private theorem h39_40 : Mixed 17580 17581 := g17579
private theorem h40_41 : Mixed 17581 17582 := r17581
private theorem h41_42 : Mixed 17582 17597 := g17581
private theorem h40_42 : Mixed 17581 17597 := mixed_join (b:=17582) h40_41 h41_42
private theorem h39_42 : Mixed 17580 17597 := mixed_join (b:=17581) h39_40 h40_42
private theorem h36_42 : Mixed 17573 17597 := mixed_join (b:=17580) h36_39 h39_42
private theorem h42_43 : Mixed 17597 17598 := r17597
private theorem h43_44 : Mixed 17598 17599 := g17597
private theorem h44_45 : Mixed 17599 17600 := r17599
private theorem h43_45 : Mixed 17598 17600 := mixed_join (b:=17599) h43_44 h44_45
private theorem h42_45 : Mixed 17597 17600 := mixed_join (b:=17598) h42_43 h43_45
private theorem h45_46 : Mixed 17600 17609 := g17599
private theorem h46_47 : Mixed 17609 17610 := r17609
private theorem h47_48 : Mixed 17610 17623 := g17609
private theorem h46_48 : Mixed 17609 17623 := mixed_join (b:=17610) h46_47 h47_48
private theorem h45_48 : Mixed 17600 17623 := mixed_join (b:=17609) h45_46 h46_48
private theorem h42_48 : Mixed 17597 17623 := mixed_join (b:=17600) h42_45 h45_48
private theorem h36_48 : Mixed 17573 17623 := mixed_join (b:=17597) h36_42 h42_48
private theorem h24_48 : Mixed 17497 17623 := mixed_join (b:=17573) h24_36 h36_48
private theorem h0_48 : Mixed 17401 17623 := mixed_join (b:=17497) h0_24 h24_48
private theorem h48_49 : Mixed 17623 17624 := r17623
private theorem h49_50 : Mixed 17624 17627 := g17623
private theorem h50_51 : Mixed 17627 17628 := r17627
private theorem h49_51 : Mixed 17624 17628 := mixed_join (b:=17627) h49_50 h50_51
private theorem h48_51 : Mixed 17623 17628 := mixed_join (b:=17624) h48_49 h49_51
private theorem h51_52 : Mixed 17628 17657 := g17627
private theorem h52_53 : Mixed 17657 17658 := r17657
private theorem h53_54 : Mixed 17658 17659 := g17657
private theorem h52_54 : Mixed 17657 17659 := mixed_join (b:=17658) h52_53 h53_54
private theorem h51_54 : Mixed 17628 17659 := mixed_join (b:=17657) h51_52 h52_54
private theorem h48_54 : Mixed 17623 17659 := mixed_join (b:=17628) h48_51 h51_54
private theorem h54_55 : Mixed 17659 17660 := r17659
private theorem h55_56 : Mixed 17660 17669 := g17659
private theorem h56_57 : Mixed 17669 17670 := r17669
private theorem h55_57 : Mixed 17660 17670 := mixed_join (b:=17669) h55_56 h56_57
private theorem h54_57 : Mixed 17659 17670 := mixed_join (b:=17660) h54_55 h55_57
private theorem h57_58 : Mixed 17670 17681 := g17669
private theorem h58_59 : Mixed 17681 17682 := r17681
private theorem h59_60 : Mixed 17682 17683 := g17681
private theorem h58_60 : Mixed 17681 17683 := mixed_join (b:=17682) h58_59 h59_60
private theorem h57_60 : Mixed 17670 17683 := mixed_join (b:=17681) h57_58 h58_60
private theorem h54_60 : Mixed 17659 17683 := mixed_join (b:=17670) h54_57 h57_60
private theorem h48_60 : Mixed 17623 17683 := mixed_join (b:=17659) h48_54 h54_60
private theorem h60_61 : Mixed 17683 17684 := r17683
private theorem h61_62 : Mixed 17684 17707 := g17683
private theorem h62_63 : Mixed 17707 17708 := r17707
private theorem h61_63 : Mixed 17684 17708 := mixed_join (b:=17707) h61_62 h62_63
private theorem h60_63 : Mixed 17683 17708 := mixed_join (b:=17684) h60_61 h61_63
private theorem h63_64 : Mixed 17708 17713 := g17707
private theorem h64_65 : Mixed 17713 17714 := r17713
private theorem h65_66 : Mixed 17714 17729 := g17713
private theorem h64_66 : Mixed 17713 17729 := mixed_join (b:=17714) h64_65 h65_66
private theorem h63_66 : Mixed 17708 17729 := mixed_join (b:=17713) h63_64 h64_66
private theorem h60_66 : Mixed 17683 17729 := mixed_join (b:=17708) h60_63 h63_66
private theorem h66_67 : Mixed 17729 17730 := r17729
private theorem h67_68 : Mixed 17730 17737 := g17729
private theorem h68_69 : Mixed 17737 17738 := r17737
private theorem h67_69 : Mixed 17730 17738 := mixed_join (b:=17737) h67_68 h68_69
private theorem h66_69 : Mixed 17729 17738 := mixed_join (b:=17730) h66_67 h67_69
private theorem h69_70 : Mixed 17738 17747 := g17737
private theorem h70_71 : Mixed 17747 17748 := r17747
private theorem h71_72 : Mixed 17748 17749 := g17747
private theorem h70_72 : Mixed 17747 17749 := mixed_join (b:=17748) h70_71 h71_72
private theorem h69_72 : Mixed 17738 17749 := mixed_join (b:=17747) h69_70 h70_72
private theorem h66_72 : Mixed 17729 17749 := mixed_join (b:=17738) h66_69 h69_72
private theorem h60_72 : Mixed 17683 17749 := mixed_join (b:=17729) h60_66 h66_72
private theorem h48_72 : Mixed 17623 17749 := mixed_join (b:=17683) h48_60 h60_72
private theorem h72_73 : Mixed 17749 17750 := r17749
private theorem h73_74 : Mixed 17750 17761 := g17749
private theorem h74_75 : Mixed 17761 17762 := r17761
private theorem h73_75 : Mixed 17750 17762 := mixed_join (b:=17761) h73_74 h74_75
private theorem h72_75 : Mixed 17749 17762 := mixed_join (b:=17750) h72_73 h73_75
private theorem h75_76 : Mixed 17762 17783 := g17761
private theorem h76_77 : Mixed 17783 17784 := r17783
private theorem h77_78 : Mixed 17784 17789 := g17783
private theorem h76_78 : Mixed 17783 17789 := mixed_join (b:=17784) h76_77 h77_78
private theorem h75_78 : Mixed 17762 17789 := mixed_join (b:=17783) h75_76 h76_78
private theorem h72_78 : Mixed 17749 17789 := mixed_join (b:=17762) h72_75 h75_78
private theorem h78_79 : Mixed 17789 17790 := r17789
private theorem h79_80 : Mixed 17790 17791 := g17789
private theorem h80_81 : Mixed 17791 17792 := r17791
private theorem h79_81 : Mixed 17790 17792 := mixed_join (b:=17791) h79_80 h80_81
private theorem h78_81 : Mixed 17789 17792 := mixed_join (b:=17790) h78_79 h79_81
private theorem h81_82 : Mixed 17792 17807 := g17791
private theorem h82_83 : Mixed 17807 17808 := r17807
private theorem h83_84 : Mixed 17808 17827 := g17807
private theorem h82_84 : Mixed 17807 17827 := mixed_join (b:=17808) h82_83 h83_84
private theorem h81_84 : Mixed 17792 17827 := mixed_join (b:=17807) h81_82 h82_84
private theorem h78_84 : Mixed 17789 17827 := mixed_join (b:=17792) h78_81 h81_84
private theorem h72_84 : Mixed 17749 17827 := mixed_join (b:=17789) h72_78 h78_84
private theorem h84_85 : Mixed 17827 17828 := r17827
private theorem h85_86 : Mixed 17828 17837 := g17827
private theorem h86_87 : Mixed 17837 17838 := r17837
private theorem h85_87 : Mixed 17828 17838 := mixed_join (b:=17837) h85_86 h86_87
private theorem h84_87 : Mixed 17827 17838 := mixed_join (b:=17828) h84_85 h85_87
private theorem h87_88 : Mixed 17838 17839 := g17837
private theorem h88_89 : Mixed 17839 17840 := r17839
private theorem h89_90 : Mixed 17840 17851 := g17839
private theorem h88_90 : Mixed 17839 17851 := mixed_join (b:=17840) h88_89 h89_90
private theorem h87_90 : Mixed 17838 17851 := mixed_join (b:=17839) h87_88 h88_90
private theorem h84_90 : Mixed 17827 17851 := mixed_join (b:=17838) h84_87 h87_90
private theorem h90_91 : Mixed 17851 17852 := r17851
private theorem h91_92 : Mixed 17852 17863 := g17851
private theorem h92_93 : Mixed 17863 17864 := r17863
private theorem h91_93 : Mixed 17852 17864 := mixed_join (b:=17863) h91_92 h92_93
private theorem h90_93 : Mixed 17851 17864 := mixed_join (b:=17852) h90_91 h91_93
private theorem h93_94 : Mixed 17864 17881 := g17863
private theorem h94_95 : Mixed 17881 17882 := r17881
private theorem h95_96 : Mixed 17882 17891 := g17881
private theorem h94_96 : Mixed 17881 17891 := mixed_join (b:=17882) h94_95 h95_96
private theorem h93_96 : Mixed 17864 17891 := mixed_join (b:=17881) h93_94 h94_96
private theorem h90_96 : Mixed 17851 17891 := mixed_join (b:=17864) h90_93 h93_96
private theorem h84_96 : Mixed 17827 17891 := mixed_join (b:=17851) h84_90 h90_96
private theorem h72_96 : Mixed 17749 17891 := mixed_join (b:=17827) h72_84 h84_96
private theorem h48_96 : Mixed 17623 17891 := mixed_join (b:=17749) h48_72 h72_96
private theorem h0_96 : Mixed 17401 17891 := mixed_join (b:=17623) h0_48 h48_96
public theorem rows : Mixed 17401 17891 := h0_96
end ButheNumeric.Rect.RectGroup043
