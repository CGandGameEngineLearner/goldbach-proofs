module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup174
private theorem s84653x0_1 : Sum (candidate 84653) 1 142 (-432) := checked (by decide +kernel)
private theorem p84653x0_1 : Sum (page 84653) 0 32 10837 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84653x1_2 : Sum (page 84653) 32 32 (-8783) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84653x2_3 : Sum (page 84653) 64 17 (-8721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84653x1_3 : Sum (page 84653) 32 49 (-17504) := join (a:=32) (n:=32) (m:=17) (z:=(-8783)) (w:=(-8721)) p84653x1_2 p84653x2_3
private theorem p84653x0_3 : Sum (page 84653) 0 81 (-6667) := join (a:=0) (n:=32) (m:=49) (z:=10837) (w:=(-17504)) p84653x0_1 p84653x1_3
private theorem r84653 : Mixed 84653 84654 := rect_one (certify (K:=142) (blocks:=81) (s:=(-432)) (t:=(-6667)) (by decide +kernel) s84653x0_1 p84653x0_3 (by decide +kernel))
private theorem g84653 : Mixed 84654 84659 := from_sparse (skip_interval (n:=5) (w:=0x2018400a02) (by decide +kernel))
private theorem s84659x0_1 : Sum (candidate 84659) 1 142 (-473) := checked (by decide +kernel)
private theorem p84659x0_1 : Sum (page 84659) 0 32 10878 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84659x1_2 : Sum (page 84659) 32 32 (-8803) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84659x2_3 : Sum (page 84659) 64 17 (-8701) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84659x1_3 : Sum (page 84659) 32 49 (-17504) := join (a:=32) (n:=32) (m:=17) (z:=(-8803)) (w:=(-8701)) p84659x1_2 p84659x2_3
private theorem p84659x0_3 : Sum (page 84659) 0 81 (-6626) := join (a:=0) (n:=32) (m:=49) (z:=10878) (w:=(-17504)) p84659x0_1 p84659x1_3
private theorem r84659 : Mixed 84659 84660 := rect_one (certify (K:=142) (blocks:=81) (s:=(-473)) (t:=(-6626)) (by decide +kernel) s84659x0_1 p84659x0_3 (by decide +kernel))
private theorem g84659 : Mixed 84660 84673 := from_sparse (skip_interval (n:=13) (w:=0x40718080604058080a08048083e04) (by decide +kernel))
private theorem s84673x0_1 : Sum (candidate 84673) 1 142 (-523) := checked (by decide +kernel)
private theorem p84673x0_1 : Sum (page 84673) 0 32 10865 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84673x1_2 : Sum (page 84673) 32 32 (-8746) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84673x2_3 : Sum (page 84673) 64 17 (-8695) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84673x1_3 : Sum (page 84673) 32 49 (-17441) := join (a:=32) (n:=32) (m:=17) (z:=(-8746)) (w:=(-8695)) p84673x1_2 p84673x2_3
private theorem p84673x0_3 : Sum (page 84673) 0 81 (-6576) := join (a:=0) (n:=32) (m:=49) (z:=10865) (w:=(-17441)) p84673x0_1 p84673x1_3
private theorem r84673 : Mixed 84673 84674 := rect_one (certify (K:=142) (blocks:=81) (s:=(-523)) (t:=(-6576)) (by decide +kernel) s84673x0_1 p84673x0_3 (by decide +kernel))
private theorem g84673 : Mixed 84674 84691 := from_sparse (skip_interval (n:=17) (w:=0x2058400602028102602048200e02908100602) (by decide +kernel))
private theorem s84691x0_1 : Sum (candidate 84691) 1 142 (-518) := checked (by decide +kernel)
private theorem p84691x0_1 : Sum (page 84691) 0 32 10890 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84691x1_2 : Sum (page 84691) 32 32 (-8767) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84691x2_3 : Sum (page 84691) 64 17 (-8704) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84691x1_3 : Sum (page 84691) 32 49 (-17471) := join (a:=32) (n:=32) (m:=17) (z:=(-8767)) (w:=(-8704)) p84691x1_2 p84691x2_3
private theorem p84691x0_3 : Sum (page 84691) 0 81 (-6581) := join (a:=0) (n:=32) (m:=49) (z:=10890) (w:=(-17471)) p84691x0_1 p84691x1_3
private theorem r84691 : Mixed 84691 84692 := rect_one (certify (K:=142) (blocks:=81) (s:=(-518)) (t:=(-6581)) (by decide +kernel) s84691x0_1 p84691x0_3 (by decide +kernel))
private theorem g84691 : Mixed 84692 84697 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s84697x0_1 : Sum (candidate 84697) 1 142 (-506) := checked (by decide +kernel)
private theorem p84697x0_1 : Sum (page 84697) 0 32 10877 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84697x1_2 : Sum (page 84697) 32 32 (-8748) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84697x2_3 : Sum (page 84697) 64 17 (-8722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84697x1_3 : Sum (page 84697) 32 49 (-17470) := join (a:=32) (n:=32) (m:=17) (z:=(-8748)) (w:=(-8722)) p84697x1_2 p84697x2_3
private theorem p84697x0_3 : Sum (page 84697) 0 81 (-6593) := join (a:=0) (n:=32) (m:=49) (z:=10877) (w:=(-17470)) p84697x0_1 p84697x1_3
private theorem r84697 : Mixed 84697 84698 := rect_one (certify (K:=142) (blocks:=81) (s:=(-506)) (t:=(-6593)) (by decide +kernel) s84697x0_1 p84697x0_3 (by decide +kernel))
private theorem g84697 : Mixed 84698 84701 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s84701x0_1 : Sum (candidate 84701) 1 142 (-479) := checked (by decide +kernel)
private theorem p84701x0_1 : Sum (page 84701) 0 32 10888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84701x1_2 : Sum (page 84701) 32 32 (-8778) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84701x2_3 : Sum (page 84701) 64 17 (-8730) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84701x1_3 : Sum (page 84701) 32 49 (-17508) := join (a:=32) (n:=32) (m:=17) (z:=(-8778)) (w:=(-8730)) p84701x1_2 p84701x2_3
private theorem p84701x0_3 : Sum (page 84701) 0 81 (-6620) := join (a:=0) (n:=32) (m:=49) (z:=10888) (w:=(-17508)) p84701x0_1 p84701x1_3
private theorem r84701 : Mixed 84701 84702 := rect_one (certify (K:=142) (blocks:=81) (s:=(-479)) (t:=(-6620)) (by decide +kernel) s84701x0_1 p84701x0_3 (by decide +kernel))
private theorem g84701 : Mixed 84702 84713 := from_sparse (skip_interval (n:=11) (w:=0x2006020b8100e02018808e02) (by decide +kernel))
private theorem s84713x0_1 : Sum (candidate 84713) 1 142 (-482) := checked (by decide +kernel)
private theorem p84713x0_1 : Sum (page 84713) 0 32 10865 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84713x1_2 : Sum (page 84713) 32 32 (-8774) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84713x2_3 : Sum (page 84713) 64 17 (-8708) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84713x1_3 : Sum (page 84713) 32 49 (-17482) := join (a:=32) (n:=32) (m:=17) (z:=(-8774)) (w:=(-8708)) p84713x1_2 p84713x2_3
private theorem p84713x0_3 : Sum (page 84713) 0 81 (-6617) := join (a:=0) (n:=32) (m:=49) (z:=10865) (w:=(-17482)) p84713x0_1 p84713x1_3
private theorem r84713 : Mixed 84713 84714 := rect_one (certify (K:=142) (blocks:=81) (s:=(-482)) (t:=(-6617)) (by decide +kernel) s84713x0_1 p84713x0_3 (by decide +kernel))
private theorem g84713 : Mixed 84714 84719 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s84719x0_1 : Sum (candidate 84719) 1 142 (-479) := checked (by decide +kernel)
private theorem p84719x0_1 : Sum (page 84719) 0 32 10876 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84719x1_2 : Sum (page 84719) 32 32 (-8790) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84719x2_3 : Sum (page 84719) 64 17 (-8706) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84719x1_3 : Sum (page 84719) 32 49 (-17496) := join (a:=32) (n:=32) (m:=17) (z:=(-8790)) (w:=(-8706)) p84719x1_2 p84719x2_3
private theorem p84719x0_3 : Sum (page 84719) 0 81 (-6620) := join (a:=0) (n:=32) (m:=49) (z:=10876) (w:=(-17496)) p84719x0_1 p84719x1_3
private theorem r84719 : Mixed 84719 84720 := rect_one (certify (K:=142) (blocks:=81) (s:=(-479)) (t:=(-6620)) (by decide +kernel) s84719x0_1 p84719x0_3 (by decide +kernel))
private theorem g84719 : Mixed 84720 84731 := from_sparse (skip_interval (n:=11) (w:=0x8060860808320401809ee10) (by decide +kernel))
private theorem s84731x0_1 : Sum (candidate 84731) 1 142 (-431) := checked (by decide +kernel)
private theorem p84731x0_1 : Sum (page 84731) 0 32 10856 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84731x1_2 : Sum (page 84731) 32 32 (-8776) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84731x2_3 : Sum (page 84731) 64 17 (-8748) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84731x1_3 : Sum (page 84731) 32 49 (-17524) := join (a:=32) (n:=32) (m:=17) (z:=(-8776)) (w:=(-8748)) p84731x1_2 p84731x2_3
private theorem p84731x0_3 : Sum (page 84731) 0 81 (-6668) := join (a:=0) (n:=32) (m:=49) (z:=10856) (w:=(-17524)) p84731x0_1 p84731x1_3
private theorem r84731 : Mixed 84731 84732 := rect_one (certify (K:=142) (blocks:=81) (s:=(-431)) (t:=(-6668)) (by decide +kernel) s84731x0_1 p84731x0_3 (by decide +kernel))
private theorem g84731 : Mixed 84732 84737 := from_sparse (skip_interval (n:=5) (w:=0x100048081604) (by decide +kernel))
private theorem s84737x0_1 : Sum (candidate 84737) 1 142 (-425) := checked (by decide +kernel)
private theorem p84737x0_1 : Sum (page 84737) 0 32 10831 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84737x1_2 : Sum (page 84737) 32 32 (-8763) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84737x2_3 : Sum (page 84737) 64 17 (-8742) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84737x1_3 : Sum (page 84737) 32 49 (-17505) := join (a:=32) (n:=32) (m:=17) (z:=(-8763)) (w:=(-8742)) p84737x1_2 p84737x2_3
private theorem p84737x0_3 : Sum (page 84737) 0 81 (-6674) := join (a:=0) (n:=32) (m:=49) (z:=10831) (w:=(-17505)) p84737x0_1 p84737x1_3
private theorem r84737 : Mixed 84737 84738 := rect_one (certify (K:=142) (blocks:=81) (s:=(-425)) (t:=(-6674)) (by decide +kernel) s84737x0_1 p84737x0_3 (by decide +kernel))
private theorem g84737 : Mixed 84738 84751 := from_sparse (skip_interval (n:=13) (w:=0x203810060202820a60201810ca02) (by decide +kernel))
private theorem s84751x0_1 : Sum (candidate 84751) 1 142 (-435) := checked (by decide +kernel)
private theorem p84751x0_1 : Sum (page 84751) 0 32 10821 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84751x1_2 : Sum (page 84751) 32 32 (-8724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84751x2_3 : Sum (page 84751) 64 17 (-8761) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84751x1_3 : Sum (page 84751) 32 49 (-17485) := join (a:=32) (n:=32) (m:=17) (z:=(-8724)) (w:=(-8761)) p84751x1_2 p84751x2_3
private theorem p84751x0_3 : Sum (page 84751) 0 81 (-6664) := join (a:=0) (n:=32) (m:=49) (z:=10821) (w:=(-17485)) p84751x0_1 p84751x1_3
private theorem r84751 : Mixed 84751 84752 := rect_one (certify (K:=142) (blocks:=81) (s:=(-435)) (t:=(-6664)) (by decide +kernel) s84751x0_1 p84751x0_3 (by decide +kernel))
private theorem g84751 : Mixed 84752 84761 := from_sparse (skip_interval (n:=9) (w:=0x8018090604028083610) (by decide +kernel))
private theorem s84761x0_1 : Sum (candidate 84761) 1 142 (-460) := checked (by decide +kernel)
private theorem p84761x0_1 : Sum (page 84761) 0 32 10822 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84761x1_2 : Sum (page 84761) 32 32 (-8705) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84761x2_3 : Sum (page 84761) 64 17 (-8756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84761x1_3 : Sum (page 84761) 32 49 (-17461) := join (a:=32) (n:=32) (m:=17) (z:=(-8705)) (w:=(-8756)) p84761x1_2 p84761x2_3
private theorem p84761x0_3 : Sum (page 84761) 0 81 (-6639) := join (a:=0) (n:=32) (m:=49) (z:=10822) (w:=(-17461)) p84761x0_1 p84761x1_3
private theorem r84761 : Mixed 84761 84762 := rect_one (certify (K:=142) (blocks:=81) (s:=(-460)) (t:=(-6639)) (by decide +kernel) s84761x0_1 p84761x0_3 (by decide +kernel))
private theorem g84761 : Mixed 84762 84787 := from_sparse (skip_interval (n:=25) (w:=0x20284006024a8102202018203202068101202338803a02018100e02) (by decide +kernel))
private theorem s84787x0_1 : Sum (candidate 84787) 1 142 (-447) := checked (by decide +kernel)
private theorem p84787x0_1 : Sum (page 84787) 0 32 10830 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84787x1_2 : Sum (page 84787) 32 32 (-8730) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84787x2_3 : Sum (page 84787) 64 17 (-8752) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84787x1_3 : Sum (page 84787) 32 49 (-17482) := join (a:=32) (n:=32) (m:=17) (z:=(-8730)) (w:=(-8752)) p84787x1_2 p84787x2_3
private theorem p84787x0_3 : Sum (page 84787) 0 81 (-6652) := join (a:=0) (n:=32) (m:=49) (z:=10830) (w:=(-17482)) p84787x0_1 p84787x1_3
private theorem r84787 : Mixed 84787 84788 := rect_one (certify (K:=142) (blocks:=81) (s:=(-447)) (t:=(-6652)) (by decide +kernel) s84787x0_1 p84787x0_3 (by decide +kernel))
private theorem g84787 : Mixed 84788 84793 := from_sparse (skip_interval (n:=5) (w:=0x8038081204) (by decide +kernel))
private theorem s84793x0_1 : Sum (candidate 84793) 1 142 (-453) := checked (by decide +kernel)
private theorem p84793x0_1 : Sum (page 84793) 0 32 10839 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84793x1_2 : Sum (page 84793) 32 32 (-8737) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84793x2_3 : Sum (page 84793) 64 17 (-8748) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84793x1_3 : Sum (page 84793) 32 49 (-17485) := join (a:=32) (n:=32) (m:=17) (z:=(-8737)) (w:=(-8748)) p84793x1_2 p84793x2_3
private theorem p84793x0_3 : Sum (page 84793) 0 81 (-6646) := join (a:=0) (n:=32) (m:=49) (z:=10839) (w:=(-17485)) p84793x0_1 p84793x1_3
private theorem r84793 : Mixed 84793 84794 := rect_one (certify (K:=142) (blocks:=81) (s:=(-453)) (t:=(-6646)) (by decide +kernel) s84793x0_1 p84793x0_3 (by decide +kernel))
private theorem g84793 : Mixed 84794 84809 := from_sparse (skip_interval (n:=15) (w:=0x21e602028111202019001602098100602) (by decide +kernel))
private theorem s84809x0_1 : Sum (candidate 84809) 1 142 (-434) := checked (by decide +kernel)
private theorem p84809x0_1 : Sum (page 84809) 0 32 10890 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84809x1_2 : Sum (page 84809) 32 32 (-8778) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84809x2_3 : Sum (page 84809) 64 17 (-8777) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84809x1_3 : Sum (page 84809) 32 49 (-17555) := join (a:=32) (n:=32) (m:=17) (z:=(-8778)) (w:=(-8777)) p84809x1_2 p84809x2_3
private theorem p84809x0_3 : Sum (page 84809) 0 81 (-6665) := join (a:=0) (n:=32) (m:=49) (z:=10890) (w:=(-17555)) p84809x0_1 p84809x1_3
private theorem r84809 : Mixed 84809 84810 := rect_one (certify (K:=142) (blocks:=81) (s:=(-434)) (t:=(-6665)) (by decide +kernel) s84809x0_1 p84809x0_3 (by decide +kernel))
private theorem g84809 : Mixed 84810 84811 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s84811x0_1 : Sum (candidate 84811) 1 142 (-439) := checked (by decide +kernel)
private theorem p84811x0_1 : Sum (page 84811) 0 32 10902 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84811x1_2 : Sum (page 84811) 32 32 (-8784) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84811x2_3 : Sum (page 84811) 64 17 (-8778) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84811x1_3 : Sum (page 84811) 32 49 (-17562) := join (a:=32) (n:=32) (m:=17) (z:=(-8784)) (w:=(-8778)) p84811x1_2 p84811x2_3
private theorem p84811x0_3 : Sum (page 84811) 0 81 (-6660) := join (a:=0) (n:=32) (m:=49) (z:=10902) (w:=(-17562)) p84811x0_1 p84811x1_3
private theorem r84811 : Mixed 84811 84812 := rect_one (certify (K:=142) (blocks:=81) (s:=(-439)) (t:=(-6660)) (by decide +kernel) s84811x0_1 p84811x0_3 (by decide +kernel))
private theorem g84811 : Mixed 84812 84827 := from_sparse (skip_interval (n:=15) (w:=0x8120887808f20401808b210028080604) (by decide +kernel))
private theorem s84827x0_1 : Sum (candidate 84827) 1 142 (-403) := checked (by decide +kernel)
private theorem p84827x0_1 : Sum (page 84827) 0 32 10913 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84827x1_2 : Sum (page 84827) 32 32 (-8827) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84827x2_3 : Sum (page 84827) 64 17 (-8782) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84827x1_3 : Sum (page 84827) 32 49 (-17609) := join (a:=32) (n:=32) (m:=17) (z:=(-8827)) (w:=(-8782)) p84827x1_2 p84827x2_3
private theorem p84827x0_3 : Sum (page 84827) 0 81 (-6696) := join (a:=0) (n:=32) (m:=49) (z:=10913) (w:=(-17609)) p84827x0_1 p84827x1_3
private theorem r84827 : Mixed 84827 84828 := rect_one (certify (K:=142) (blocks:=81) (s:=(-403)) (t:=(-6696)) (by decide +kernel) s84827x0_1 p84827x0_3 (by decide +kernel))
private theorem g84827 : Mixed 84828 84857 := from_sparse (skip_interval (n:=29) (w:=0x8018086a04068080610038080a04048084a08158080604028080e20018085204) (by decide +kernel))
private theorem s84857x0_1 : Sum (candidate 84857) 1 142 (-458) := checked (by decide +kernel)
private theorem p84857x0_1 : Sum (page 84857) 0 32 10868 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84857x1_2 : Sum (page 84857) 32 32 (-8765) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84857x2_3 : Sum (page 84857) 64 17 (-8744) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84857x1_3 : Sum (page 84857) 32 49 (-17509) := join (a:=32) (n:=32) (m:=17) (z:=(-8765)) (w:=(-8744)) p84857x1_2 p84857x2_3
private theorem p84857x0_3 : Sum (page 84857) 0 81 (-6641) := join (a:=0) (n:=32) (m:=49) (z:=10868) (w:=(-17509)) p84857x0_1 p84857x1_3
private theorem r84857 : Mixed 84857 84858 := rect_one (certify (K:=142) (blocks:=81) (s:=(-458)) (t:=(-6641)) (by decide +kernel) s84857x0_1 p84857x0_3 (by decide +kernel))
private theorem g84857 : Mixed 84858 84859 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s84859x0_1 : Sum (candidate 84859) 1 142 (-457) := checked (by decide +kernel)
private theorem p84859x0_1 : Sum (page 84859) 0 32 10867 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84859x1_2 : Sum (page 84859) 32 32 (-8755) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84859x2_3 : Sum (page 84859) 64 17 (-8754) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84859x1_3 : Sum (page 84859) 32 49 (-17509) := join (a:=32) (n:=32) (m:=17) (z:=(-8755)) (w:=(-8754)) p84859x1_2 p84859x2_3
private theorem p84859x0_3 : Sum (page 84859) 0 81 (-6642) := join (a:=0) (n:=32) (m:=49) (z:=10867) (w:=(-17509)) p84859x0_1 p84859x1_3
private theorem r84859 : Mixed 84859 84860 := rect_one (certify (K:=142) (blocks:=81) (s:=(-457)) (t:=(-6642)) (by decide +kernel) s84859x0_1 p84859x0_3 (by decide +kernel))
private theorem g84859 : Mixed 84860 84869 := from_sparse (skip_interval (n:=9) (w:=0x4018080a80388083604) (by decide +kernel))
private theorem s84869x0_1 : Sum (candidate 84869) 1 142 (-403) := checked (by decide +kernel)
private theorem p84869x0_1 : Sum (page 84869) 0 32 10850 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84869x1_2 : Sum (page 84869) 32 32 (-8802) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84869x2_3 : Sum (page 84869) 64 17 (-8744) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84869x1_3 : Sum (page 84869) 32 49 (-17546) := join (a:=32) (n:=32) (m:=17) (z:=(-8802)) (w:=(-8744)) p84869x1_2 p84869x2_3
private theorem p84869x0_3 : Sum (page 84869) 0 81 (-6696) := join (a:=0) (n:=32) (m:=49) (z:=10850) (w:=(-17546)) p84869x0_1 p84869x1_3
private theorem r84869 : Mixed 84869 84870 := rect_one (certify (K:=142) (blocks:=81) (s:=(-403)) (t:=(-6696)) (by decide +kernel) s84869x0_1 p84869x0_3 (by decide +kernel))
private theorem g84869 : Mixed 84870 84871 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s84871x0_1 : Sum (candidate 84871) 1 142 (-403) := checked (by decide +kernel)
private theorem p84871x0_1 : Sum (page 84871) 0 32 10841 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84871x1_2 : Sum (page 84871) 32 32 (-8803) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84871x2_3 : Sum (page 84871) 64 17 (-8734) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84871x1_3 : Sum (page 84871) 32 49 (-17537) := join (a:=32) (n:=32) (m:=17) (z:=(-8803)) (w:=(-8734)) p84871x1_2 p84871x2_3
private theorem p84871x0_3 : Sum (page 84871) 0 81 (-6696) := join (a:=0) (n:=32) (m:=49) (z:=10841) (w:=(-17537)) p84871x0_1 p84871x1_3
private theorem r84871 : Mixed 84871 84872 := rect_one (certify (K:=142) (blocks:=81) (s:=(-403)) (t:=(-6696)) (by decide +kernel) s84871x0_1 p84871x0_3 (by decide +kernel))
private theorem g84871 : Mixed 84872 84913 := from_sparse (skip_interval (n:=41) (w:=0x10098080604628080a08018087604248081220028082e04018080e080580806040e8082210048081a043e8080608) (by decide +kernel))
private theorem s84913x0_1 : Sum (candidate 84913) 1 141 (-442) := checked (by decide +kernel)
private theorem p84913x0_1 : Sum (page 84913) 0 32 10800 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84913x1_2 : Sum (page 84913) 32 32 (-8737) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84913x2_3 : Sum (page 84913) 64 17 (-8670) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84913x1_3 : Sum (page 84913) 32 49 (-17407) := join (a:=32) (n:=32) (m:=17) (z:=(-8737)) (w:=(-8670)) p84913x1_2 p84913x2_3
private theorem p84913x0_3 : Sum (page 84913) 0 81 (-6607) := join (a:=0) (n:=32) (m:=49) (z:=10800) (w:=(-17407)) p84913x0_1 p84913x1_3
private theorem r84913 : Mixed 84913 84914 := rect_one (certify (K:=141) (blocks:=81) (s:=(-442)) (t:=(-6607)) (by decide +kernel) s84913x0_1 p84913x0_3 (by decide +kernel))
private theorem g84913 : Mixed 84914 84919 := from_sparse (skip_interval (n:=5) (w:=0x2188103602) (by decide +kernel))
private theorem s84919x0_1 : Sum (candidate 84919) 1 141 (-452) := checked (by decide +kernel)
private theorem p84919x0_1 : Sum (page 84919) 0 32 10814 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84919x1_2 : Sum (page 84919) 32 32 (-8723) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84919x2_3 : Sum (page 84919) 64 17 (-8688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84919x1_3 : Sum (page 84919) 32 49 (-17411) := join (a:=32) (n:=32) (m:=17) (z:=(-8723)) (w:=(-8688)) p84919x1_2 p84919x2_3
private theorem p84919x0_3 : Sum (page 84919) 0 81 (-6597) := join (a:=0) (n:=32) (m:=49) (z:=10814) (w:=(-17411)) p84919x0_1 p84919x1_3
private theorem r84919 : Mixed 84919 84920 := rect_one (certify (K:=141) (blocks:=81) (s:=(-452)) (t:=(-6597)) (by decide +kernel) s84919x0_1 p84919x0_3 (by decide +kernel))
private theorem g84919 : Mixed 84920 84947 := from_sparse (skip_interval (n:=27) (w:=0x8061056808ca04018093a08028081204038081a40018083204518080608) (by decide +kernel))
private theorem s84947x0_1 : Sum (candidate 84947) 1 141 (-480) := checked (by decide +kernel)
private theorem p84947x0_1 : Sum (page 84947) 0 32 10824 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84947x1_2 : Sum (page 84947) 32 32 (-8730) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84947x2_3 : Sum (page 84947) 64 17 (-8663) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84947x1_3 : Sum (page 84947) 32 49 (-17393) := join (a:=32) (n:=32) (m:=17) (z:=(-8730)) (w:=(-8663)) p84947x1_2 p84947x2_3
private theorem p84947x0_3 : Sum (page 84947) 0 81 (-6569) := join (a:=0) (n:=32) (m:=49) (z:=10824) (w:=(-17393)) p84947x0_1 p84947x1_3
private theorem r84947 : Mixed 84947 84948 := rect_one (certify (K:=141) (blocks:=81) (s:=(-480)) (t:=(-6569)) (by decide +kernel) s84947x0_1 p84947x0_3 (by decide +kernel))
private theorem g84947 : Mixed 84948 84961 := from_sparse (skip_interval (n:=13) (w:=0x20038080604028081608048082204) (by decide +kernel))
private theorem s84961x0_1 : Sum (candidate 84961) 1 141 (-509) := checked (by decide +kernel)
private theorem p84961x0_1 : Sum (page 84961) 0 32 10856 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84961x1_2 : Sum (page 84961) 32 32 (-8731) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84961x2_3 : Sum (page 84961) 64 17 (-8665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84961x1_3 : Sum (page 84961) 32 49 (-17396) := join (a:=32) (n:=32) (m:=17) (z:=(-8731)) (w:=(-8665)) p84961x1_2 p84961x2_3
private theorem p84961x0_3 : Sum (page 84961) 0 81 (-6540) := join (a:=0) (n:=32) (m:=49) (z:=10856) (w:=(-17396)) p84961x0_1 p84961x1_3
private theorem r84961 : Mixed 84961 84962 := rect_one (certify (K:=141) (blocks:=81) (s:=(-509)) (t:=(-6540)) (by decide +kernel) s84961x0_1 p84961x0_3 (by decide +kernel))
private theorem g84961 : Mixed 84962 84967 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s84967x0_1 : Sum (candidate 84967) 1 141 (-515) := checked (by decide +kernel)
private theorem p84967x0_1 : Sum (page 84967) 0 32 10835 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84967x1_2 : Sum (page 84967) 32 32 (-8711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84967x2_3 : Sum (page 84967) 64 17 (-8658) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84967x1_3 : Sum (page 84967) 32 49 (-17369) := join (a:=32) (n:=32) (m:=17) (z:=(-8711)) (w:=(-8658)) p84967x1_2 p84967x2_3
private theorem p84967x0_3 : Sum (page 84967) 0 81 (-6534) := join (a:=0) (n:=32) (m:=49) (z:=10835) (w:=(-17369)) p84967x0_1 p84967x1_3
private theorem r84967 : Mixed 84967 84968 := rect_one (certify (K:=141) (blocks:=81) (s:=(-515)) (t:=(-6534)) (by decide +kernel) s84967x0_1 p84967x0_3 (by decide +kernel))
private theorem g84967 : Mixed 84968 84977 := from_sparse (skip_interval (n:=9) (w:=0x10018080e040f808a208) (by decide +kernel))
private theorem s84977x0_1 : Sum (candidate 84977) 1 141 (-485) := checked (by decide +kernel)
private theorem p84977x0_1 : Sum (page 84977) 0 32 10825 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84977x1_2 : Sum (page 84977) 32 32 (-8714) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84977x2_3 : Sum (page 84977) 64 17 (-8675) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84977x1_3 : Sum (page 84977) 32 49 (-17389) := join (a:=32) (n:=32) (m:=17) (z:=(-8714)) (w:=(-8675)) p84977x1_2 p84977x2_3
private theorem p84977x0_3 : Sum (page 84977) 0 81 (-6564) := join (a:=0) (n:=32) (m:=49) (z:=10825) (w:=(-17389)) p84977x0_1 p84977x1_3
private theorem r84977 : Mixed 84977 84978 := rect_one (certify (K:=141) (blocks:=81) (s:=(-485)) (t:=(-6564)) (by decide +kernel) s84977x0_1 p84977x0_3 (by decide +kernel))
private theorem g84977 : Mixed 84978 84979 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s84979x0_1 : Sum (candidate 84979) 1 141 (-477) := checked (by decide +kernel)
private theorem p84979x0_1 : Sum (page 84979) 0 32 10821 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84979x1_2 : Sum (page 84979) 32 32 (-8722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84979x2_3 : Sum (page 84979) 64 17 (-8671) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84979x1_3 : Sum (page 84979) 32 49 (-17393) := join (a:=32) (n:=32) (m:=17) (z:=(-8722)) (w:=(-8671)) p84979x1_2 p84979x2_3
private theorem p84979x0_3 : Sum (page 84979) 0 81 (-6572) := join (a:=0) (n:=32) (m:=49) (z:=10821) (w:=(-17393)) p84979x0_1 p84979x1_3
private theorem r84979 : Mixed 84979 84980 := rect_one (certify (K:=141) (blocks:=81) (s:=(-477)) (t:=(-6572)) (by decide +kernel) s84979x0_1 p84979x0_3 (by decide +kernel))
private theorem g84979 : Mixed 84980 84991 := from_sparse (skip_interval (n:=11) (w:=0x84a04048080a08088080604) (by decide +kernel))
private theorem s84991x0_1 : Sum (candidate 84991) 1 141 (-460) := checked (by decide +kernel)
private theorem p84991x0_1 : Sum (page 84991) 0 32 10832 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84991x1_2 : Sum (page 84991) 32 32 (-8736) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84991x2_3 : Sum (page 84991) 64 17 (-8685) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84991x1_3 : Sum (page 84991) 32 49 (-17421) := join (a:=32) (n:=32) (m:=17) (z:=(-8736)) (w:=(-8685)) p84991x1_2 p84991x2_3
private theorem p84991x0_3 : Sum (page 84991) 0 81 (-6589) := join (a:=0) (n:=32) (m:=49) (z:=10832) (w:=(-17421)) p84991x0_1 p84991x1_3
private theorem r84991 : Mixed 84991 84992 := rect_one (certify (K:=141) (blocks:=81) (s:=(-460)) (t:=(-6589)) (by decide +kernel) s84991x0_1 p84991x0_3 (by decide +kernel))
private theorem g84991 : Mixed 84992 85009 := from_sparse (skip_interval (n:=17) (w:=0x10548081204538080e08018081604028080653) (by decide +kernel))
private theorem s85009x0_1 : Sum (candidate 85009) 1 141 (-467) := checked (by decide +kernel)
private theorem p85009x0_1 : Sum (page 85009) 0 32 10892 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85009x1_2 : Sum (page 85009) 32 32 (-8741) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85009x2_3 : Sum (page 85009) 64 17 (-8733) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85009x1_3 : Sum (page 85009) 32 49 (-17474) := join (a:=32) (n:=32) (m:=17) (z:=(-8741)) (w:=(-8733)) p85009x1_2 p85009x2_3
private theorem p85009x0_3 : Sum (page 85009) 0 81 (-6582) := join (a:=0) (n:=32) (m:=49) (z:=10892) (w:=(-17474)) p85009x0_1 p85009x1_3
private theorem r85009 : Mixed 85009 85010 := rect_one (certify (K:=141) (blocks:=81) (s:=(-467)) (t:=(-6582)) (by decide +kernel) s85009x0_1 p85009x0_3 (by decide +kernel))
private theorem g85009 : Mixed 85010 85021 := from_sparse (skip_interval (n:=11) (w:=0x101602018200a024b8100602) (by decide +kernel))
private theorem s85021x0_1 : Sum (candidate 85021) 1 141 (-479) := checked (by decide +kernel)
private theorem p85021x0_1 : Sum (page 85021) 0 32 10889 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85021x1_2 : Sum (page 85021) 32 32 (-8737) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85021x2_3 : Sum (page 85021) 64 17 (-8722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85021x1_3 : Sum (page 85021) 32 49 (-17459) := join (a:=32) (n:=32) (m:=17) (z:=(-8737)) (w:=(-8722)) p85021x1_2 p85021x2_3
private theorem p85021x0_3 : Sum (page 85021) 0 81 (-6570) := join (a:=0) (n:=32) (m:=49) (z:=10889) (w:=(-17459)) p85021x0_1 p85021x1_3
private theorem r85021 : Mixed 85021 85022 := rect_one (certify (K:=141) (blocks:=81) (s:=(-479)) (t:=(-6570)) (by decide +kernel) s85021x0_1 p85021x0_3 (by decide +kernel))
private theorem g85021 : Mixed 85022 85027 := from_sparse (skip_interval (n:=5) (w:=0x20c8803602) (by decide +kernel))
private theorem s85027x0_1 : Sum (candidate 85027) 1 141 (-470) := checked (by decide +kernel)
private theorem p85027x0_1 : Sum (page 85027) 0 32 10906 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85027x1_2 : Sum (page 85027) 32 32 (-8770) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85027x2_3 : Sum (page 85027) 64 17 (-8715) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85027x1_3 : Sum (page 85027) 32 49 (-17485) := join (a:=32) (n:=32) (m:=17) (z:=(-8770)) (w:=(-8715)) p85027x1_2 p85027x2_3
private theorem p85027x0_3 : Sum (page 85027) 0 81 (-6579) := join (a:=0) (n:=32) (m:=49) (z:=10906) (w:=(-17485)) p85027x0_1 p85027x1_3
private theorem r85027 : Mixed 85027 85028 := rect_one (certify (K:=141) (blocks:=81) (s:=(-470)) (t:=(-6579)) (by decide +kernel) s85027x0_1 p85027x0_3 (by decide +kernel))
private theorem g85027 : Mixed 85028 85037 := from_sparse (skip_interval (n:=9) (w:=0x4018081a080b8080604) (by decide +kernel))
private theorem s85037x0_1 : Sum (candidate 85037) 1 141 (-501) := checked (by decide +kernel)
private theorem p85037x0_1 : Sum (page 85037) 0 32 10873 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85037x1_2 : Sum (page 85037) 32 32 (-8733) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85037x2_3 : Sum (page 85037) 64 17 (-8688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85037x1_3 : Sum (page 85037) 32 49 (-17421) := join (a:=32) (n:=32) (m:=17) (z:=(-8733)) (w:=(-8688)) p85037x1_2 p85037x2_3
private theorem p85037x0_3 : Sum (page 85037) 0 81 (-6548) := join (a:=0) (n:=32) (m:=49) (z:=10873) (w:=(-17421)) p85037x0_1 p85037x1_3
private theorem r85037 : Mixed 85037 85038 := rect_one (certify (K:=141) (blocks:=81) (s:=(-501)) (t:=(-6548)) (by decide +kernel) s85037x0_1 p85037x0_3 (by decide +kernel))
private theorem g85037 : Mixed 85038 85049 := from_sparse (skip_interval (n:=11) (w:=0x200602028100e02048422a02) (by decide +kernel))
private theorem s85049x0_1 : Sum (candidate 85049) 1 141 (-485) := checked (by decide +kernel)
private theorem p85049x0_1 : Sum (page 85049) 0 32 10817 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85049x1_2 : Sum (page 85049) 32 32 (-8686) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85049x2_3 : Sum (page 85049) 64 17 (-8695) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85049x1_3 : Sum (page 85049) 32 49 (-17381) := join (a:=32) (n:=32) (m:=17) (z:=(-8686)) (w:=(-8695)) p85049x1_2 p85049x2_3
private theorem p85049x0_3 : Sum (page 85049) 0 81 (-6564) := join (a:=0) (n:=32) (m:=49) (z:=10817) (w:=(-17381)) p85049x0_1 p85049x1_3
private theorem r85049 : Mixed 85049 85050 := rect_one (certify (K:=141) (blocks:=81) (s:=(-485)) (t:=(-6564)) (by decide +kernel) s85049x0_1 p85049x0_3 (by decide +kernel))
private theorem g85049 : Mixed 85050 85061 := from_sparse (skip_interval (n:=11) (w:=0x101202039000a02018102202) (by decide +kernel))
private theorem s85061x0_1 : Sum (candidate 85061) 1 141 (-475) := checked (by decide +kernel)
private theorem p85061x0_1 : Sum (page 85061) 0 32 10788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85061x1_2 : Sum (page 85061) 32 32 (-8666) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85061x2_3 : Sum (page 85061) 64 17 (-8696) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85061x1_3 : Sum (page 85061) 32 49 (-17362) := join (a:=32) (n:=32) (m:=17) (z:=(-8666)) (w:=(-8696)) p85061x1_2 p85061x2_3
private theorem p85061x0_3 : Sum (page 85061) 0 81 (-6574) := join (a:=0) (n:=32) (m:=49) (z:=10788) (w:=(-17362)) p85061x0_1 p85061x1_3
private theorem r85061 : Mixed 85061 85062 := rect_one (certify (K:=141) (blocks:=81) (s:=(-475)) (t:=(-6574)) (by decide +kernel) s85061x0_1 p85061x0_3 (by decide +kernel))
private theorem g85061 : Mixed 85062 85081 := from_sparse (skip_interval (n:=19) (w:=0x212a020d810320278840060230812020201820f202) (by decide +kernel))
private theorem s85081x0_1 : Sum (candidate 85081) 1 141 (-495) := checked (by decide +kernel)
private theorem p85081x0_1 : Sum (page 85081) 0 32 10775 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85081x1_2 : Sum (page 85081) 32 32 (-8651) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85081x2_3 : Sum (page 85081) 64 17 (-8678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85081x1_3 : Sum (page 85081) 32 49 (-17329) := join (a:=32) (n:=32) (m:=17) (z:=(-8651)) (w:=(-8678)) p85081x1_2 p85081x2_3
private theorem p85081x0_3 : Sum (page 85081) 0 81 (-6554) := join (a:=0) (n:=32) (m:=49) (z:=10775) (w:=(-17329)) p85081x0_1 p85081x1_3
private theorem r85081 : Mixed 85081 85082 := rect_one (certify (K:=141) (blocks:=81) (s:=(-495)) (t:=(-6554)) (by decide +kernel) s85081x0_1 p85081x0_3 (by decide +kernel))
private theorem g85081 : Mixed 85082 85087 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s85087x0_1 : Sum (candidate 85087) 1 141 (-478) := checked (by decide +kernel)
private theorem p85087x0_1 : Sum (page 85087) 0 32 10771 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85087x1_2 : Sum (page 85087) 32 32 (-8665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85087x2_3 : Sum (page 85087) 64 17 (-8677) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85087x1_3 : Sum (page 85087) 32 49 (-17342) := join (a:=32) (n:=32) (m:=17) (z:=(-8665)) (w:=(-8677)) p85087x1_2 p85087x2_3
private theorem p85087x0_3 : Sum (page 85087) 0 81 (-6571) := join (a:=0) (n:=32) (m:=49) (z:=10771) (w:=(-17342)) p85087x0_1 p85087x1_3
private theorem r85087 : Mixed 85087 85088 := rect_one (certify (K:=141) (blocks:=81) (s:=(-478)) (t:=(-6571)) (by decide +kernel) s85087x0_1 p85087x0_3 (by decide +kernel))
private theorem g85087 : Mixed 85088 85091 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s85091x0_1 : Sum (candidate 85091) 1 141 (-468) := checked (by decide +kernel)
private theorem p85091x0_1 : Sum (page 85091) 0 32 10744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85091x1_2 : Sum (page 85091) 32 32 (-8648) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85091x2_3 : Sum (page 85091) 64 17 (-8677) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85091x1_3 : Sum (page 85091) 32 49 (-17325) := join (a:=32) (n:=32) (m:=17) (z:=(-8648)) (w:=(-8677)) p85091x1_2 p85091x2_3
private theorem p85091x0_3 : Sum (page 85091) 0 81 (-6581) := join (a:=0) (n:=32) (m:=49) (z:=10744) (w:=(-17325)) p85091x0_1 p85091x1_3
private theorem r85091 : Mixed 85091 85092 := rect_one (certify (K:=141) (blocks:=81) (s:=(-468)) (t:=(-6581)) (by decide +kernel) s85091x0_1 p85091x0_3 (by decide +kernel))
private theorem g85091 : Mixed 85092 85093 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s85093x0_1 : Sum (candidate 85093) 1 141 (-461) := checked (by decide +kernel)
private theorem p85093x0_1 : Sum (page 85093) 0 32 10746 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85093x1_2 : Sum (page 85093) 32 32 (-8668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85093x2_3 : Sum (page 85093) 64 17 (-8666) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85093x1_3 : Sum (page 85093) 32 49 (-17334) := join (a:=32) (n:=32) (m:=17) (z:=(-8668)) (w:=(-8666)) p85093x1_2 p85093x2_3
private theorem p85093x0_3 : Sum (page 85093) 0 81 (-6588) := join (a:=0) (n:=32) (m:=49) (z:=10746) (w:=(-17334)) p85093x0_1 p85093x1_3
private theorem r85093 : Mixed 85093 85094 := rect_one (certify (K:=141) (blocks:=81) (s:=(-461)) (t:=(-6588)) (by decide +kernel) s85093x0_1 p85093x0_3 (by decide +kernel))
private theorem g85093 : Mixed 85094 85103 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02158201202) (by decide +kernel))
private theorem s85103x0_1 : Sum (candidate 85103) 1 141 (-437) := checked (by decide +kernel)
private theorem p85103x0_1 : Sum (page 85103) 0 32 10732 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85103x1_2 : Sum (page 85103) 32 32 (-8643) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85103x2_3 : Sum (page 85103) 64 17 (-8701) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85103x1_3 : Sum (page 85103) 32 49 (-17344) := join (a:=32) (n:=32) (m:=17) (z:=(-8643)) (w:=(-8701)) p85103x1_2 p85103x2_3
private theorem p85103x0_3 : Sum (page 85103) 0 81 (-6612) := join (a:=0) (n:=32) (m:=49) (z:=10732) (w:=(-17344)) p85103x0_1 p85103x1_3
private theorem r85103 : Mixed 85103 85104 := rect_one (certify (K:=141) (blocks:=81) (s:=(-437)) (t:=(-6612)) (by decide +kernel) s85103x0_1 p85103x0_3 (by decide +kernel))
private theorem g85103 : Mixed 85104 85109 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s85109x0_1 : Sum (candidate 85109) 1 141 (-436) := checked (by decide +kernel)
private theorem p85109x0_1 : Sum (page 85109) 0 32 10723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85109x1_2 : Sum (page 85109) 32 32 (-8641) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85109x2_3 : Sum (page 85109) 64 17 (-8695) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85109x1_3 : Sum (page 85109) 32 49 (-17336) := join (a:=32) (n:=32) (m:=17) (z:=(-8641)) (w:=(-8695)) p85109x1_2 p85109x2_3
private theorem p85109x0_3 : Sum (page 85109) 0 81 (-6613) := join (a:=0) (n:=32) (m:=49) (z:=10723) (w:=(-17336)) p85109x0_1 p85109x1_3
private theorem r85109 : Mixed 85109 85110 := rect_one (certify (K:=141) (blocks:=81) (s:=(-436)) (t:=(-6613)) (by decide +kernel) s85109x0_1 p85109x0_3 (by decide +kernel))
private theorem g85109 : Mixed 85110 85121 := from_sparse (skip_interval (n:=11) (w:=0x2000602178100a02048201a02) (by decide +kernel))
private theorem s85121x0_1 : Sum (candidate 85121) 1 141 (-424) := checked (by decide +kernel)
private theorem p85121x0_1 : Sum (page 85121) 0 32 10758 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85121x1_2 : Sum (page 85121) 32 32 (-8681) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85121x2_3 : Sum (page 85121) 64 17 (-8702) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85121x1_3 : Sum (page 85121) 32 49 (-17383) := join (a:=32) (n:=32) (m:=17) (z:=(-8681)) (w:=(-8702)) p85121x1_2 p85121x2_3
private theorem p85121x0_3 : Sum (page 85121) 0 81 (-6625) := join (a:=0) (n:=32) (m:=49) (z:=10758) (w:=(-17383)) p85121x0_1 p85121x1_3
private theorem r85121 : Mixed 85121 85122 := rect_one (certify (K:=141) (blocks:=81) (s:=(-424)) (t:=(-6625)) (by decide +kernel) s85121x0_1 p85121x0_3 (by decide +kernel))
private theorem g85121 : Mixed 85122 85133 := from_sparse (skip_interval (n:=11) (w:=0x10a202058200e02018102e02) (by decide +kernel))
private theorem s85133x0_1 : Sum (candidate 85133) 1 141 (-398) := checked (by decide +kernel)
private theorem p85133x0_1 : Sum (page 85133) 0 32 10793 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85133x1_2 : Sum (page 85133) 32 32 (-8746) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85133x2_3 : Sum (page 85133) 64 17 (-8698) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85133x1_3 : Sum (page 85133) 32 49 (-17444) := join (a:=32) (n:=32) (m:=17) (z:=(-8746)) (w:=(-8698)) p85133x1_2 p85133x2_3
private theorem p85133x0_3 : Sum (page 85133) 0 81 (-6651) := join (a:=0) (n:=32) (m:=49) (z:=10793) (w:=(-17444)) p85133x0_1 p85133x1_3
private theorem r85133 : Mixed 85133 85134 := rect_one (certify (K:=141) (blocks:=81) (s:=(-398)) (t:=(-6651)) (by decide +kernel) s85133x0_1 p85133x0_3 (by decide +kernel))
private theorem g85133 : Mixed 85134 85147 := from_sparse (skip_interval (n:=13) (w:=0x2028200602038102602018400a02) (by decide +kernel))
private theorem s85147x0_1 : Sum (candidate 85147) 1 141 (-403) := checked (by decide +kernel)
private theorem p85147x0_1 : Sum (page 85147) 0 32 10808 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85147x1_2 : Sum (page 85147) 32 32 (-8760) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85147x2_3 : Sum (page 85147) 64 17 (-8694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85147x1_3 : Sum (page 85147) 32 49 (-17454) := join (a:=32) (n:=32) (m:=17) (z:=(-8760)) (w:=(-8694)) p85147x1_2 p85147x2_3
private theorem p85147x0_3 : Sum (page 85147) 0 81 (-6646) := join (a:=0) (n:=32) (m:=49) (z:=10808) (w:=(-17454)) p85147x0_1 p85147x1_3
private theorem r85147 : Mixed 85147 85148 := rect_one (certify (K:=141) (blocks:=81) (s:=(-403)) (t:=(-6646)) (by decide +kernel) s85147x0_1 p85147x0_3 (by decide +kernel))
private theorem g85147 : Mixed 85148 85159 := from_sparse (skip_interval (n:=11) (w:=0x83e04018082220058081204) (by decide +kernel))
private theorem s85159x0_1 : Sum (candidate 85159) 1 141 (-445) := checked (by decide +kernel)
private theorem p85159x0_1 : Sum (page 85159) 0 32 10819 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85159x1_2 : Sum (page 85159) 32 32 (-8742) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85159x2_3 : Sum (page 85159) 64 17 (-8681) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85159x1_3 : Sum (page 85159) 32 49 (-17423) := join (a:=32) (n:=32) (m:=17) (z:=(-8742)) (w:=(-8681)) p85159x1_2 p85159x2_3
private theorem p85159x0_3 : Sum (page 85159) 0 81 (-6604) := join (a:=0) (n:=32) (m:=49) (z:=10819) (w:=(-17423)) p85159x0_1 p85159x1_3
private theorem r85159 : Mixed 85159 85160 := rect_one (certify (K:=141) (blocks:=81) (s:=(-445)) (t:=(-6604)) (by decide +kernel) s85159x0_1 p85159x0_3 (by decide +kernel))
private theorem g85159 : Mixed 85160 85193 := from_sparse (skip_interval (n:=33) (w:=0x8018081a0408808364003808ce040180826080c80806041a8080e10048080a04068080608) (by decide +kernel))
private theorem s85193x0_1 : Sum (candidate 85193) 1 141 (-496) := checked (by decide +kernel)
private theorem p85193x0_1 : Sum (page 85193) 0 32 10845 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85193x1_2 : Sum (page 85193) 32 32 (-8724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85193x2_3 : Sum (page 85193) 64 17 (-8674) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85193x1_3 : Sum (page 85193) 32 49 (-17398) := join (a:=32) (n:=32) (m:=17) (z:=(-8724)) (w:=(-8674)) p85193x1_2 p85193x2_3
private theorem p85193x0_3 : Sum (page 85193) 0 81 (-6553) := join (a:=0) (n:=32) (m:=49) (z:=10845) (w:=(-17398)) p85193x0_1 p85193x1_3
private theorem r85193 : Mixed 85193 85194 := rect_one (certify (K:=141) (blocks:=81) (s:=(-496)) (t:=(-6553)) (by decide +kernel) s85193x0_1 p85193x0_3 (by decide +kernel))
private theorem g85193 : Mixed 85194 85199 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s85199x0_1 : Sum (candidate 85199) 1 141 (-493) := checked (by decide +kernel)
private theorem p85199x0_1 : Sum (page 85199) 0 32 10859 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85199x1_2 : Sum (page 85199) 32 32 (-8748) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85199x2_3 : Sum (page 85199) 64 17 (-8667) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85199x1_3 : Sum (page 85199) 32 49 (-17415) := join (a:=32) (n:=32) (m:=17) (z:=(-8748)) (w:=(-8667)) p85199x1_2 p85199x2_3
private theorem p85199x0_3 : Sum (page 85199) 0 81 (-6556) := join (a:=0) (n:=32) (m:=49) (z:=10859) (w:=(-17415)) p85199x0_1 p85199x1_3
private theorem r85199 : Mixed 85199 85200 := rect_one (certify (K:=141) (blocks:=81) (s:=(-493)) (t:=(-6556)) (by decide +kernel) s85199x0_1 p85199x0_3 (by decide +kernel))
private theorem g85199 : Mixed 85200 85201 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s85201x0_1 : Sum (candidate 85201) 1 141 (-502) := checked (by decide +kernel)
private theorem p85201x0_1 : Sum (page 85201) 0 32 10848 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85201x1_2 : Sum (page 85201) 32 32 (-8724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85201x2_3 : Sum (page 85201) 64 17 (-8671) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85201x1_3 : Sum (page 85201) 32 49 (-17395) := join (a:=32) (n:=32) (m:=17) (z:=(-8724)) (w:=(-8671)) p85201x1_2 p85201x2_3
private theorem p85201x0_3 : Sum (page 85201) 0 81 (-6547) := join (a:=0) (n:=32) (m:=49) (z:=10848) (w:=(-17395)) p85201x0_1 p85201x1_3
private theorem r85201 : Mixed 85201 85202 := rect_one (certify (K:=141) (blocks:=81) (s:=(-502)) (t:=(-6547)) (by decide +kernel) s85201x0_1 p85201x0_3 (by decide +kernel))
private theorem g85201 : Mixed 85202 85213 := from_sparse (skip_interval (n:=11) (w:=0x106202018211602028101202) (by decide +kernel))
private theorem h0_1 : Mixed 84653 84654 := r84653
private theorem h1_2 : Mixed 84654 84659 := g84653
private theorem h2_3 : Mixed 84659 84660 := r84659
private theorem h1_3 : Mixed 84654 84660 := mixed_join (b:=84659) h1_2 h2_3
private theorem h0_3 : Mixed 84653 84660 := mixed_join (b:=84654) h0_1 h1_3
private theorem h3_4 : Mixed 84660 84673 := g84659
private theorem h4_5 : Mixed 84673 84674 := r84673
private theorem h5_6 : Mixed 84674 84691 := g84673
private theorem h4_6 : Mixed 84673 84691 := mixed_join (b:=84674) h4_5 h5_6
private theorem h3_6 : Mixed 84660 84691 := mixed_join (b:=84673) h3_4 h4_6
private theorem h0_6 : Mixed 84653 84691 := mixed_join (b:=84660) h0_3 h3_6
private theorem h6_7 : Mixed 84691 84692 := r84691
private theorem h7_8 : Mixed 84692 84697 := g84691
private theorem h8_9 : Mixed 84697 84698 := r84697
private theorem h7_9 : Mixed 84692 84698 := mixed_join (b:=84697) h7_8 h8_9
private theorem h6_9 : Mixed 84691 84698 := mixed_join (b:=84692) h6_7 h7_9
private theorem h9_10 : Mixed 84698 84701 := g84697
private theorem h10_11 : Mixed 84701 84702 := r84701
private theorem h11_12 : Mixed 84702 84713 := g84701
private theorem h10_12 : Mixed 84701 84713 := mixed_join (b:=84702) h10_11 h11_12
private theorem h9_12 : Mixed 84698 84713 := mixed_join (b:=84701) h9_10 h10_12
private theorem h6_12 : Mixed 84691 84713 := mixed_join (b:=84698) h6_9 h9_12
private theorem h0_12 : Mixed 84653 84713 := mixed_join (b:=84691) h0_6 h6_12
private theorem h12_13 : Mixed 84713 84714 := r84713
private theorem h13_14 : Mixed 84714 84719 := g84713
private theorem h14_15 : Mixed 84719 84720 := r84719
private theorem h13_15 : Mixed 84714 84720 := mixed_join (b:=84719) h13_14 h14_15
private theorem h12_15 : Mixed 84713 84720 := mixed_join (b:=84714) h12_13 h13_15
private theorem h15_16 : Mixed 84720 84731 := g84719
private theorem h16_17 : Mixed 84731 84732 := r84731
private theorem h17_18 : Mixed 84732 84737 := g84731
private theorem h16_18 : Mixed 84731 84737 := mixed_join (b:=84732) h16_17 h17_18
private theorem h15_18 : Mixed 84720 84737 := mixed_join (b:=84731) h15_16 h16_18
private theorem h12_18 : Mixed 84713 84737 := mixed_join (b:=84720) h12_15 h15_18
private theorem h18_19 : Mixed 84737 84738 := r84737
private theorem h19_20 : Mixed 84738 84751 := g84737
private theorem h20_21 : Mixed 84751 84752 := r84751
private theorem h19_21 : Mixed 84738 84752 := mixed_join (b:=84751) h19_20 h20_21
private theorem h18_21 : Mixed 84737 84752 := mixed_join (b:=84738) h18_19 h19_21
private theorem h21_22 : Mixed 84752 84761 := g84751
private theorem h22_23 : Mixed 84761 84762 := r84761
private theorem h23_24 : Mixed 84762 84787 := g84761
private theorem h22_24 : Mixed 84761 84787 := mixed_join (b:=84762) h22_23 h23_24
private theorem h21_24 : Mixed 84752 84787 := mixed_join (b:=84761) h21_22 h22_24
private theorem h18_24 : Mixed 84737 84787 := mixed_join (b:=84752) h18_21 h21_24
private theorem h12_24 : Mixed 84713 84787 := mixed_join (b:=84737) h12_18 h18_24
private theorem h0_24 : Mixed 84653 84787 := mixed_join (b:=84713) h0_12 h12_24
private theorem h24_25 : Mixed 84787 84788 := r84787
private theorem h25_26 : Mixed 84788 84793 := g84787
private theorem h26_27 : Mixed 84793 84794 := r84793
private theorem h25_27 : Mixed 84788 84794 := mixed_join (b:=84793) h25_26 h26_27
private theorem h24_27 : Mixed 84787 84794 := mixed_join (b:=84788) h24_25 h25_27
private theorem h27_28 : Mixed 84794 84809 := g84793
private theorem h28_29 : Mixed 84809 84810 := r84809
private theorem h29_30 : Mixed 84810 84811 := g84809
private theorem h28_30 : Mixed 84809 84811 := mixed_join (b:=84810) h28_29 h29_30
private theorem h27_30 : Mixed 84794 84811 := mixed_join (b:=84809) h27_28 h28_30
private theorem h24_30 : Mixed 84787 84811 := mixed_join (b:=84794) h24_27 h27_30
private theorem h30_31 : Mixed 84811 84812 := r84811
private theorem h31_32 : Mixed 84812 84827 := g84811
private theorem h32_33 : Mixed 84827 84828 := r84827
private theorem h31_33 : Mixed 84812 84828 := mixed_join (b:=84827) h31_32 h32_33
private theorem h30_33 : Mixed 84811 84828 := mixed_join (b:=84812) h30_31 h31_33
private theorem h33_34 : Mixed 84828 84857 := g84827
private theorem h34_35 : Mixed 84857 84858 := r84857
private theorem h35_36 : Mixed 84858 84859 := g84857
private theorem h34_36 : Mixed 84857 84859 := mixed_join (b:=84858) h34_35 h35_36
private theorem h33_36 : Mixed 84828 84859 := mixed_join (b:=84857) h33_34 h34_36
private theorem h30_36 : Mixed 84811 84859 := mixed_join (b:=84828) h30_33 h33_36
private theorem h24_36 : Mixed 84787 84859 := mixed_join (b:=84811) h24_30 h30_36
private theorem h36_37 : Mixed 84859 84860 := r84859
private theorem h37_38 : Mixed 84860 84869 := g84859
private theorem h38_39 : Mixed 84869 84870 := r84869
private theorem h37_39 : Mixed 84860 84870 := mixed_join (b:=84869) h37_38 h38_39
private theorem h36_39 : Mixed 84859 84870 := mixed_join (b:=84860) h36_37 h37_39
private theorem h39_40 : Mixed 84870 84871 := g84869
private theorem h40_41 : Mixed 84871 84872 := r84871
private theorem h41_42 : Mixed 84872 84913 := g84871
private theorem h40_42 : Mixed 84871 84913 := mixed_join (b:=84872) h40_41 h41_42
private theorem h39_42 : Mixed 84870 84913 := mixed_join (b:=84871) h39_40 h40_42
private theorem h36_42 : Mixed 84859 84913 := mixed_join (b:=84870) h36_39 h39_42
private theorem h42_43 : Mixed 84913 84914 := r84913
private theorem h43_44 : Mixed 84914 84919 := g84913
private theorem h44_45 : Mixed 84919 84920 := r84919
private theorem h43_45 : Mixed 84914 84920 := mixed_join (b:=84919) h43_44 h44_45
private theorem h42_45 : Mixed 84913 84920 := mixed_join (b:=84914) h42_43 h43_45
private theorem h45_46 : Mixed 84920 84947 := g84919
private theorem h46_47 : Mixed 84947 84948 := r84947
private theorem h47_48 : Mixed 84948 84961 := g84947
private theorem h46_48 : Mixed 84947 84961 := mixed_join (b:=84948) h46_47 h47_48
private theorem h45_48 : Mixed 84920 84961 := mixed_join (b:=84947) h45_46 h46_48
private theorem h42_48 : Mixed 84913 84961 := mixed_join (b:=84920) h42_45 h45_48
private theorem h36_48 : Mixed 84859 84961 := mixed_join (b:=84913) h36_42 h42_48
private theorem h24_48 : Mixed 84787 84961 := mixed_join (b:=84859) h24_36 h36_48
private theorem h0_48 : Mixed 84653 84961 := mixed_join (b:=84787) h0_24 h24_48
private theorem h48_49 : Mixed 84961 84962 := r84961
private theorem h49_50 : Mixed 84962 84967 := g84961
private theorem h50_51 : Mixed 84967 84968 := r84967
private theorem h49_51 : Mixed 84962 84968 := mixed_join (b:=84967) h49_50 h50_51
private theorem h48_51 : Mixed 84961 84968 := mixed_join (b:=84962) h48_49 h49_51
private theorem h51_52 : Mixed 84968 84977 := g84967
private theorem h52_53 : Mixed 84977 84978 := r84977
private theorem h53_54 : Mixed 84978 84979 := g84977
private theorem h52_54 : Mixed 84977 84979 := mixed_join (b:=84978) h52_53 h53_54
private theorem h51_54 : Mixed 84968 84979 := mixed_join (b:=84977) h51_52 h52_54
private theorem h48_54 : Mixed 84961 84979 := mixed_join (b:=84968) h48_51 h51_54
private theorem h54_55 : Mixed 84979 84980 := r84979
private theorem h55_56 : Mixed 84980 84991 := g84979
private theorem h56_57 : Mixed 84991 84992 := r84991
private theorem h55_57 : Mixed 84980 84992 := mixed_join (b:=84991) h55_56 h56_57
private theorem h54_57 : Mixed 84979 84992 := mixed_join (b:=84980) h54_55 h55_57
private theorem h57_58 : Mixed 84992 85009 := g84991
private theorem h58_59 : Mixed 85009 85010 := r85009
private theorem h59_60 : Mixed 85010 85021 := g85009
private theorem h58_60 : Mixed 85009 85021 := mixed_join (b:=85010) h58_59 h59_60
private theorem h57_60 : Mixed 84992 85021 := mixed_join (b:=85009) h57_58 h58_60
private theorem h54_60 : Mixed 84979 85021 := mixed_join (b:=84992) h54_57 h57_60
private theorem h48_60 : Mixed 84961 85021 := mixed_join (b:=84979) h48_54 h54_60
private theorem h60_61 : Mixed 85021 85022 := r85021
private theorem h61_62 : Mixed 85022 85027 := g85021
private theorem h62_63 : Mixed 85027 85028 := r85027
private theorem h61_63 : Mixed 85022 85028 := mixed_join (b:=85027) h61_62 h62_63
private theorem h60_63 : Mixed 85021 85028 := mixed_join (b:=85022) h60_61 h61_63
private theorem h63_64 : Mixed 85028 85037 := g85027
private theorem h64_65 : Mixed 85037 85038 := r85037
private theorem h65_66 : Mixed 85038 85049 := g85037
private theorem h64_66 : Mixed 85037 85049 := mixed_join (b:=85038) h64_65 h65_66
private theorem h63_66 : Mixed 85028 85049 := mixed_join (b:=85037) h63_64 h64_66
private theorem h60_66 : Mixed 85021 85049 := mixed_join (b:=85028) h60_63 h63_66
private theorem h66_67 : Mixed 85049 85050 := r85049
private theorem h67_68 : Mixed 85050 85061 := g85049
private theorem h68_69 : Mixed 85061 85062 := r85061
private theorem h67_69 : Mixed 85050 85062 := mixed_join (b:=85061) h67_68 h68_69
private theorem h66_69 : Mixed 85049 85062 := mixed_join (b:=85050) h66_67 h67_69
private theorem h69_70 : Mixed 85062 85081 := g85061
private theorem h70_71 : Mixed 85081 85082 := r85081
private theorem h71_72 : Mixed 85082 85087 := g85081
private theorem h70_72 : Mixed 85081 85087 := mixed_join (b:=85082) h70_71 h71_72
private theorem h69_72 : Mixed 85062 85087 := mixed_join (b:=85081) h69_70 h70_72
private theorem h66_72 : Mixed 85049 85087 := mixed_join (b:=85062) h66_69 h69_72
private theorem h60_72 : Mixed 85021 85087 := mixed_join (b:=85049) h60_66 h66_72
private theorem h48_72 : Mixed 84961 85087 := mixed_join (b:=85021) h48_60 h60_72
private theorem h72_73 : Mixed 85087 85088 := r85087
private theorem h73_74 : Mixed 85088 85091 := g85087
private theorem h74_75 : Mixed 85091 85092 := r85091
private theorem h73_75 : Mixed 85088 85092 := mixed_join (b:=85091) h73_74 h74_75
private theorem h72_75 : Mixed 85087 85092 := mixed_join (b:=85088) h72_73 h73_75
private theorem h75_76 : Mixed 85092 85093 := g85091
private theorem h76_77 : Mixed 85093 85094 := r85093
private theorem h77_78 : Mixed 85094 85103 := g85093
private theorem h76_78 : Mixed 85093 85103 := mixed_join (b:=85094) h76_77 h77_78
private theorem h75_78 : Mixed 85092 85103 := mixed_join (b:=85093) h75_76 h76_78
private theorem h72_78 : Mixed 85087 85103 := mixed_join (b:=85092) h72_75 h75_78
private theorem h78_79 : Mixed 85103 85104 := r85103
private theorem h79_80 : Mixed 85104 85109 := g85103
private theorem h80_81 : Mixed 85109 85110 := r85109
private theorem h79_81 : Mixed 85104 85110 := mixed_join (b:=85109) h79_80 h80_81
private theorem h78_81 : Mixed 85103 85110 := mixed_join (b:=85104) h78_79 h79_81
private theorem h81_82 : Mixed 85110 85121 := g85109
private theorem h82_83 : Mixed 85121 85122 := r85121
private theorem h83_84 : Mixed 85122 85133 := g85121
private theorem h82_84 : Mixed 85121 85133 := mixed_join (b:=85122) h82_83 h83_84
private theorem h81_84 : Mixed 85110 85133 := mixed_join (b:=85121) h81_82 h82_84
private theorem h78_84 : Mixed 85103 85133 := mixed_join (b:=85110) h78_81 h81_84
private theorem h72_84 : Mixed 85087 85133 := mixed_join (b:=85103) h72_78 h78_84
private theorem h84_85 : Mixed 85133 85134 := r85133
private theorem h85_86 : Mixed 85134 85147 := g85133
private theorem h86_87 : Mixed 85147 85148 := r85147
private theorem h85_87 : Mixed 85134 85148 := mixed_join (b:=85147) h85_86 h86_87
private theorem h84_87 : Mixed 85133 85148 := mixed_join (b:=85134) h84_85 h85_87
private theorem h87_88 : Mixed 85148 85159 := g85147
private theorem h88_89 : Mixed 85159 85160 := r85159
private theorem h89_90 : Mixed 85160 85193 := g85159
private theorem h88_90 : Mixed 85159 85193 := mixed_join (b:=85160) h88_89 h89_90
private theorem h87_90 : Mixed 85148 85193 := mixed_join (b:=85159) h87_88 h88_90
private theorem h84_90 : Mixed 85133 85193 := mixed_join (b:=85148) h84_87 h87_90
private theorem h90_91 : Mixed 85193 85194 := r85193
private theorem h91_92 : Mixed 85194 85199 := g85193
private theorem h92_93 : Mixed 85199 85200 := r85199
private theorem h91_93 : Mixed 85194 85200 := mixed_join (b:=85199) h91_92 h92_93
private theorem h90_93 : Mixed 85193 85200 := mixed_join (b:=85194) h90_91 h91_93
private theorem h93_94 : Mixed 85200 85201 := g85199
private theorem h94_95 : Mixed 85201 85202 := r85201
private theorem h95_96 : Mixed 85202 85213 := g85201
private theorem h94_96 : Mixed 85201 85213 := mixed_join (b:=85202) h94_95 h95_96
private theorem h93_96 : Mixed 85200 85213 := mixed_join (b:=85201) h93_94 h94_96
private theorem h90_96 : Mixed 85193 85213 := mixed_join (b:=85200) h90_93 h93_96
private theorem h84_96 : Mixed 85133 85213 := mixed_join (b:=85193) h84_90 h90_96
private theorem h72_96 : Mixed 85087 85213 := mixed_join (b:=85133) h72_84 h84_96
private theorem h48_96 : Mixed 84961 85213 := mixed_join (b:=85087) h48_72 h72_96
private theorem h0_96 : Mixed 84653 85213 := mixed_join (b:=84961) h0_48 h48_96
public theorem rows : Mixed 84653 85213 := h0_96
end ButheNumeric.Rect.RectGroup174
