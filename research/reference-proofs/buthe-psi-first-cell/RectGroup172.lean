module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup172
private theorem s83537x0_1 : Sum (candidate 83537) 1 142 (-371) := checked (by decide +kernel)
private theorem p83537x0_1 : Sum (page 83537) 0 32 10982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83537x1_2 : Sum (page 83537) 32 32 (-8944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83537x2_3 : Sum (page 83537) 64 18 (-2518) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83537x1_3 : Sum (page 83537) 32 50 (-11462) := join (a:=32) (n:=32) (m:=18) (z:=(-8944)) (w:=(-2518)) p83537x1_2 p83537x2_3
private theorem p83537x0_3 : Sum (page 83537) 0 82 (-480) := join (a:=0) (n:=32) (m:=50) (z:=10982) (w:=(-11462)) p83537x0_1 p83537x1_3
private theorem r83537 : Mixed 83537 83538 := rect_one (certify (K:=142) (blocks:=82) (s:=(-371)) (t:=(-480)) (by decide +kernel) s83537x0_1 p83537x0_3 (by decide +kernel))
private theorem g83537 : Mixed 83538 83557 := from_sparse (skip_interval (n:=19) (w:=0x100a02018801a020e8101202028202602018111602) (by decide +kernel))
private theorem s83557x0_1 : Sum (candidate 83557) 1 142 (-405) := checked (by decide +kernel)
private theorem p83557x0_1 : Sum (page 83557) 0 32 11007 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83557x1_2 : Sum (page 83557) 32 32 (-8911) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83557x2_3 : Sum (page 83557) 64 18 (-2542) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83557x1_3 : Sum (page 83557) 32 50 (-11453) := join (a:=32) (n:=32) (m:=18) (z:=(-8911)) (w:=(-2542)) p83557x1_2 p83557x2_3
private theorem p83557x0_3 : Sum (page 83557) 0 82 (-446) := join (a:=0) (n:=32) (m:=50) (z:=11007) (w:=(-11453)) p83557x0_1 p83557x1_3
private theorem r83557 : Mixed 83557 83558 := rect_one (certify (K:=142) (blocks:=82) (s:=(-405)) (t:=(-446)) (by decide +kernel) s83557x0_1 p83557x0_3 (by decide +kernel))
private theorem g83557 : Mixed 83558 83561 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s83561x0_1 : Sum (candidate 83561) 1 142 (-411) := checked (by decide +kernel)
private theorem p83561x0_1 : Sum (page 83561) 0 32 10995 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83561x1_2 : Sum (page 83561) 32 32 (-8891) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83561x2_3 : Sum (page 83561) 64 18 (-2544) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83561x1_3 : Sum (page 83561) 32 50 (-11435) := join (a:=32) (n:=32) (m:=18) (z:=(-8891)) (w:=(-2544)) p83561x1_2 p83561x2_3
private theorem p83561x0_3 : Sum (page 83561) 0 82 (-440) := join (a:=0) (n:=32) (m:=50) (z:=10995) (w:=(-11435)) p83561x0_1 p83561x1_3
private theorem r83561 : Mixed 83561 83562 := rect_one (certify (K:=142) (blocks:=82) (s:=(-411)) (t:=(-440)) (by decide +kernel) s83561x0_1 p83561x0_3 (by decide +kernel))
private theorem g83561 : Mixed 83562 83563 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s83563x0_1 : Sum (candidate 83563) 1 142 (-397) := checked (by decide +kernel)
private theorem p83563x0_1 : Sum (page 83563) 0 32 10986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83563x1_2 : Sum (page 83563) 32 32 (-8889) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83563x2_3 : Sum (page 83563) 64 18 (-2551) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83563x1_3 : Sum (page 83563) 32 50 (-11440) := join (a:=32) (n:=32) (m:=18) (z:=(-8889)) (w:=(-2551)) p83563x1_2 p83563x2_3
private theorem p83563x0_3 : Sum (page 83563) 0 82 (-454) := join (a:=0) (n:=32) (m:=50) (z:=10986) (w:=(-11440)) p83563x0_1 p83563x1_3
private theorem r83563 : Mixed 83563 83564 := rect_one (certify (K:=142) (blocks:=82) (s:=(-397)) (t:=(-454)) (by decide +kernel) s83563x0_1 p83563x0_3 (by decide +kernel))
private theorem g83563 : Mixed 83564 83579 := from_sparse (skip_interval (n:=15) (w:=0x806080c8080e04018098210058083604) (by decide +kernel))
private theorem s83579x0_1 : Sum (candidate 83579) 1 142 (-399) := checked (by decide +kernel)
private theorem p83579x0_1 : Sum (page 83579) 0 32 11037 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83579x1_2 : Sum (page 83579) 32 32 (-8926) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83579x2_3 : Sum (page 83579) 64 18 (-2563) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83579x1_3 : Sum (page 83579) 32 50 (-11489) := join (a:=32) (n:=32) (m:=18) (z:=(-8926)) (w:=(-2563)) p83579x1_2 p83579x2_3
private theorem p83579x0_3 : Sum (page 83579) 0 82 (-452) := join (a:=0) (n:=32) (m:=50) (z:=11037) (w:=(-11489)) p83579x0_1 p83579x1_3
private theorem r83579 : Mixed 83579 83580 := rect_one (certify (K:=142) (blocks:=82) (s:=(-399)) (t:=(-452)) (by decide +kernel) s83579x0_1 p83579x0_3 (by decide +kernel))
private theorem g83579 : Mixed 83580 83591 := from_sparse (skip_interval (n:=11) (w:=0x80604038080a80048082604) (by decide +kernel))
private theorem s83591x0_1 : Sum (candidate 83591) 1 142 (-399) := checked (by decide +kernel)
private theorem p83591x0_1 : Sum (page 83591) 0 32 11016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83591x1_2 : Sum (page 83591) 32 32 (-8895) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83591x2_3 : Sum (page 83591) 64 18 (-2573) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83591x1_3 : Sum (page 83591) 32 50 (-11468) := join (a:=32) (n:=32) (m:=18) (z:=(-8895)) (w:=(-2573)) p83591x1_2 p83591x2_3
private theorem p83591x0_3 : Sum (page 83591) 0 82 (-452) := join (a:=0) (n:=32) (m:=50) (z:=11016) (w:=(-11468)) p83591x0_1 p83591x1_3
private theorem r83591 : Mixed 83591 83592 := rect_one (certify (K:=142) (blocks:=82) (s:=(-399)) (t:=(-452)) (by decide +kernel) s83591x0_1 p83591x0_3 (by decide +kernel))
private theorem g83591 : Mixed 83592 83597 := from_sparse (skip_interval (n:=5) (w:=0x4018096608) (by decide +kernel))
private theorem s83597x0_1 : Sum (candidate 83597) 1 142 (-401) := checked (by decide +kernel)
private theorem p83597x0_1 : Sum (page 83597) 0 32 11013 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83597x1_2 : Sum (page 83597) 32 32 (-8877) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83597x2_3 : Sum (page 83597) 64 18 (-2586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83597x1_3 : Sum (page 83597) 32 50 (-11463) := join (a:=32) (n:=32) (m:=18) (z:=(-8877)) (w:=(-2586)) p83597x1_2 p83597x2_3
private theorem p83597x0_3 : Sum (page 83597) 0 82 (-450) := join (a:=0) (n:=32) (m:=50) (z:=11013) (w:=(-11463)) p83597x0_1 p83597x1_3
private theorem r83597 : Mixed 83597 83598 := rect_one (certify (K:=142) (blocks:=82) (s:=(-401)) (t:=(-450)) (by decide +kernel) s83597x0_1 p83597x0_3 (by decide +kernel))
private theorem g83597 : Mixed 83598 83609 := from_sparse (skip_interval (n:=11) (w:=0x200602028101a02048405202) (by decide +kernel))
private theorem s83609x0_1 : Sum (candidate 83609) 1 142 (-449) := checked (by decide +kernel)
private theorem p83609x0_1 : Sum (page 83609) 0 32 11008 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83609x1_2 : Sum (page 83609) 32 32 (-8854) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83609x2_3 : Sum (page 83609) 64 18 (-2556) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83609x1_3 : Sum (page 83609) 32 50 (-11410) := join (a:=32) (n:=32) (m:=18) (z:=(-8854)) (w:=(-2556)) p83609x1_2 p83609x2_3
private theorem p83609x0_3 : Sum (page 83609) 0 82 (-402) := join (a:=0) (n:=32) (m:=50) (z:=11008) (w:=(-11410)) p83609x0_1 p83609x1_3
private theorem r83609 : Mixed 83609 83610 := rect_one (certify (K:=142) (blocks:=82) (s:=(-449)) (t:=(-402)) (by decide +kernel) s83609x0_1 p83609x0_3 (by decide +kernel))
private theorem g83609 : Mixed 83610 83617 := from_sparse (skip_interval (n:=7) (w:=0x800a0201810f202) (by decide +kernel))
private theorem s83617x0_1 : Sum (candidate 83617) 1 142 (-464) := checked (by decide +kernel)
private theorem p83617x0_1 : Sum (page 83617) 0 32 11057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83617x1_2 : Sum (page 83617) 32 32 (-8884) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83617x2_3 : Sum (page 83617) 64 18 (-2560) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83617x1_3 : Sum (page 83617) 32 50 (-11444) := join (a:=32) (n:=32) (m:=18) (z:=(-8884)) (w:=(-2560)) p83617x1_2 p83617x2_3
private theorem p83617x0_3 : Sum (page 83617) 0 82 (-387) := join (a:=0) (n:=32) (m:=50) (z:=11057) (w:=(-11444)) p83617x0_1 p83617x1_3
private theorem r83617 : Mixed 83617 83618 := rect_one (certify (K:=142) (blocks:=82) (s:=(-464)) (t:=(-387)) (by decide +kernel) s83617x0_1 p83617x0_3 (by decide +kernel))
private theorem g83617 : Mixed 83618 83621 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s83621x0_1 : Sum (candidate 83621) 1 142 (-451) := checked (by decide +kernel)
private theorem p83621x0_1 : Sum (page 83621) 0 32 11041 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83621x1_2 : Sum (page 83621) 32 32 (-8894) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83621x2_3 : Sum (page 83621) 64 18 (-2547) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83621x1_3 : Sum (page 83621) 32 50 (-11441) := join (a:=32) (n:=32) (m:=18) (z:=(-8894)) (w:=(-2547)) p83621x1_2 p83621x2_3
private theorem p83621x0_3 : Sum (page 83621) 0 82 (-400) := join (a:=0) (n:=32) (m:=50) (z:=11041) (w:=(-11441)) p83621x0_1 p83621x1_3
private theorem r83621 : Mixed 83621 83622 := rect_one (certify (K:=142) (blocks:=82) (s:=(-451)) (t:=(-400)) (by decide +kernel) s83621x0_1 p83621x0_3 (by decide +kernel))
private theorem g83621 : Mixed 83622 83639 := from_sparse (skip_interval (n:=17) (w:=0x2048100a0205840060203811e202018202202) (by decide +kernel))
private theorem s83639x0_1 : Sum (candidate 83639) 1 142 (-468) := checked (by decide +kernel)
private theorem p83639x0_1 : Sum (page 83639) 0 32 11008 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83639x1_2 : Sum (page 83639) 32 32 (-8842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83639x2_3 : Sum (page 83639) 64 18 (-2549) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83639x1_3 : Sum (page 83639) 32 50 (-11391) := join (a:=32) (n:=32) (m:=18) (z:=(-8842)) (w:=(-2549)) p83639x1_2 p83639x2_3
private theorem p83639x0_3 : Sum (page 83639) 0 82 (-383) := join (a:=0) (n:=32) (m:=50) (z:=11008) (w:=(-11391)) p83639x0_1 p83639x1_3
private theorem r83639 : Mixed 83639 83640 := rect_one (certify (K:=142) (blocks:=82) (s:=(-468)) (t:=(-383)) (by decide +kernel) s83639x0_1 p83639x0_3 (by decide +kernel))
private theorem g83639 : Mixed 83640 83641 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s83641x0_1 : Sum (candidate 83641) 1 142 (-487) := checked (by decide +kernel)
private theorem p83641x0_1 : Sum (page 83641) 0 32 11003 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83641x1_2 : Sum (page 83641) 32 32 (-8819) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83641x2_3 : Sum (page 83641) 64 18 (-2548) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83641x1_3 : Sum (page 83641) 32 50 (-11367) := join (a:=32) (n:=32) (m:=18) (z:=(-8819)) (w:=(-2548)) p83641x1_2 p83641x2_3
private theorem p83641x0_3 : Sum (page 83641) 0 82 (-364) := join (a:=0) (n:=32) (m:=50) (z:=11003) (w:=(-11367)) p83641x0_1 p83641x1_3
private theorem r83641 : Mixed 83641 83642 := rect_one (certify (K:=142) (blocks:=82) (s:=(-487)) (t:=(-364)) (by decide +kernel) s83641x0_1 p83641x0_3 (by decide +kernel))
private theorem g83641 : Mixed 83642 83653 := from_sparse (skip_interval (n:=11) (w:=0x102e0201901d202028100602) (by decide +kernel))
private theorem s83653x0_1 : Sum (candidate 83653) 1 142 (-486) := checked (by decide +kernel)
private theorem p83653x0_1 : Sum (page 83653) 0 32 11006 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83653x1_2 : Sum (page 83653) 32 32 (-8816) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83653x2_3 : Sum (page 83653) 64 18 (-2555) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83653x1_3 : Sum (page 83653) 32 50 (-11371) := join (a:=32) (n:=32) (m:=18) (z:=(-8816)) (w:=(-2555)) p83653x1_2 p83653x2_3
private theorem p83653x0_3 : Sum (page 83653) 0 82 (-365) := join (a:=0) (n:=32) (m:=50) (z:=11006) (w:=(-11371)) p83653x0_1 p83653x1_3
private theorem r83653 : Mixed 83653 83654 := rect_one (certify (K:=142) (blocks:=82) (s:=(-486)) (t:=(-365)) (by decide +kernel) s83653x0_1 p83653x0_3 (by decide +kernel))
private theorem g83653 : Mixed 83654 83663 := from_sparse (skip_interval (n:=9) (w:=0x2018121a02038201202) (by decide +kernel))
private theorem s83663x0_1 : Sum (candidate 83663) 1 142 (-482) := checked (by decide +kernel)
private theorem p83663x0_1 : Sum (page 83663) 0 32 11020 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83663x1_2 : Sum (page 83663) 32 32 (-8822) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83663x2_3 : Sum (page 83663) 64 18 (-2567) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83663x1_3 : Sum (page 83663) 32 50 (-11389) := join (a:=32) (n:=32) (m:=18) (z:=(-8822)) (w:=(-2567)) p83663x1_2 p83663x2_3
private theorem p83663x0_3 : Sum (page 83663) 0 82 (-369) := join (a:=0) (n:=32) (m:=50) (z:=11020) (w:=(-11389)) p83663x0_1 p83663x1_3
private theorem r83663 : Mixed 83663 83664 := rect_one (certify (K:=142) (blocks:=82) (s:=(-482)) (t:=(-369)) (by decide +kernel) s83663x0_1 p83663x0_3 (by decide +kernel))
private theorem g83663 : Mixed 83664 83689 := from_sparse (skip_interval (n:=25) (w:=0x81a8080604218081a200180816040c808a208038083e04018080a10) (by decide +kernel))
private theorem s83689x0_1 : Sum (candidate 83689) 1 144 (-529) := checked (by decide +kernel)
private theorem p83689x0_1 : Sum (page 83689) 0 32 10975 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83689x1_2 : Sum (page 83689) 32 32 (-8813) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83689x2_3 : Sum (page 83689) 64 17 (-8832) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83689x1_3 : Sum (page 83689) 32 49 (-17645) := join (a:=32) (n:=32) (m:=17) (z:=(-8813)) (w:=(-8832)) p83689x1_2 p83689x2_3
private theorem p83689x0_3 : Sum (page 83689) 0 81 (-6670) := join (a:=0) (n:=32) (m:=49) (z:=10975) (w:=(-17645)) p83689x0_1 p83689x1_3
private theorem r83689 : Mixed 83689 83690 := rect_one (certify (K:=144) (blocks:=81) (s:=(-529)) (t:=(-6670)) (by decide +kernel) s83689x0_1 p83689x0_3 (by decide +kernel))
private theorem g83689 : Mixed 83690 83701 := from_sparse (skip_interval (n:=11) (w:=0x100e02018400a023f8101202) (by decide +kernel))
private theorem s83701x0_1 : Sum (candidate 83701) 1 144 (-547) := checked (by decide +kernel)
private theorem p83701x0_1 : Sum (page 83701) 0 32 11003 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83701x1_2 : Sum (page 83701) 32 32 (-8826) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83701x2_3 : Sum (page 83701) 64 17 (-8829) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83701x1_3 : Sum (page 83701) 32 49 (-17655) := join (a:=32) (n:=32) (m:=17) (z:=(-8826)) (w:=(-8829)) p83701x1_2 p83701x2_3
private theorem p83701x0_3 : Sum (page 83701) 0 81 (-6652) := join (a:=0) (n:=32) (m:=49) (z:=11003) (w:=(-17655)) p83701x0_1 p83701x1_3
private theorem r83701 : Mixed 83701 83702 := rect_one (certify (K:=144) (blocks:=81) (s:=(-547)) (t:=(-6652)) (by decide +kernel) s83701x0_1 p83701x0_3 (by decide +kernel))
private theorem g83701 : Mixed 83702 83717 := from_sparse (skip_interval (n:=15) (w:=0x10060203c00c202048101a02028200602) (by decide +kernel))
private theorem s83717x0_1 : Sum (candidate 83717) 1 144 (-504) := checked (by decide +kernel)
private theorem p83717x0_1 : Sum (page 83717) 0 32 10967 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83717x1_2 : Sum (page 83717) 32 32 (-8813) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83717x2_3 : Sum (page 83717) 64 17 (-8849) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83717x1_3 : Sum (page 83717) 32 49 (-17662) := join (a:=32) (n:=32) (m:=17) (z:=(-8813)) (w:=(-8849)) p83717x1_2 p83717x2_3
private theorem p83717x0_3 : Sum (page 83717) 0 81 (-6695) := join (a:=0) (n:=32) (m:=49) (z:=10967) (w:=(-17662)) p83717x0_1 p83717x1_3
private theorem r83717 : Mixed 83717 83718 := rect_one (certify (K:=144) (blocks:=81) (s:=(-504)) (t:=(-6695)) (by decide +kernel) s83717x0_1 p83717x0_3 (by decide +kernel))
private theorem g83717 : Mixed 83718 83719 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s83719x0_1 : Sum (candidate 83719) 1 144 (-504) := checked (by decide +kernel)
private theorem p83719x0_1 : Sum (page 83719) 0 32 10967 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83719x1_2 : Sum (page 83719) 32 32 (-8820) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83719x2_3 : Sum (page 83719) 64 17 (-8842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83719x1_3 : Sum (page 83719) 32 49 (-17662) := join (a:=32) (n:=32) (m:=17) (z:=(-8820)) (w:=(-8842)) p83719x1_2 p83719x2_3
private theorem p83719x0_3 : Sum (page 83719) 0 81 (-6695) := join (a:=0) (n:=32) (m:=49) (z:=10967) (w:=(-17662)) p83719x0_1 p83719x1_3
private theorem r83719 : Mixed 83719 83720 := rect_one (certify (K:=144) (blocks:=81) (s:=(-504)) (t:=(-6695)) (by decide +kernel) s83719x0_1 p83719x0_3 (by decide +kernel))
private theorem g83719 : Mixed 83720 83737 := from_sparse (skip_interval (n:=17) (w:=0x80280806040f808ca100d80832040e8080608) (by decide +kernel))
private theorem s83737x0_1 : Sum (candidate 83737) 1 143 (-409) := checked (by decide +kernel)
private theorem p83737x0_1 : Sum (page 83737) 0 32 10938 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83737x1_2 : Sum (page 83737) 32 32 (-8819) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83737x2_3 : Sum (page 83737) 64 17 (-8859) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83737x1_3 : Sum (page 83737) 32 49 (-17678) := join (a:=32) (n:=32) (m:=17) (z:=(-8819)) (w:=(-8859)) p83737x1_2 p83737x2_3
private theorem p83737x0_3 : Sum (page 83737) 0 81 (-6740) := join (a:=0) (n:=32) (m:=49) (z:=10938) (w:=(-17678)) p83737x0_1 p83737x1_3
private theorem r83737 : Mixed 83737 83738 := rect_one (certify (K:=143) (blocks:=81) (s:=(-409)) (t:=(-6740)) (by decide +kernel) s83737x0_1 p83737x0_3 (by decide +kernel))
private theorem g83737 : Mixed 83738 83761 := from_sparse (skip_interval (n:=23) (w:=0x401a02018100a021e82006022c810a602048801602188100602) (by decide +kernel))
private theorem s83761x0_1 : Sum (candidate 83761) 1 143 (-428) := checked (by decide +kernel)
private theorem p83761x0_1 : Sum (page 83761) 0 32 11007 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83761x1_2 : Sum (page 83761) 32 32 (-8875) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83761x2_3 : Sum (page 83761) 64 17 (-8853) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83761x1_3 : Sum (page 83761) 32 49 (-17728) := join (a:=32) (n:=32) (m:=17) (z:=(-8875)) (w:=(-8853)) p83761x1_2 p83761x2_3
private theorem p83761x0_3 : Sum (page 83761) 0 81 (-6721) := join (a:=0) (n:=32) (m:=49) (z:=11007) (w:=(-17728)) p83761x0_1 p83761x1_3
private theorem r83761 : Mixed 83761 83762 := rect_one (certify (K:=143) (blocks:=81) (s:=(-428)) (t:=(-6721)) (by decide +kernel) s83761x0_1 p83761x0_3 (by decide +kernel))
private theorem g83761 : Mixed 83762 83773 := from_sparse (skip_interval (n:=11) (w:=0x10260201821a602028101202) (by decide +kernel))
private theorem s83773x0_1 : Sum (candidate 83773) 1 143 (-434) := checked (by decide +kernel)
private theorem p83773x0_1 : Sum (page 83773) 0 32 10997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83773x1_2 : Sum (page 83773) 32 32 (-8878) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83773x2_3 : Sum (page 83773) 64 17 (-8834) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83773x1_3 : Sum (page 83773) 32 49 (-17712) := join (a:=32) (n:=32) (m:=17) (z:=(-8878)) (w:=(-8834)) p83773x1_2 p83773x2_3
private theorem p83773x0_3 : Sum (page 83773) 0 81 (-6715) := join (a:=0) (n:=32) (m:=49) (z:=10997) (w:=(-17712)) p83773x0_1 p83773x1_3
private theorem r83773 : Mixed 83773 83774 := rect_one (certify (K:=143) (blocks:=81) (s:=(-434)) (t:=(-6715)) (by decide +kernel) s83773x0_1 p83773x0_3 (by decide +kernel))
private theorem g83773 : Mixed 83774 83777 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s83777x0_1 : Sum (candidate 83777) 1 143 (-430) := checked (by decide +kernel)
private theorem p83777x0_1 : Sum (page 83777) 0 32 10979 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83777x1_2 : Sum (page 83777) 32 32 (-8854) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83777x2_3 : Sum (page 83777) 64 17 (-8844) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83777x1_3 : Sum (page 83777) 32 49 (-17698) := join (a:=32) (n:=32) (m:=17) (z:=(-8854)) (w:=(-8844)) p83777x1_2 p83777x2_3
private theorem p83777x0_3 : Sum (page 83777) 0 81 (-6719) := join (a:=0) (n:=32) (m:=49) (z:=10979) (w:=(-17698)) p83777x0_1 p83777x1_3
private theorem r83777 : Mixed 83777 83778 := rect_one (certify (K:=143) (blocks:=81) (s:=(-430)) (t:=(-6719)) (by decide +kernel) s83777x0_1 p83777x0_3 (by decide +kernel))
private theorem g83777 : Mixed 83778 83791 := from_sparse (skip_interval (n:=13) (w:=0x20b8100602028200e020d8118e02) (by decide +kernel))
private theorem s83791x0_1 : Sum (candidate 83791) 1 143 (-457) := checked (by decide +kernel)
private theorem p83791x0_1 : Sum (page 83791) 0 32 10984 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83791x1_2 : Sum (page 83791) 32 32 (-8830) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83791x2_3 : Sum (page 83791) 64 17 (-8846) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83791x1_3 : Sum (page 83791) 32 49 (-17676) := join (a:=32) (n:=32) (m:=17) (z:=(-8830)) (w:=(-8846)) p83791x1_2 p83791x2_3
private theorem p83791x0_3 : Sum (page 83791) 0 81 (-6692) := join (a:=0) (n:=32) (m:=49) (z:=10984) (w:=(-17676)) p83791x0_1 p83791x1_3
private theorem r83791 : Mixed 83791 83792 := rect_one (certify (K:=143) (blocks:=81) (s:=(-457)) (t:=(-6692)) (by decide +kernel) s83791x0_1 p83791x0_3 (by decide +kernel))
private theorem g83791 : Mixed 83792 83813 := from_sparse (skip_interval (n:=21) (w:=0x40180816201580806045a8085e08048080e04028080610) (by decide +kernel))
private theorem s83813x0_1 : Sum (candidate 83813) 1 143 (-444) := checked (by decide +kernel)
private theorem p83813x0_1 : Sum (page 83813) 0 32 10964 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83813x1_2 : Sum (page 83813) 32 32 (-8844) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83813x2_3 : Sum (page 83813) 64 17 (-8825) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83813x1_3 : Sum (page 83813) 32 49 (-17669) := join (a:=32) (n:=32) (m:=17) (z:=(-8844)) (w:=(-8825)) p83813x1_2 p83813x2_3
private theorem p83813x0_3 : Sum (page 83813) 0 81 (-6705) := join (a:=0) (n:=32) (m:=49) (z:=10964) (w:=(-17669)) p83813x0_1 p83813x1_3
private theorem r83813 : Mixed 83813 83814 := rect_one (certify (K:=143) (blocks:=81) (s:=(-444)) (t:=(-6705)) (by decide +kernel) s83813x0_1 p83813x0_3 (by decide +kernel))
private theorem g83813 : Mixed 83814 83833 := from_sparse (skip_interval (n:=19) (w:=0x2016020181022020c8400602368109e02048200a02) (by decide +kernel))
private theorem s83833x0_1 : Sum (candidate 83833) 1 143 (-467) := checked (by decide +kernel)
private theorem p83833x0_1 : Sum (page 83833) 0 32 11026 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83833x1_2 : Sum (page 83833) 32 32 (-8868) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83833x2_3 : Sum (page 83833) 64 17 (-8840) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83833x1_3 : Sum (page 83833) 32 49 (-17708) := join (a:=32) (n:=32) (m:=17) (z:=(-8868)) (w:=(-8840)) p83833x1_2 p83833x2_3
private theorem p83833x0_3 : Sum (page 83833) 0 81 (-6682) := join (a:=0) (n:=32) (m:=49) (z:=11026) (w:=(-17708)) p83833x0_1 p83833x1_3
private theorem r83833 : Mixed 83833 83834 := rect_one (certify (K:=143) (blocks:=81) (s:=(-467)) (t:=(-6682)) (by decide +kernel) s83833x0_1 p83833x0_3 (by decide +kernel))
private theorem g83833 : Mixed 83834 83843 := from_sparse (skip_interval (n:=9) (w:=0x201a00620206810e602) (by decide +kernel))
private theorem s83843x0_1 : Sum (candidate 83843) 1 143 (-444) := checked (by decide +kernel)
private theorem p83843x0_1 : Sum (page 83843) 0 32 11013 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83843x1_2 : Sum (page 83843) 32 32 (-8881) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83843x2_3 : Sum (page 83843) 64 17 (-8837) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83843x1_3 : Sum (page 83843) 32 49 (-17718) := join (a:=32) (n:=32) (m:=17) (z:=(-8881)) (w:=(-8837)) p83843x1_2 p83843x2_3
private theorem p83843x0_3 : Sum (page 83843) 0 81 (-6705) := join (a:=0) (n:=32) (m:=49) (z:=11013) (w:=(-17718)) p83843x0_1 p83843x1_3
private theorem r83843 : Mixed 83843 83844 := rect_one (certify (K:=143) (blocks:=81) (s:=(-444)) (t:=(-6705)) (by decide +kernel) s83843x0_1 p83843x0_3 (by decide +kernel))
private theorem g83843 : Mixed 83844 83857 := from_sparse (skip_interval (n:=13) (w:=0x10028081204238097e08018080a04) (by decide +kernel))
private theorem s83857x0_1 : Sum (candidate 83857) 1 143 (-401) := checked (by decide +kernel)
private theorem p83857x0_1 : Sum (page 83857) 0 32 10979 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83857x1_2 : Sum (page 83857) 32 32 (-8902) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83857x2_3 : Sum (page 83857) 64 17 (-8825) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83857x1_3 : Sum (page 83857) 32 49 (-17727) := join (a:=32) (n:=32) (m:=17) (z:=(-8902)) (w:=(-8825)) p83857x1_2 p83857x2_3
private theorem p83857x0_3 : Sum (page 83857) 0 81 (-6748) := join (a:=0) (n:=32) (m:=49) (z:=10979) (w:=(-17727)) p83857x0_1 p83857x1_3
private theorem r83857 : Mixed 83857 83858 := rect_one (certify (K:=143) (blocks:=81) (s:=(-401)) (t:=(-6748)) (by decide +kernel) s83857x0_1 p83857x0_3 (by decide +kernel))
private theorem g83857 : Mixed 83858 83869 := from_sparse (skip_interval (n:=11) (w:=0x100e02018201a02088100602) (by decide +kernel))
private theorem s83869x0_1 : Sum (candidate 83869) 1 143 (-394) := checked (by decide +kernel)
private theorem p83869x0_1 : Sum (page 83869) 0 32 10968 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83869x1_2 : Sum (page 83869) 32 32 (-8886) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83869x2_3 : Sum (page 83869) 64 17 (-8837) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83869x1_3 : Sum (page 83869) 32 49 (-17723) := join (a:=32) (n:=32) (m:=17) (z:=(-8886)) (w:=(-8837)) p83869x1_2 p83869x2_3
private theorem p83869x0_3 : Sum (page 83869) 0 81 (-6755) := join (a:=0) (n:=32) (m:=49) (z:=10968) (w:=(-17723)) p83869x0_1 p83869x1_3
private theorem r83869 : Mixed 83869 83870 := rect_one (certify (K:=143) (blocks:=81) (s:=(-394)) (t:=(-6755)) (by decide +kernel) s83869x0_1 p83869x0_3 (by decide +kernel))
private theorem g83869 : Mixed 83870 83873 := from_sparse (skip_interval (n:=3) (w:=0x801202) (by decide +kernel))
private theorem s83873x0_1 : Sum (candidate 83873) 1 143 (-387) := checked (by decide +kernel)
private theorem p83873x0_1 : Sum (page 83873) 0 32 10942 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83873x1_2 : Sum (page 83873) 32 32 (-8869) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83873x2_3 : Sum (page 83873) 64 17 (-8835) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83873x1_3 : Sum (page 83873) 32 49 (-17704) := join (a:=32) (n:=32) (m:=17) (z:=(-8869)) (w:=(-8835)) p83873x1_2 p83873x2_3
private theorem p83873x0_3 : Sum (page 83873) 0 81 (-6762) := join (a:=0) (n:=32) (m:=49) (z:=10942) (w:=(-17704)) p83873x0_1 p83873x1_3
private theorem r83873 : Mixed 83873 83874 := rect_one (certify (K:=143) (blocks:=81) (s:=(-387)) (t:=(-6762)) (by decide +kernel) s83873x0_1 p83873x0_3 (by decide +kernel))
private theorem g83873 : Mixed 83874 83891 := from_sparse (skip_interval (n:=17) (w:=0x20d8412a02028100602038204a0201810fa02) (by decide +kernel))
private theorem s83891x0_1 : Sum (candidate 83891) 1 143 (-416) := checked (by decide +kernel)
private theorem p83891x0_1 : Sum (page 83891) 0 32 10905 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83891x1_2 : Sum (page 83891) 32 32 (-8816) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83891x2_3 : Sum (page 83891) 64 17 (-8822) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83891x1_3 : Sum (page 83891) 32 49 (-17638) := join (a:=32) (n:=32) (m:=17) (z:=(-8816)) (w:=(-8822)) p83891x1_2 p83891x2_3
private theorem p83891x0_3 : Sum (page 83891) 0 81 (-6733) := join (a:=0) (n:=32) (m:=49) (z:=10905) (w:=(-17638)) p83891x0_1 p83891x1_3
private theorem r83891 : Mixed 83891 83892 := rect_one (certify (K:=143) (blocks:=81) (s:=(-416)) (t:=(-6733)) (by decide +kernel) s83891x0_1 p83891x0_3 (by decide +kernel))
private theorem g83891 : Mixed 83892 83903 := from_sparse (skip_interval (n:=11) (w:=0x806041a8081608018085604) (by decide +kernel))
private theorem s83903x0_1 : Sum (candidate 83903) 1 143 (-401) := checked (by decide +kernel)
private theorem p83903x0_1 : Sum (page 83903) 0 32 10947 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83903x1_2 : Sum (page 83903) 32 32 (-8852) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83903x2_3 : Sum (page 83903) 64 17 (-8843) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83903x1_3 : Sum (page 83903) 32 49 (-17695) := join (a:=32) (n:=32) (m:=17) (z:=(-8852)) (w:=(-8843)) p83903x1_2 p83903x2_3
private theorem p83903x0_3 : Sum (page 83903) 0 81 (-6748) := join (a:=0) (n:=32) (m:=49) (z:=10947) (w:=(-17695)) p83903x0_1 p83903x1_3
private theorem r83903 : Mixed 83903 83904 := rect_one (certify (K:=143) (blocks:=81) (s:=(-401)) (t:=(-6748)) (by decide +kernel) s83903x0_1 p83903x0_3 (by decide +kernel))
private theorem g83903 : Mixed 83904 83911 := from_sparse (skip_interval (n:=7) (w:=0x80e04048080a40) (by decide +kernel))
private theorem s83911x0_1 : Sum (candidate 83911) 1 143 (-397) := checked (by decide +kernel)
private theorem p83911x0_1 : Sum (page 83911) 0 32 10951 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83911x1_2 : Sum (page 83911) 32 32 (-8873) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83911x2_3 : Sum (page 83911) 64 17 (-8830) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83911x1_3 : Sum (page 83911) 32 49 (-17703) := join (a:=32) (n:=32) (m:=17) (z:=(-8873)) (w:=(-8830)) p83911x1_2 p83911x2_3
private theorem p83911x0_3 : Sum (page 83911) 0 81 (-6752) := join (a:=0) (n:=32) (m:=49) (z:=10951) (w:=(-17703)) p83911x0_1 p83911x1_3
private theorem r83911 : Mixed 83911 83912 := rect_one (certify (K:=143) (blocks:=81) (s:=(-397)) (t:=(-6752)) (by decide +kernel) s83911x0_1 p83911x0_3 (by decide +kernel))
private theorem g83911 : Mixed 83912 83921 := from_sparse (skip_interval (n:=9) (w:=0x10018083e04028080608) (by decide +kernel))
private theorem s83921x0_1 : Sum (candidate 83921) 1 143 (-411) := checked (by decide +kernel)
private theorem p83921x0_1 : Sum (page 83921) 0 32 10958 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83921x1_2 : Sum (page 83921) 32 32 (-8862) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83921x2_3 : Sum (page 83921) 64 17 (-8834) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83921x1_3 : Sum (page 83921) 32 49 (-17696) := join (a:=32) (n:=32) (m:=17) (z:=(-8862)) (w:=(-8834)) p83921x1_2 p83921x2_3
private theorem p83921x0_3 : Sum (page 83921) 0 81 (-6738) := join (a:=0) (n:=32) (m:=49) (z:=10958) (w:=(-17696)) p83921x0_1 p83921x1_3
private theorem r83921 : Mixed 83921 83922 := rect_one (certify (K:=143) (blocks:=81) (s:=(-411)) (t:=(-6738)) (by decide +kernel) s83921x0_1 p83921x0_3 (by decide +kernel))
private theorem g83921 : Mixed 83922 83933 := from_sparse (skip_interval (n:=11) (w:=0x100602088202e02048100e02) (by decide +kernel))
private theorem s83933x0_1 : Sum (candidate 83933) 1 143 (-419) := checked (by decide +kernel)
private theorem p83933x0_1 : Sum (page 83933) 0 32 10992 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83933x1_2 : Sum (page 83933) 32 32 (-8897) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83933x2_3 : Sum (page 83933) 64 17 (-8825) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83933x1_3 : Sum (page 83933) 32 49 (-17722) := join (a:=32) (n:=32) (m:=17) (z:=(-8897)) (w:=(-8825)) p83933x1_2 p83933x2_3
private theorem p83933x0_3 : Sum (page 83933) 0 81 (-6730) := join (a:=0) (n:=32) (m:=49) (z:=10992) (w:=(-17722)) p83933x0_1 p83933x1_3
private theorem r83933 : Mixed 83933 83934 := rect_one (certify (K:=143) (blocks:=81) (s:=(-419)) (t:=(-6730)) (by decide +kernel) s83933x0_1 p83933x0_3 (by decide +kernel))
private theorem g83933 : Mixed 83934 83939 := from_sparse (skip_interval (n:=5) (w:=0x2018800a02) (by decide +kernel))
private theorem s83939x0_1 : Sum (candidate 83939) 1 143 (-439) := checked (by decide +kernel)
private theorem p83939x0_1 : Sum (page 83939) 0 32 10984 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83939x1_2 : Sum (page 83939) 32 32 (-8886) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83939x2_3 : Sum (page 83939) 64 17 (-8808) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83939x1_3 : Sum (page 83939) 32 49 (-17694) := join (a:=32) (n:=32) (m:=17) (z:=(-8886)) (w:=(-8808)) p83939x1_2 p83939x2_3
private theorem p83939x0_3 : Sum (page 83939) 0 81 (-6710) := join (a:=0) (n:=32) (m:=49) (z:=10984) (w:=(-17694)) p83939x0_1 p83939x1_3
private theorem r83939 : Mixed 83939 83940 := rect_one (certify (K:=143) (blocks:=81) (s:=(-439)) (t:=(-6710)) (by decide +kernel) s83939x0_1 p83939x0_3 (by decide +kernel))
private theorem g83939 : Mixed 83940 83969 := from_sparse (skip_interval (n:=29) (w:=0x29018080a04058081208388087604018084a100380806043f8080a080d8081604) (by decide +kernel))
private theorem s83969x0_1 : Sum (candidate 83969) 1 143 (-461) := checked (by decide +kernel)
private theorem p83969x0_1 : Sum (page 83969) 0 32 10949 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83969x1_2 : Sum (page 83969) 32 32 (-8841) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83969x2_3 : Sum (page 83969) 64 17 (-8796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83969x1_3 : Sum (page 83969) 32 49 (-17637) := join (a:=32) (n:=32) (m:=17) (z:=(-8841)) (w:=(-8796)) p83969x1_2 p83969x2_3
private theorem p83969x0_3 : Sum (page 83969) 0 81 (-6688) := join (a:=0) (n:=32) (m:=49) (z:=10949) (w:=(-17637)) p83969x0_1 p83969x1_3
private theorem r83969 : Mixed 83969 83970 := rect_one (certify (K:=143) (blocks:=81) (s:=(-461)) (t:=(-6688)) (by decide +kernel) s83969x0_1 p83969x0_3 (by decide +kernel))
private theorem g83969 : Mixed 83970 83983 := from_sparse (skip_interval (n:=13) (w:=0x2448101202278203202018110602) (by decide +kernel))
private theorem s83983x0_1 : Sum (candidate 83983) 1 143 (-488) := checked (by decide +kernel)
private theorem p83983x0_1 : Sum (page 83983) 0 32 10989 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83983x1_2 : Sum (page 83983) 32 32 (-8855) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83983x2_3 : Sum (page 83983) 64 17 (-8795) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83983x1_3 : Sum (page 83983) 32 49 (-17650) := join (a:=32) (n:=32) (m:=17) (z:=(-8855)) (w:=(-8795)) p83983x1_2 p83983x2_3
private theorem p83983x0_3 : Sum (page 83983) 0 81 (-6661) := join (a:=0) (n:=32) (m:=49) (z:=10989) (w:=(-17650)) p83983x0_1 p83983x1_3
private theorem r83983 : Mixed 83983 83984 := rect_one (certify (K:=143) (blocks:=81) (s:=(-488)) (t:=(-6661)) (by decide +kernel) s83983x0_1 p83983x0_3 (by decide +kernel))
private theorem g83983 : Mixed 83984 83987 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s83987x0_1 : Sum (candidate 83987) 1 143 (-475) := checked (by decide +kernel)
private theorem p83987x0_1 : Sum (page 83987) 0 32 10988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83987x1_2 : Sum (page 83987) 32 32 (-8862) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83987x2_3 : Sum (page 83987) 64 17 (-8800) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83987x1_3 : Sum (page 83987) 32 49 (-17662) := join (a:=32) (n:=32) (m:=17) (z:=(-8862)) (w:=(-8800)) p83987x1_2 p83987x2_3
private theorem p83987x0_3 : Sum (page 83987) 0 81 (-6674) := join (a:=0) (n:=32) (m:=49) (z:=10988) (w:=(-17662)) p83987x0_1 p83987x1_3
private theorem r83987 : Mixed 83987 83988 := rect_one (certify (K:=143) (blocks:=81) (s:=(-475)) (t:=(-6674)) (by decide +kernel) s83987x0_1 p83987x0_3 (by decide +kernel))
private theorem g83987 : Mixed 83988 84011 := from_sparse (skip_interval (n:=23) (w:=0x80608038080a04018094e2009808a204028080e08018085e04) (by decide +kernel))
private theorem s84011x0_1 : Sum (candidate 84011) 1 143 (-451) := checked (by decide +kernel)
private theorem p84011x0_1 : Sum (page 84011) 0 32 10940 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84011x1_2 : Sum (page 84011) 32 32 (-8826) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84011x2_3 : Sum (page 84011) 64 17 (-8812) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84011x1_3 : Sum (page 84011) 32 49 (-17638) := join (a:=32) (n:=32) (m:=17) (z:=(-8826)) (w:=(-8812)) p84011x1_2 p84011x2_3
private theorem p84011x0_3 : Sum (page 84011) 0 81 (-6698) := join (a:=0) (n:=32) (m:=49) (z:=10940) (w:=(-17638)) p84011x0_1 p84011x1_3
private theorem r84011 : Mixed 84011 84012 := rect_one (certify (K:=143) (blocks:=81) (s:=(-451)) (t:=(-6698)) (by decide +kernel) s84011x0_1 p84011x0_3 (by decide +kernel))
private theorem g84011 : Mixed 84012 84017 := from_sparse (skip_interval (n:=5) (w:=0x10048083a04) (by decide +kernel))
private theorem s84017x0_1 : Sum (candidate 84017) 1 143 (-473) := checked (by decide +kernel)
private theorem p84017x0_1 : Sum (page 84017) 0 32 10938 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84017x1_2 : Sum (page 84017) 32 32 (-8809) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84017x2_3 : Sum (page 84017) 64 17 (-8805) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84017x1_3 : Sum (page 84017) 32 49 (-17614) := join (a:=32) (n:=32) (m:=17) (z:=(-8809)) (w:=(-8805)) p84017x1_2 p84017x2_3
private theorem p84017x0_3 : Sum (page 84017) 0 81 (-6676) := join (a:=0) (n:=32) (m:=49) (z:=10938) (w:=(-17614)) p84017x0_1 p84017x1_3
private theorem r84017 : Mixed 84017 84018 := rect_one (certify (K:=143) (blocks:=81) (s:=(-473)) (t:=(-6676)) (by decide +kernel) s84017x0_1 p84017x0_3 (by decide +kernel))
private theorem g84017 : Mixed 84018 84047 := from_sparse (skip_interval (n:=29) (w:=0x201811ca020f8200602098100a020490022020581006020c8209202018101a02) (by decide +kernel))
private theorem s84047x0_1 : Sum (candidate 84047) 1 143 (-492) := checked (by decide +kernel)
private theorem p84047x0_1 : Sum (page 84047) 0 32 10919 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84047x1_2 : Sum (page 84047) 32 32 (-8783) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84047x2_3 : Sum (page 84047) 64 17 (-8793) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84047x1_3 : Sum (page 84047) 32 49 (-17576) := join (a:=32) (n:=32) (m:=17) (z:=(-8783)) (w:=(-8793)) p84047x1_2 p84047x2_3
private theorem p84047x0_3 : Sum (page 84047) 0 81 (-6657) := join (a:=0) (n:=32) (m:=49) (z:=10919) (w:=(-17576)) p84047x0_1 p84047x1_3
private theorem r84047 : Mixed 84047 84048 := rect_one (certify (K:=143) (blocks:=81) (s:=(-492)) (t:=(-6657)) (by decide +kernel) s84047x0_1 p84047x0_3 (by decide +kernel))
private theorem g84047 : Mixed 84048 84053 := from_sparse (skip_interval (n:=5) (w:=0x40d8080e10) (by decide +kernel))
private theorem s84053x0_1 : Sum (candidate 84053) 1 143 (-497) := checked (by decide +kernel)
private theorem p84053x0_1 : Sum (page 84053) 0 32 10916 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84053x1_2 : Sum (page 84053) 32 32 (-8784) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84053x2_3 : Sum (page 84053) 64 17 (-8784) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84053x1_3 : Sum (page 84053) 32 49 (-17568) := join (a:=32) (n:=32) (m:=17) (z:=(-8784)) (w:=(-8784)) p84053x1_2 p84053x2_3
private theorem p84053x0_3 : Sum (page 84053) 0 81 (-6652) := join (a:=0) (n:=32) (m:=49) (z:=10916) (w:=(-17568)) p84053x0_1 p84053x1_3
private theorem r84053 : Mixed 84053 84054 := rect_one (certify (K:=143) (blocks:=81) (s:=(-497)) (t:=(-6652)) (by decide +kernel) s84053x0_1 p84053x0_3 (by decide +kernel))
private theorem g84053 : Mixed 84054 84059 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s84059x0_1 : Sum (candidate 84059) 1 143 (-490) := checked (by decide +kernel)
private theorem p84059x0_1 : Sum (page 84059) 0 32 10919 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84059x1_2 : Sum (page 84059) 32 32 (-8806) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84059x2_3 : Sum (page 84059) 64 17 (-8772) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84059x1_3 : Sum (page 84059) 32 49 (-17578) := join (a:=32) (n:=32) (m:=17) (z:=(-8806)) (w:=(-8772)) p84059x1_2 p84059x2_3
private theorem p84059x0_3 : Sum (page 84059) 0 81 (-6659) := join (a:=0) (n:=32) (m:=49) (z:=10919) (w:=(-17578)) p84059x0_1 p84059x1_3
private theorem r84059 : Mixed 84059 84060 := rect_one (certify (K:=143) (blocks:=81) (s:=(-490)) (t:=(-6659)) (by decide +kernel) s84059x0_1 p84059x0_3 (by decide +kernel))
private theorem g84059 : Mixed 84060 84061 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s84061x0_1 : Sum (candidate 84061) 1 143 (-507) := checked (by decide +kernel)
private theorem p84061x0_1 : Sum (page 84061) 0 32 10928 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84061x1_2 : Sum (page 84061) 32 32 (-8804) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84061x2_3 : Sum (page 84061) 64 17 (-8766) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84061x1_3 : Sum (page 84061) 32 49 (-17570) := join (a:=32) (n:=32) (m:=17) (z:=(-8804)) (w:=(-8766)) p84061x1_2 p84061x2_3
private theorem p84061x0_3 : Sum (page 84061) 0 81 (-6642) := join (a:=0) (n:=32) (m:=49) (z:=10928) (w:=(-17570)) p84061x0_1 p84061x1_3
private theorem r84061 : Mixed 84061 84062 := rect_one (certify (K:=143) (blocks:=81) (s:=(-507)) (t:=(-6642)) (by decide +kernel) s84061x0_1 p84061x0_3 (by decide +kernel))
private theorem g84061 : Mixed 84062 84067 := from_sparse (skip_interval (n:=5) (w:=0x2028800602) (by decide +kernel))
private theorem s84067x0_1 : Sum (candidate 84067) 1 143 (-521) := checked (by decide +kernel)
private theorem p84067x0_1 : Sum (page 84067) 0 32 10953 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84067x1_2 : Sum (page 84067) 32 32 (-8815) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84067x2_3 : Sum (page 84067) 64 17 (-8766) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84067x1_3 : Sum (page 84067) 32 49 (-17581) := join (a:=32) (n:=32) (m:=17) (z:=(-8815)) (w:=(-8766)) p84067x1_2 p84067x2_3
private theorem p84067x0_3 : Sum (page 84067) 0 81 (-6628) := join (a:=0) (n:=32) (m:=49) (z:=10953) (w:=(-17581)) p84067x0_1 p84067x1_3
private theorem r84067 : Mixed 84067 84068 := rect_one (certify (K:=143) (blocks:=81) (s:=(-521)) (t:=(-6628)) (by decide +kernel) s84067x0_1 p84067x0_3 (by decide +kernel))
private theorem g84067 : Mixed 84068 84089 := from_sparse (skip_interval (n:=21) (w:=0x8048080a04178080610298080e04018081608068081204) (by decide +kernel))
private theorem s84089x0_1 : Sum (candidate 84089) 1 143 (-505) := checked (by decide +kernel)
private theorem p84089x0_1 : Sum (page 84089) 0 32 10955 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84089x1_2 : Sum (page 84089) 32 32 (-8833) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84089x2_3 : Sum (page 84089) 64 17 (-8766) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84089x1_3 : Sum (page 84089) 32 49 (-17599) := join (a:=32) (n:=32) (m:=17) (z:=(-8833)) (w:=(-8766)) p84089x1_2 p84089x2_3
private theorem p84089x0_3 : Sum (page 84089) 0 81 (-6644) := join (a:=0) (n:=32) (m:=49) (z:=10955) (w:=(-17599)) p84089x0_1 p84089x1_3
private theorem r84089 : Mixed 84089 84090 := rect_one (certify (K:=143) (blocks:=81) (s:=(-505)) (t:=(-6644)) (by decide +kernel) s84089x0_1 p84089x0_3 (by decide +kernel))
private theorem g84089 : Mixed 84090 84121 := from_sparse (skip_interval (n:=31) (w:=0x200e02018100a02748400602788112e020d8203e0212810060206a000a02018100e02) (by decide +kernel))
private theorem s84121x0_1 : Sum (candidate 84121) 1 143 (-495) := checked (by decide +kernel)
private theorem p84121x0_1 : Sum (page 84121) 0 32 10954 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84121x1_2 : Sum (page 84121) 32 32 (-8837) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84121x2_3 : Sum (page 84121) 64 17 (-8771) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84121x1_3 : Sum (page 84121) 32 49 (-17608) := join (a:=32) (n:=32) (m:=17) (z:=(-8837)) (w:=(-8771)) p84121x1_2 p84121x2_3
private theorem p84121x0_3 : Sum (page 84121) 0 81 (-6654) := join (a:=0) (n:=32) (m:=49) (z:=10954) (w:=(-17608)) p84121x0_1 p84121x1_3
private theorem r84121 : Mixed 84121 84122 := rect_one (certify (K:=143) (blocks:=81) (s:=(-495)) (t:=(-6654)) (by decide +kernel) s84121x0_1 p84121x0_3 (by decide +kernel))
private theorem g84121 : Mixed 84122 84127 := from_sparse (skip_interval (n:=5) (w:=0x23e8101202) (by decide +kernel))
private theorem s84127x0_1 : Sum (candidate 84127) 1 143 (-479) := checked (by decide +kernel)
private theorem p84127x0_1 : Sum (page 84127) 0 32 10933 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84127x1_2 : Sum (page 84127) 32 32 (-8839) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84127x2_3 : Sum (page 84127) 64 17 (-8764) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p84127x1_3 : Sum (page 84127) 32 49 (-17603) := join (a:=32) (n:=32) (m:=17) (z:=(-8839)) (w:=(-8764)) p84127x1_2 p84127x2_3
private theorem p84127x0_3 : Sum (page 84127) 0 81 (-6670) := join (a:=0) (n:=32) (m:=49) (z:=10933) (w:=(-17603)) p84127x0_1 p84127x1_3
private theorem r84127 : Mixed 84127 84128 := rect_one (certify (K:=143) (blocks:=81) (s:=(-479)) (t:=(-6670)) (by decide +kernel) s84127x0_1 p84127x0_3 (by decide +kernel))
private theorem g84127 : Mixed 84128 84131 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem h0_1 : Mixed 83537 83538 := r83537
private theorem h1_2 : Mixed 83538 83557 := g83537
private theorem h2_3 : Mixed 83557 83558 := r83557
private theorem h1_3 : Mixed 83538 83558 := mixed_join (b:=83557) h1_2 h2_3
private theorem h0_3 : Mixed 83537 83558 := mixed_join (b:=83538) h0_1 h1_3
private theorem h3_4 : Mixed 83558 83561 := g83557
private theorem h4_5 : Mixed 83561 83562 := r83561
private theorem h5_6 : Mixed 83562 83563 := g83561
private theorem h4_6 : Mixed 83561 83563 := mixed_join (b:=83562) h4_5 h5_6
private theorem h3_6 : Mixed 83558 83563 := mixed_join (b:=83561) h3_4 h4_6
private theorem h0_6 : Mixed 83537 83563 := mixed_join (b:=83558) h0_3 h3_6
private theorem h6_7 : Mixed 83563 83564 := r83563
private theorem h7_8 : Mixed 83564 83579 := g83563
private theorem h8_9 : Mixed 83579 83580 := r83579
private theorem h7_9 : Mixed 83564 83580 := mixed_join (b:=83579) h7_8 h8_9
private theorem h6_9 : Mixed 83563 83580 := mixed_join (b:=83564) h6_7 h7_9
private theorem h9_10 : Mixed 83580 83591 := g83579
private theorem h10_11 : Mixed 83591 83592 := r83591
private theorem h11_12 : Mixed 83592 83597 := g83591
private theorem h10_12 : Mixed 83591 83597 := mixed_join (b:=83592) h10_11 h11_12
private theorem h9_12 : Mixed 83580 83597 := mixed_join (b:=83591) h9_10 h10_12
private theorem h6_12 : Mixed 83563 83597 := mixed_join (b:=83580) h6_9 h9_12
private theorem h0_12 : Mixed 83537 83597 := mixed_join (b:=83563) h0_6 h6_12
private theorem h12_13 : Mixed 83597 83598 := r83597
private theorem h13_14 : Mixed 83598 83609 := g83597
private theorem h14_15 : Mixed 83609 83610 := r83609
private theorem h13_15 : Mixed 83598 83610 := mixed_join (b:=83609) h13_14 h14_15
private theorem h12_15 : Mixed 83597 83610 := mixed_join (b:=83598) h12_13 h13_15
private theorem h15_16 : Mixed 83610 83617 := g83609
private theorem h16_17 : Mixed 83617 83618 := r83617
private theorem h17_18 : Mixed 83618 83621 := g83617
private theorem h16_18 : Mixed 83617 83621 := mixed_join (b:=83618) h16_17 h17_18
private theorem h15_18 : Mixed 83610 83621 := mixed_join (b:=83617) h15_16 h16_18
private theorem h12_18 : Mixed 83597 83621 := mixed_join (b:=83610) h12_15 h15_18
private theorem h18_19 : Mixed 83621 83622 := r83621
private theorem h19_20 : Mixed 83622 83639 := g83621
private theorem h20_21 : Mixed 83639 83640 := r83639
private theorem h19_21 : Mixed 83622 83640 := mixed_join (b:=83639) h19_20 h20_21
private theorem h18_21 : Mixed 83621 83640 := mixed_join (b:=83622) h18_19 h19_21
private theorem h21_22 : Mixed 83640 83641 := g83639
private theorem h22_23 : Mixed 83641 83642 := r83641
private theorem h23_24 : Mixed 83642 83653 := g83641
private theorem h22_24 : Mixed 83641 83653 := mixed_join (b:=83642) h22_23 h23_24
private theorem h21_24 : Mixed 83640 83653 := mixed_join (b:=83641) h21_22 h22_24
private theorem h18_24 : Mixed 83621 83653 := mixed_join (b:=83640) h18_21 h21_24
private theorem h12_24 : Mixed 83597 83653 := mixed_join (b:=83621) h12_18 h18_24
private theorem h0_24 : Mixed 83537 83653 := mixed_join (b:=83597) h0_12 h12_24
private theorem h24_25 : Mixed 83653 83654 := r83653
private theorem h25_26 : Mixed 83654 83663 := g83653
private theorem h26_27 : Mixed 83663 83664 := r83663
private theorem h25_27 : Mixed 83654 83664 := mixed_join (b:=83663) h25_26 h26_27
private theorem h24_27 : Mixed 83653 83664 := mixed_join (b:=83654) h24_25 h25_27
private theorem h27_28 : Mixed 83664 83689 := g83663
private theorem h28_29 : Mixed 83689 83690 := r83689
private theorem h29_30 : Mixed 83690 83701 := g83689
private theorem h28_30 : Mixed 83689 83701 := mixed_join (b:=83690) h28_29 h29_30
private theorem h27_30 : Mixed 83664 83701 := mixed_join (b:=83689) h27_28 h28_30
private theorem h24_30 : Mixed 83653 83701 := mixed_join (b:=83664) h24_27 h27_30
private theorem h30_31 : Mixed 83701 83702 := r83701
private theorem h31_32 : Mixed 83702 83717 := g83701
private theorem h32_33 : Mixed 83717 83718 := r83717
private theorem h31_33 : Mixed 83702 83718 := mixed_join (b:=83717) h31_32 h32_33
private theorem h30_33 : Mixed 83701 83718 := mixed_join (b:=83702) h30_31 h31_33
private theorem h33_34 : Mixed 83718 83719 := g83717
private theorem h34_35 : Mixed 83719 83720 := r83719
private theorem h35_36 : Mixed 83720 83737 := g83719
private theorem h34_36 : Mixed 83719 83737 := mixed_join (b:=83720) h34_35 h35_36
private theorem h33_36 : Mixed 83718 83737 := mixed_join (b:=83719) h33_34 h34_36
private theorem h30_36 : Mixed 83701 83737 := mixed_join (b:=83718) h30_33 h33_36
private theorem h24_36 : Mixed 83653 83737 := mixed_join (b:=83701) h24_30 h30_36
private theorem h36_37 : Mixed 83737 83738 := r83737
private theorem h37_38 : Mixed 83738 83761 := g83737
private theorem h38_39 : Mixed 83761 83762 := r83761
private theorem h37_39 : Mixed 83738 83762 := mixed_join (b:=83761) h37_38 h38_39
private theorem h36_39 : Mixed 83737 83762 := mixed_join (b:=83738) h36_37 h37_39
private theorem h39_40 : Mixed 83762 83773 := g83761
private theorem h40_41 : Mixed 83773 83774 := r83773
private theorem h41_42 : Mixed 83774 83777 := g83773
private theorem h40_42 : Mixed 83773 83777 := mixed_join (b:=83774) h40_41 h41_42
private theorem h39_42 : Mixed 83762 83777 := mixed_join (b:=83773) h39_40 h40_42
private theorem h36_42 : Mixed 83737 83777 := mixed_join (b:=83762) h36_39 h39_42
private theorem h42_43 : Mixed 83777 83778 := r83777
private theorem h43_44 : Mixed 83778 83791 := g83777
private theorem h44_45 : Mixed 83791 83792 := r83791
private theorem h43_45 : Mixed 83778 83792 := mixed_join (b:=83791) h43_44 h44_45
private theorem h42_45 : Mixed 83777 83792 := mixed_join (b:=83778) h42_43 h43_45
private theorem h45_46 : Mixed 83792 83813 := g83791
private theorem h46_47 : Mixed 83813 83814 := r83813
private theorem h47_48 : Mixed 83814 83833 := g83813
private theorem h46_48 : Mixed 83813 83833 := mixed_join (b:=83814) h46_47 h47_48
private theorem h45_48 : Mixed 83792 83833 := mixed_join (b:=83813) h45_46 h46_48
private theorem h42_48 : Mixed 83777 83833 := mixed_join (b:=83792) h42_45 h45_48
private theorem h36_48 : Mixed 83737 83833 := mixed_join (b:=83777) h36_42 h42_48
private theorem h24_48 : Mixed 83653 83833 := mixed_join (b:=83737) h24_36 h36_48
private theorem h0_48 : Mixed 83537 83833 := mixed_join (b:=83653) h0_24 h24_48
private theorem h48_49 : Mixed 83833 83834 := r83833
private theorem h49_50 : Mixed 83834 83843 := g83833
private theorem h50_51 : Mixed 83843 83844 := r83843
private theorem h49_51 : Mixed 83834 83844 := mixed_join (b:=83843) h49_50 h50_51
private theorem h48_51 : Mixed 83833 83844 := mixed_join (b:=83834) h48_49 h49_51
private theorem h51_52 : Mixed 83844 83857 := g83843
private theorem h52_53 : Mixed 83857 83858 := r83857
private theorem h53_54 : Mixed 83858 83869 := g83857
private theorem h52_54 : Mixed 83857 83869 := mixed_join (b:=83858) h52_53 h53_54
private theorem h51_54 : Mixed 83844 83869 := mixed_join (b:=83857) h51_52 h52_54
private theorem h48_54 : Mixed 83833 83869 := mixed_join (b:=83844) h48_51 h51_54
private theorem h54_55 : Mixed 83869 83870 := r83869
private theorem h55_56 : Mixed 83870 83873 := g83869
private theorem h56_57 : Mixed 83873 83874 := r83873
private theorem h55_57 : Mixed 83870 83874 := mixed_join (b:=83873) h55_56 h56_57
private theorem h54_57 : Mixed 83869 83874 := mixed_join (b:=83870) h54_55 h55_57
private theorem h57_58 : Mixed 83874 83891 := g83873
private theorem h58_59 : Mixed 83891 83892 := r83891
private theorem h59_60 : Mixed 83892 83903 := g83891
private theorem h58_60 : Mixed 83891 83903 := mixed_join (b:=83892) h58_59 h59_60
private theorem h57_60 : Mixed 83874 83903 := mixed_join (b:=83891) h57_58 h58_60
private theorem h54_60 : Mixed 83869 83903 := mixed_join (b:=83874) h54_57 h57_60
private theorem h48_60 : Mixed 83833 83903 := mixed_join (b:=83869) h48_54 h54_60
private theorem h60_61 : Mixed 83903 83904 := r83903
private theorem h61_62 : Mixed 83904 83911 := g83903
private theorem h62_63 : Mixed 83911 83912 := r83911
private theorem h61_63 : Mixed 83904 83912 := mixed_join (b:=83911) h61_62 h62_63
private theorem h60_63 : Mixed 83903 83912 := mixed_join (b:=83904) h60_61 h61_63
private theorem h63_64 : Mixed 83912 83921 := g83911
private theorem h64_65 : Mixed 83921 83922 := r83921
private theorem h65_66 : Mixed 83922 83933 := g83921
private theorem h64_66 : Mixed 83921 83933 := mixed_join (b:=83922) h64_65 h65_66
private theorem h63_66 : Mixed 83912 83933 := mixed_join (b:=83921) h63_64 h64_66
private theorem h60_66 : Mixed 83903 83933 := mixed_join (b:=83912) h60_63 h63_66
private theorem h66_67 : Mixed 83933 83934 := r83933
private theorem h67_68 : Mixed 83934 83939 := g83933
private theorem h68_69 : Mixed 83939 83940 := r83939
private theorem h67_69 : Mixed 83934 83940 := mixed_join (b:=83939) h67_68 h68_69
private theorem h66_69 : Mixed 83933 83940 := mixed_join (b:=83934) h66_67 h67_69
private theorem h69_70 : Mixed 83940 83969 := g83939
private theorem h70_71 : Mixed 83969 83970 := r83969
private theorem h71_72 : Mixed 83970 83983 := g83969
private theorem h70_72 : Mixed 83969 83983 := mixed_join (b:=83970) h70_71 h71_72
private theorem h69_72 : Mixed 83940 83983 := mixed_join (b:=83969) h69_70 h70_72
private theorem h66_72 : Mixed 83933 83983 := mixed_join (b:=83940) h66_69 h69_72
private theorem h60_72 : Mixed 83903 83983 := mixed_join (b:=83933) h60_66 h66_72
private theorem h48_72 : Mixed 83833 83983 := mixed_join (b:=83903) h48_60 h60_72
private theorem h72_73 : Mixed 83983 83984 := r83983
private theorem h73_74 : Mixed 83984 83987 := g83983
private theorem h74_75 : Mixed 83987 83988 := r83987
private theorem h73_75 : Mixed 83984 83988 := mixed_join (b:=83987) h73_74 h74_75
private theorem h72_75 : Mixed 83983 83988 := mixed_join (b:=83984) h72_73 h73_75
private theorem h75_76 : Mixed 83988 84011 := g83987
private theorem h76_77 : Mixed 84011 84012 := r84011
private theorem h77_78 : Mixed 84012 84017 := g84011
private theorem h76_78 : Mixed 84011 84017 := mixed_join (b:=84012) h76_77 h77_78
private theorem h75_78 : Mixed 83988 84017 := mixed_join (b:=84011) h75_76 h76_78
private theorem h72_78 : Mixed 83983 84017 := mixed_join (b:=83988) h72_75 h75_78
private theorem h78_79 : Mixed 84017 84018 := r84017
private theorem h79_80 : Mixed 84018 84047 := g84017
private theorem h80_81 : Mixed 84047 84048 := r84047
private theorem h79_81 : Mixed 84018 84048 := mixed_join (b:=84047) h79_80 h80_81
private theorem h78_81 : Mixed 84017 84048 := mixed_join (b:=84018) h78_79 h79_81
private theorem h81_82 : Mixed 84048 84053 := g84047
private theorem h82_83 : Mixed 84053 84054 := r84053
private theorem h83_84 : Mixed 84054 84059 := g84053
private theorem h82_84 : Mixed 84053 84059 := mixed_join (b:=84054) h82_83 h83_84
private theorem h81_84 : Mixed 84048 84059 := mixed_join (b:=84053) h81_82 h82_84
private theorem h78_84 : Mixed 84017 84059 := mixed_join (b:=84048) h78_81 h81_84
private theorem h72_84 : Mixed 83983 84059 := mixed_join (b:=84017) h72_78 h78_84
private theorem h84_85 : Mixed 84059 84060 := r84059
private theorem h85_86 : Mixed 84060 84061 := g84059
private theorem h86_87 : Mixed 84061 84062 := r84061
private theorem h85_87 : Mixed 84060 84062 := mixed_join (b:=84061) h85_86 h86_87
private theorem h84_87 : Mixed 84059 84062 := mixed_join (b:=84060) h84_85 h85_87
private theorem h87_88 : Mixed 84062 84067 := g84061
private theorem h88_89 : Mixed 84067 84068 := r84067
private theorem h89_90 : Mixed 84068 84089 := g84067
private theorem h88_90 : Mixed 84067 84089 := mixed_join (b:=84068) h88_89 h89_90
private theorem h87_90 : Mixed 84062 84089 := mixed_join (b:=84067) h87_88 h88_90
private theorem h84_90 : Mixed 84059 84089 := mixed_join (b:=84062) h84_87 h87_90
private theorem h90_91 : Mixed 84089 84090 := r84089
private theorem h91_92 : Mixed 84090 84121 := g84089
private theorem h92_93 : Mixed 84121 84122 := r84121
private theorem h91_93 : Mixed 84090 84122 := mixed_join (b:=84121) h91_92 h92_93
private theorem h90_93 : Mixed 84089 84122 := mixed_join (b:=84090) h90_91 h91_93
private theorem h93_94 : Mixed 84122 84127 := g84121
private theorem h94_95 : Mixed 84127 84128 := r84127
private theorem h95_96 : Mixed 84128 84131 := g84127
private theorem h94_96 : Mixed 84127 84131 := mixed_join (b:=84128) h94_95 h95_96
private theorem h93_96 : Mixed 84122 84131 := mixed_join (b:=84127) h93_94 h94_96
private theorem h90_96 : Mixed 84089 84131 := mixed_join (b:=84122) h90_93 h93_96
private theorem h84_96 : Mixed 84059 84131 := mixed_join (b:=84089) h84_90 h90_96
private theorem h72_96 : Mixed 83983 84131 := mixed_join (b:=84059) h72_84 h84_96
private theorem h48_96 : Mixed 83833 84131 := mixed_join (b:=83983) h48_72 h72_96
private theorem h0_96 : Mixed 83537 84131 := mixed_join (b:=83833) h0_48 h48_96
public theorem rows : Mixed 83537 84131 := h0_96
end ButheNumeric.Rect.RectGroup172
