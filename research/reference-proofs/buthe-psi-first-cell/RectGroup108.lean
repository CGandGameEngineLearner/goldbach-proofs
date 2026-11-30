module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup108
private theorem s49669x0_1 : Sum (candidate 49669) 1 185 502 := checked (by decide +kernel)
private theorem p49669x0_1 : Sum (page 49669) 0 32 18582 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49669x1_2 : Sum (page 49669) 32 32 (-14935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49669x0_2 : Sum (page 49669) 0 64 3647 := join (a:=0) (n:=32) (m:=32) (z:=18582) (w:=(-14935)) p49669x0_1 p49669x1_2
private theorem p49669x2_3 : Sum (page 49669) 64 32 (-19110) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49669x3_4 : Sum (page 49669) 96 10 13852 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49669x2_4 : Sum (page 49669) 64 42 (-5258) := join (a:=64) (n:=32) (m:=10) (z:=(-19110)) (w:=13852) p49669x2_3 p49669x3_4
private theorem p49669x0_4 : Sum (page 49669) 0 106 (-1611) := join (a:=0) (n:=64) (m:=42) (z:=3647) (w:=(-5258)) p49669x0_2 p49669x2_4
private theorem r49669 : Mixed 49669 49670 := rect_one (certify (K:=185) (blocks:=106) (s:=502) (t:=(-1611)) (by decide +kernel) s49669x0_1 p49669x0_4 (by decide +kernel))
private theorem g49669 : Mixed 49670 49681 := from_sparse (skip_interval (n:=11) (w:=0x400e02018103202068201202) (by decide +kernel))
private theorem s49681x0_1 : Sum (candidate 49681) 1 185 510 := checked (by decide +kernel)
private theorem p49681x0_1 : Sum (page 49681) 0 32 18551 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49681x1_2 : Sum (page 49681) 32 32 (-14950) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49681x0_2 : Sum (page 49681) 0 64 3601 := join (a:=0) (n:=32) (m:=32) (z:=18551) (w:=(-14950)) p49681x0_1 p49681x1_2
private theorem p49681x2_3 : Sum (page 49681) 64 32 (-19081) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49681x3_4 : Sum (page 49681) 96 10 13861 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49681x2_4 : Sum (page 49681) 64 42 (-5220) := join (a:=64) (n:=32) (m:=10) (z:=(-19081)) (w:=13861) p49681x2_3 p49681x3_4
private theorem p49681x0_4 : Sum (page 49681) 0 106 (-1619) := join (a:=0) (n:=64) (m:=42) (z:=3601) (w:=(-5220)) p49681x0_2 p49681x2_4
private theorem r49681 : Mixed 49681 49682 := rect_one (certify (K:=185) (blocks:=106) (s:=510) (t:=(-1619)) (by decide +kernel) s49681x0_1 p49681x0_4 (by decide +kernel))
private theorem g49681 : Mixed 49682 49697 := from_sparse (skip_interval (n:=15) (w:=0x800602038102202048201602028100602) (by decide +kernel))
private theorem s49697x0_1 : Sum (candidate 49697) 1 185 496 := checked (by decide +kernel)
private theorem p49697x0_1 : Sum (page 49697) 0 32 18520 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49697x1_2 : Sum (page 49697) 32 32 (-14945) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49697x0_2 : Sum (page 49697) 0 64 3575 := join (a:=0) (n:=32) (m:=32) (z:=18520) (w:=(-14945)) p49697x0_1 p49697x1_2
private theorem p49697x2_3 : Sum (page 49697) 64 32 (-19031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49697x3_4 : Sum (page 49697) 96 10 13851 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49697x2_4 : Sum (page 49697) 64 42 (-5180) := join (a:=64) (n:=32) (m:=10) (z:=(-19031)) (w:=13851) p49697x2_3 p49697x3_4
private theorem p49697x0_4 : Sum (page 49697) 0 106 (-1605) := join (a:=0) (n:=64) (m:=42) (z:=3575) (w:=(-5180)) p49697x0_2 p49697x2_4
private theorem r49697 : Mixed 49697 49698 := rect_one (certify (K:=185) (blocks:=106) (s:=496) (t:=(-1605)) (by decide +kernel) s49697x0_1 p49697x0_4 (by decide +kernel))
private theorem g49697 : Mixed 49698 49711 := from_sparse (skip_interval (n:=13) (w:=0x2058103602028202e02018101a02) (by decide +kernel))
private theorem s49711x0_1 : Sum (candidate 49711) 1 185 465 := checked (by decide +kernel)
private theorem p49711x0_1 : Sum (page 49711) 0 32 18451 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49711x1_2 : Sum (page 49711) 32 32 (-14891) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49711x0_2 : Sum (page 49711) 0 64 3560 := join (a:=0) (n:=32) (m:=32) (z:=18451) (w:=(-14891)) p49711x0_1 p49711x1_2
private theorem p49711x2_3 : Sum (page 49711) 64 32 (-18990) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49711x3_4 : Sum (page 49711) 96 10 13856 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49711x2_4 : Sum (page 49711) 64 42 (-5134) := join (a:=64) (n:=32) (m:=10) (z:=(-18990)) (w:=13856) p49711x2_3 p49711x3_4
private theorem p49711x0_4 : Sum (page 49711) 0 106 (-1574) := join (a:=0) (n:=64) (m:=42) (z:=3560) (w:=(-5134)) p49711x0_2 p49711x2_4
private theorem r49711 : Mixed 49711 49712 := rect_one (certify (K:=185) (blocks:=106) (s:=465) (t:=(-1574)) (by decide +kernel) s49711x0_1 p49711x0_4 (by decide +kernel))
private theorem g49711 : Mixed 49712 49727 := from_sparse (skip_interval (n:=15) (w:=0x81204098080e0801808a604028080610) (by decide +kernel))
private theorem s49727x0_1 : Sum (candidate 49727) 1 185 429 := checked (by decide +kernel)
private theorem p49727x0_1 : Sum (page 49727) 0 32 18507 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49727x1_2 : Sum (page 49727) 32 32 (-14910) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49727x0_2 : Sum (page 49727) 0 64 3597 := join (a:=0) (n:=32) (m:=32) (z:=18507) (w:=(-14910)) p49727x0_1 p49727x1_2
private theorem p49727x2_3 : Sum (page 49727) 64 32 (-18977) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49727x3_4 : Sum (page 49727) 96 10 13842 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49727x2_4 : Sum (page 49727) 64 42 (-5135) := join (a:=64) (n:=32) (m:=10) (z:=(-18977)) (w:=13842) p49727x2_3 p49727x3_4
private theorem p49727x0_4 : Sum (page 49727) 0 106 (-1538) := join (a:=0) (n:=64) (m:=42) (z:=3597) (w:=(-5135)) p49727x0_2 p49727x2_4
private theorem r49727 : Mixed 49727 49728 := rect_one (certify (K:=185) (blocks:=106) (s:=429) (t:=(-1538)) (by decide +kernel) s49727x0_1 p49727x0_4 (by decide +kernel))
private theorem g49727 : Mixed 49728 49729 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s49729x0_1 : Sum (candidate 49729) 1 185 416 := checked (by decide +kernel)
private theorem p49729x0_1 : Sum (page 49729) 0 32 18537 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49729x1_2 : Sum (page 49729) 32 32 (-14912) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49729x0_2 : Sum (page 49729) 0 64 3625 := join (a:=0) (n:=32) (m:=32) (z:=18537) (w:=(-14912)) p49729x0_1 p49729x1_2
private theorem p49729x2_3 : Sum (page 49729) 64 32 (-18988) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49729x3_4 : Sum (page 49729) 96 10 13838 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49729x2_4 : Sum (page 49729) 64 42 (-5150) := join (a:=64) (n:=32) (m:=10) (z:=(-18988)) (w:=13838) p49729x2_3 p49729x3_4
private theorem p49729x0_4 : Sum (page 49729) 0 106 (-1525) := join (a:=0) (n:=64) (m:=42) (z:=3625) (w:=(-5150)) p49729x0_2 p49729x2_4
private theorem r49729 : Mixed 49729 49730 := rect_one (certify (K:=185) (blocks:=106) (s:=416) (t:=(-1525)) (by decide +kernel) s49729x0_1 p49729x0_4 (by decide +kernel))
private theorem g49729 : Mixed 49730 49739 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02148100602) (by decide +kernel))
private theorem s49739x0_1 : Sum (candidate 49739) 1 185 429 := checked (by decide +kernel)
private theorem p49739x0_1 : Sum (page 49739) 0 32 18553 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49739x1_2 : Sum (page 49739) 32 32 (-14969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49739x0_2 : Sum (page 49739) 0 64 3584 := join (a:=0) (n:=32) (m:=32) (z:=18553) (w:=(-14969)) p49739x0_1 p49739x1_2
private theorem p49739x2_3 : Sum (page 49739) 64 32 (-18961) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49739x3_4 : Sum (page 49739) 96 10 13839 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49739x2_4 : Sum (page 49739) 64 42 (-5122) := join (a:=64) (n:=32) (m:=10) (z:=(-18961)) (w:=13839) p49739x2_3 p49739x3_4
private theorem p49739x0_4 : Sum (page 49739) 0 106 (-1538) := join (a:=0) (n:=64) (m:=42) (z:=3584) (w:=(-5122)) p49739x0_2 p49739x2_4
private theorem r49739 : Mixed 49739 49740 := rect_one (certify (K:=185) (blocks:=106) (s:=429) (t:=(-1538)) (by decide +kernel) s49739x0_1 p49739x0_4 (by decide +kernel))
private theorem g49739 : Mixed 49740 49741 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s49741x0_1 : Sum (candidate 49741) 1 185 415 := checked (by decide +kernel)
private theorem p49741x0_1 : Sum (page 49741) 0 32 18543 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49741x1_2 : Sum (page 49741) 32 32 (-14957) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49741x0_2 : Sum (page 49741) 0 64 3586 := join (a:=0) (n:=32) (m:=32) (z:=18543) (w:=(-14957)) p49741x0_1 p49741x1_2
private theorem p49741x2_3 : Sum (page 49741) 64 32 (-18946) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49741x3_4 : Sum (page 49741) 96 10 13836 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49741x2_4 : Sum (page 49741) 64 42 (-5110) := join (a:=64) (n:=32) (m:=10) (z:=(-18946)) (w:=13836) p49741x2_3 p49741x3_4
private theorem p49741x0_4 : Sum (page 49741) 0 106 (-1524) := join (a:=0) (n:=64) (m:=42) (z:=3586) (w:=(-5110)) p49741x0_2 p49741x2_4
private theorem r49741 : Mixed 49741 49742 := rect_one (certify (K:=185) (blocks:=106) (s:=415) (t:=(-1524)) (by decide +kernel) s49741x0_1 p49741x0_4 (by decide +kernel))
private theorem g49741 : Mixed 49742 49747 := from_sparse (skip_interval (n:=5) (w:=0x2028401202) (by decide +kernel))
private theorem s49747x0_1 : Sum (candidate 49747) 1 185 389 := checked (by decide +kernel)
private theorem p49747x0_1 : Sum (page 49747) 0 32 18525 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49747x1_2 : Sum (page 49747) 32 32 (-14951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49747x0_2 : Sum (page 49747) 0 64 3574 := join (a:=0) (n:=32) (m:=32) (z:=18525) (w:=(-14951)) p49747x0_1 p49747x1_2
private theorem p49747x2_3 : Sum (page 49747) 64 32 (-18938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49747x3_4 : Sum (page 49747) 96 10 13866 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49747x2_4 : Sum (page 49747) 64 42 (-5072) := join (a:=64) (n:=32) (m:=10) (z:=(-18938)) (w:=13866) p49747x2_3 p49747x3_4
private theorem p49747x0_4 : Sum (page 49747) 0 106 (-1498) := join (a:=0) (n:=64) (m:=42) (z:=3574) (w:=(-5072)) p49747x0_2 p49747x2_4
private theorem r49747 : Mixed 49747 49748 := rect_one (certify (K:=185) (blocks:=106) (s:=389) (t:=(-1498)) (by decide +kernel) s49747x0_1 p49747x0_4 (by decide +kernel))
private theorem g49747 : Mixed 49748 49757 := from_sparse (skip_interval (n:=9) (w:=0x4018081608068080604) (by decide +kernel))
private theorem s49757x0_1 : Sum (candidate 49757) 1 185 412 := checked (by decide +kernel)
private theorem p49757x0_1 : Sum (page 49757) 0 32 18536 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49757x1_2 : Sum (page 49757) 32 32 (-14962) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49757x0_2 : Sum (page 49757) 0 64 3574 := join (a:=0) (n:=32) (m:=32) (z:=18536) (w:=(-14962)) p49757x0_1 p49757x1_2
private theorem p49757x2_3 : Sum (page 49757) 64 32 (-18966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49757x3_4 : Sum (page 49757) 96 10 13871 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49757x2_4 : Sum (page 49757) 64 42 (-5095) := join (a:=64) (n:=32) (m:=10) (z:=(-18966)) (w:=13871) p49757x2_3 p49757x3_4
private theorem p49757x0_4 : Sum (page 49757) 0 106 (-1521) := join (a:=0) (n:=64) (m:=42) (z:=3574) (w:=(-5095)) p49757x0_2 p49757x2_4
private theorem r49757 : Mixed 49757 49758 := rect_one (certify (K:=185) (blocks:=106) (s:=412) (t:=(-1521)) (by decide +kernel) s49757x0_1 p49757x0_4 (by decide +kernel))
private theorem g49757 : Mixed 49758 49783 := from_sparse (skip_interval (n:=25) (w:=0x2218101202038403202018108e024e8200602028100e020d8802202) (by decide +kernel))
private theorem s49783x0_1 : Sum (candidate 49783) 1 185 454 := checked (by decide +kernel)
private theorem p49783x0_1 : Sum (page 49783) 0 32 18466 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49783x1_2 : Sum (page 49783) 32 32 (-14901) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49783x0_2 : Sum (page 49783) 0 64 3565 := join (a:=0) (n:=32) (m:=32) (z:=18466) (w:=(-14901)) p49783x0_1 p49783x1_2
private theorem p49783x2_3 : Sum (page 49783) 64 32 (-18993) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49783x3_4 : Sum (page 49783) 96 10 13865 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49783x2_4 : Sum (page 49783) 64 42 (-5128) := join (a:=64) (n:=32) (m:=10) (z:=(-18993)) (w:=13865) p49783x2_3 p49783x3_4
private theorem p49783x0_4 : Sum (page 49783) 0 106 (-1563) := join (a:=0) (n:=64) (m:=42) (z:=3565) (w:=(-5128)) p49783x0_2 p49783x2_4
private theorem r49783 : Mixed 49783 49784 := rect_one (certify (K:=185) (blocks:=106) (s:=454) (t:=(-1563)) (by decide +kernel) s49783x0_1 p49783x0_4 (by decide +kernel))
private theorem g49783 : Mixed 49784 49787 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s49787x0_1 : Sum (candidate 49787) 1 185 447 := checked (by decide +kernel)
private theorem p49787x0_1 : Sum (page 49787) 0 32 18483 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49787x1_2 : Sum (page 49787) 32 32 (-14890) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49787x0_2 : Sum (page 49787) 0 64 3593 := join (a:=0) (n:=32) (m:=32) (z:=18483) (w:=(-14890)) p49787x0_1 p49787x1_2
private theorem p49787x2_3 : Sum (page 49787) 64 32 (-19005) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49787x3_4 : Sum (page 49787) 96 10 13856 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49787x2_4 : Sum (page 49787) 64 42 (-5149) := join (a:=64) (n:=32) (m:=10) (z:=(-19005)) (w:=13856) p49787x2_3 p49787x3_4
private theorem p49787x0_4 : Sum (page 49787) 0 106 (-1556) := join (a:=0) (n:=64) (m:=42) (z:=3593) (w:=(-5149)) p49787x0_2 p49787x2_4
private theorem r49787 : Mixed 49787 49788 := rect_one (certify (K:=185) (blocks:=106) (s:=447) (t:=(-1556)) (by decide +kernel) s49787x0_1 p49787x0_4 (by decide +kernel))
private theorem g49787 : Mixed 49788 49789 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s49789x0_1 : Sum (candidate 49789) 1 185 459 := checked (by decide +kernel)
private theorem p49789x0_1 : Sum (page 49789) 0 32 18478 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49789x1_2 : Sum (page 49789) 32 32 (-14895) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49789x0_2 : Sum (page 49789) 0 64 3583 := join (a:=0) (n:=32) (m:=32) (z:=18478) (w:=(-14895)) p49789x0_1 p49789x1_2
private theorem p49789x2_3 : Sum (page 49789) 64 32 (-18996) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49789x3_4 : Sum (page 49789) 96 10 13845 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49789x2_4 : Sum (page 49789) 64 42 (-5151) := join (a:=64) (n:=32) (m:=10) (z:=(-18996)) (w:=13845) p49789x2_3 p49789x3_4
private theorem p49789x0_4 : Sum (page 49789) 0 106 (-1568) := join (a:=0) (n:=64) (m:=42) (z:=3583) (w:=(-5151)) p49789x0_2 p49789x2_4
private theorem r49789 : Mixed 49789 49790 := rect_one (certify (K:=185) (blocks:=106) (s:=459) (t:=(-1568)) (by decide +kernel) s49789x0_1 p49789x0_4 (by decide +kernel))
private theorem g49789 : Mixed 49790 49801 := from_sparse (skip_interval (n:=11) (w:=0x202602048100a0208a000602) (by decide +kernel))
private theorem s49801x0_1 : Sum (candidate 49801) 1 184 444 := checked (by decide +kernel)
private theorem p49801x0_1 : Sum (page 49801) 0 32 18494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49801x1_2 : Sum (page 49801) 32 32 (-14864) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49801x0_2 : Sum (page 49801) 0 64 3630 := join (a:=0) (n:=32) (m:=32) (z:=18494) (w:=(-14864)) p49801x0_1 p49801x1_2
private theorem p49801x2_3 : Sum (page 49801) 64 32 (-19003) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49801x3_4 : Sum (page 49801) 96 10 13826 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49801x2_4 : Sum (page 49801) 64 42 (-5177) := join (a:=64) (n:=32) (m:=10) (z:=(-19003)) (w:=13826) p49801x2_3 p49801x3_4
private theorem p49801x0_4 : Sum (page 49801) 0 106 (-1547) := join (a:=0) (n:=64) (m:=42) (z:=3630) (w:=(-5177)) p49801x0_2 p49801x2_4
private theorem r49801 : Mixed 49801 49802 := rect_one (certify (K:=184) (blocks:=106) (s:=444) (t:=(-1547)) (by decide +kernel) s49801x0_1 p49801x0_4 (by decide +kernel))
private theorem g49801 : Mixed 49802 49807 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s49807x0_1 : Sum (candidate 49807) 1 186 470 := checked (by decide +kernel)
private theorem p49807x0_1 : Sum (page 49807) 0 32 18480 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49807x1_2 : Sum (page 49807) 32 32 (-14891) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49807x0_2 : Sum (page 49807) 0 64 3589 := join (a:=0) (n:=32) (m:=32) (z:=18480) (w:=(-14891)) p49807x0_1 p49807x1_2
private theorem p49807x2_3 : Sum (page 49807) 64 32 (-19013) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49807x3_4 : Sum (page 49807) 96 9 13839 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49807x2_4 : Sum (page 49807) 64 41 (-5174) := join (a:=64) (n:=32) (m:=9) (z:=(-19013)) (w:=13839) p49807x2_3 p49807x3_4
private theorem p49807x0_4 : Sum (page 49807) 0 105 (-1585) := join (a:=0) (n:=64) (m:=41) (z:=3589) (w:=(-5174)) p49807x0_2 p49807x2_4
private theorem r49807 : Mixed 49807 49808 := rect_one (certify (K:=186) (blocks:=105) (s:=470) (t:=(-1585)) (by decide +kernel) s49807x0_1 p49807x0_4 (by decide +kernel))
private theorem g49807 : Mixed 49808 49811 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s49811x0_1 : Sum (candidate 49811) 1 186 471 := checked (by decide +kernel)
private theorem p49811x0_1 : Sum (page 49811) 0 32 18505 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49811x1_2 : Sum (page 49811) 32 32 (-14895) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49811x0_2 : Sum (page 49811) 0 64 3610 := join (a:=0) (n:=32) (m:=32) (z:=18505) (w:=(-14895)) p49811x0_1 p49811x1_2
private theorem p49811x2_3 : Sum (page 49811) 64 32 (-19023) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49811x3_4 : Sum (page 49811) 96 9 13827 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49811x2_4 : Sum (page 49811) 64 41 (-5196) := join (a:=64) (n:=32) (m:=9) (z:=(-19023)) (w:=13827) p49811x2_3 p49811x3_4
private theorem p49811x0_4 : Sum (page 49811) 0 105 (-1586) := join (a:=0) (n:=64) (m:=41) (z:=3610) (w:=(-5196)) p49811x0_2 p49811x2_4
private theorem r49811 : Mixed 49811 49812 := rect_one (certify (K:=186) (blocks:=105) (s:=471) (t:=(-1586)) (by decide +kernel) s49811x0_1 p49811x0_4 (by decide +kernel))
private theorem g49811 : Mixed 49812 49823 := from_sparse (skip_interval (n:=11) (w:=0x80604038083e0866808da04) (by decide +kernel))
private theorem s49823x0_1 : Sum (candidate 49823) 1 186 519 := checked (by decide +kernel)
private theorem p49823x0_1 : Sum (page 49823) 0 32 18484 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49823x1_2 : Sum (page 49823) 32 32 (-14889) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49823x0_2 : Sum (page 49823) 0 64 3595 := join (a:=0) (n:=32) (m:=32) (z:=18484) (w:=(-14889)) p49823x0_1 p49823x1_2
private theorem p49823x2_3 : Sum (page 49823) 64 32 (-19065) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49823x3_4 : Sum (page 49823) 96 9 13836 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49823x2_4 : Sum (page 49823) 64 41 (-5229) := join (a:=64) (n:=32) (m:=9) (z:=(-19065)) (w:=13836) p49823x2_3 p49823x3_4
private theorem p49823x0_4 : Sum (page 49823) 0 105 (-1634) := join (a:=0) (n:=64) (m:=41) (z:=3595) (w:=(-5229)) p49823x0_2 p49823x2_4
private theorem r49823 : Mixed 49823 49824 := rect_one (certify (K:=186) (blocks:=105) (s:=519) (t:=(-1634)) (by decide +kernel) s49823x0_1 p49823x0_4 (by decide +kernel))
private theorem g49823 : Mixed 49824 49831 := from_sparse (skip_interval (n:=7) (w:=0x81a04018083220) (by decide +kernel))
private theorem s49831x0_1 : Sum (candidate 49831) 1 186 540 := checked (by decide +kernel)
private theorem p49831x0_1 : Sum (page 49831) 0 32 18496 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49831x1_2 : Sum (page 49831) 32 32 (-14900) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49831x0_2 : Sum (page 49831) 0 64 3596 := join (a:=0) (n:=32) (m:=32) (z:=18496) (w:=(-14900)) p49831x0_1 p49831x1_2
private theorem p49831x2_3 : Sum (page 49831) 64 32 (-19089) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49831x3_4 : Sum (page 49831) 96 9 13838 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49831x2_4 : Sum (page 49831) 64 41 (-5251) := join (a:=64) (n:=32) (m:=9) (z:=(-19089)) (w:=13838) p49831x2_3 p49831x3_4
private theorem p49831x0_4 : Sum (page 49831) 0 105 (-1655) := join (a:=0) (n:=64) (m:=41) (z:=3596) (w:=(-5251)) p49831x0_2 p49831x2_4
private theorem r49831 : Mixed 49831 49832 := rect_one (certify (K:=186) (blocks:=105) (s:=540) (t:=(-1655)) (by decide +kernel) s49831x0_1 p49831x0_4 (by decide +kernel))
private theorem g49831 : Mixed 49832 49843 := from_sparse (skip_interval (n:=11) (w:=0x81610018082604028081208) (by decide +kernel))
private theorem s49843x0_1 : Sum (candidate 49843) 1 186 553 := checked (by decide +kernel)
private theorem p49843x0_1 : Sum (page 49843) 0 32 18460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49843x1_2 : Sum (page 49843) 32 32 (-14899) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49843x0_2 : Sum (page 49843) 0 64 3561 := join (a:=0) (n:=32) (m:=32) (z:=18460) (w:=(-14899)) p49843x0_1 p49843x1_2
private theorem p49843x2_3 : Sum (page 49843) 64 32 (-19034) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49843x3_4 : Sum (page 49843) 96 9 13805 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49843x2_4 : Sum (page 49843) 64 41 (-5229) := join (a:=64) (n:=32) (m:=9) (z:=(-19034)) (w:=13805) p49843x2_3 p49843x3_4
private theorem p49843x0_4 : Sum (page 49843) 0 105 (-1668) := join (a:=0) (n:=64) (m:=41) (z:=3561) (w:=(-5229)) p49843x0_2 p49843x2_4
private theorem r49843 : Mixed 49843 49844 := rect_one (certify (K:=186) (blocks:=105) (s:=553) (t:=(-1668)) (by decide +kernel) s49843x0_1 p49843x0_4 (by decide +kernel))
private theorem g49843 : Mixed 49844 49853 := from_sparse (skip_interval (n:=9) (w:=0x4048089e08038080604) (by decide +kernel))
private theorem s49853x0_1 : Sum (candidate 49853) 1 186 577 := checked (by decide +kernel)
private theorem p49853x0_1 : Sum (page 49853) 0 32 18449 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49853x1_2 : Sum (page 49853) 32 32 (-14877) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49853x0_2 : Sum (page 49853) 0 64 3572 := join (a:=0) (n:=32) (m:=32) (z:=18449) (w:=(-14877)) p49853x0_1 p49853x1_2
private theorem p49853x2_3 : Sum (page 49853) 64 32 (-19049) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49853x3_4 : Sum (page 49853) 96 9 13785 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49853x2_4 : Sum (page 49853) 64 41 (-5264) := join (a:=64) (n:=32) (m:=9) (z:=(-19049)) (w:=13785) p49853x2_3 p49853x3_4
private theorem p49853x0_4 : Sum (page 49853) 0 105 (-1692) := join (a:=0) (n:=64) (m:=41) (z:=3572) (w:=(-5264)) p49853x0_2 p49853x2_4
private theorem r49853 : Mixed 49853 49854 := rect_one (certify (K:=186) (blocks:=105) (s:=577) (t:=(-1692)) (by decide +kernel) s49853x0_1 p49853x0_4 (by decide +kernel))
private theorem g49853 : Mixed 49854 49871 := from_sparse (skip_interval (n:=17) (w:=0x20d8105e02028200602038109202019000a02) (by decide +kernel))
private theorem s49871x0_1 : Sum (candidate 49871) 1 186 501 := checked (by decide +kernel)
private theorem p49871x0_1 : Sum (page 49871) 0 32 18481 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49871x1_2 : Sum (page 49871) 32 32 (-14916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49871x0_2 : Sum (page 49871) 0 64 3565 := join (a:=0) (n:=32) (m:=32) (z:=18481) (w:=(-14916)) p49871x0_1 p49871x1_2
private theorem p49871x2_3 : Sum (page 49871) 64 32 (-18977) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49871x3_4 : Sum (page 49871) 96 9 13796 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49871x2_4 : Sum (page 49871) 64 41 (-5181) := join (a:=64) (n:=32) (m:=9) (z:=(-18977)) (w:=13796) p49871x2_3 p49871x3_4
private theorem p49871x0_4 : Sum (page 49871) 0 105 (-1616) := join (a:=0) (n:=64) (m:=41) (z:=3565) (w:=(-5181)) p49871x0_2 p49871x2_4
private theorem r49871 : Mixed 49871 49872 := rect_one (certify (K:=186) (blocks:=105) (s:=501) (t:=(-1616)) (by decide +kernel) s49871x0_1 p49871x0_4 (by decide +kernel))
private theorem g49871 : Mixed 49872 49877 := from_sparse (skip_interval (n:=5) (w:=0x4018086a10) (by decide +kernel))
private theorem s49877x0_1 : Sum (candidate 49877) 1 186 540 := checked (by decide +kernel)
private theorem p49877x0_1 : Sum (page 49877) 0 32 18463 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49877x1_2 : Sum (page 49877) 32 32 (-14934) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49877x0_2 : Sum (page 49877) 0 64 3529 := join (a:=0) (n:=32) (m:=32) (z:=18463) (w:=(-14934)) p49877x0_1 p49877x1_2
private theorem p49877x2_3 : Sum (page 49877) 64 32 (-18979) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49877x3_4 : Sum (page 49877) 96 9 13795 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49877x2_4 : Sum (page 49877) 64 41 (-5184) := join (a:=64) (n:=32) (m:=9) (z:=(-18979)) (w:=13795) p49877x2_3 p49877x3_4
private theorem p49877x0_4 : Sum (page 49877) 0 105 (-1655) := join (a:=0) (n:=64) (m:=41) (z:=3529) (w:=(-5184)) p49877x0_2 p49877x2_4
private theorem r49877 : Mixed 49877 49878 := rect_one (certify (K:=186) (blocks:=105) (s:=540) (t:=(-1655)) (by decide +kernel) s49877x0_1 p49877x0_4 (by decide +kernel))
private theorem g49877 : Mixed 49878 49891 := from_sparse (skip_interval (n:=13) (w:=0x203880120202810a602018203e02) (by decide +kernel))
private theorem s49891x0_1 : Sum (candidate 49891) 1 186 481 := checked (by decide +kernel)
private theorem p49891x0_1 : Sum (page 49891) 0 32 18427 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49891x1_2 : Sum (page 49891) 32 32 (-14829) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49891x0_2 : Sum (page 49891) 0 64 3598 := join (a:=0) (n:=32) (m:=32) (z:=18427) (w:=(-14829)) p49891x0_1 p49891x1_2
private theorem p49891x2_3 : Sum (page 49891) 64 32 (-18955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49891x3_4 : Sum (page 49891) 96 9 13761 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49891x2_4 : Sum (page 49891) 64 41 (-5194) := join (a:=64) (n:=32) (m:=9) (z:=(-18955)) (w:=13761) p49891x2_3 p49891x3_4
private theorem p49891x0_4 : Sum (page 49891) 0 105 (-1596) := join (a:=0) (n:=64) (m:=41) (z:=3598) (w:=(-5194)) p49891x0_2 p49891x2_4
private theorem r49891 : Mixed 49891 49892 := rect_one (certify (K:=186) (blocks:=105) (s:=481) (t:=(-1596)) (by decide +kernel) s49891x0_1 p49891x0_4 (by decide +kernel))
private theorem g49891 : Mixed 49892 49919 := from_sparse (skip_interval (n:=27) (w:=0x80604028082608018083a04058081210038091604018085208028080604) (by decide +kernel))
private theorem s49919x0_1 : Sum (candidate 49919) 1 186 492 := checked (by decide +kernel)
private theorem p49919x0_1 : Sum (page 49919) 0 32 18433 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49919x1_2 : Sum (page 49919) 32 32 (-14857) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49919x0_2 : Sum (page 49919) 0 64 3576 := join (a:=0) (n:=32) (m:=32) (z:=18433) (w:=(-14857)) p49919x0_1 p49919x1_2
private theorem p49919x2_3 : Sum (page 49919) 64 32 (-18924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49919x3_4 : Sum (page 49919) 96 9 13741 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49919x2_4 : Sum (page 49919) 64 41 (-5183) := join (a:=64) (n:=32) (m:=9) (z:=(-18924)) (w:=13741) p49919x2_3 p49919x3_4
private theorem p49919x0_4 : Sum (page 49919) 0 105 (-1607) := join (a:=0) (n:=64) (m:=41) (z:=3576) (w:=(-5183)) p49919x0_2 p49919x2_4
private theorem r49919 : Mixed 49919 49920 := rect_one (certify (K:=186) (blocks:=105) (s:=492) (t:=(-1607)) (by decide +kernel) s49919x0_1 p49919x0_4 (by decide +kernel))
private theorem g49919 : Mixed 49920 49921 := from_sparse (skip_interval (n:=1) (w:=0xc3) (by decide +kernel))
private theorem s49921x0_1 : Sum (candidate 49921) 1 186 508 := checked (by decide +kernel)
private theorem p49921x0_1 : Sum (page 49921) 0 32 18451 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49921x1_2 : Sum (page 49921) 32 32 (-14882) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49921x0_2 : Sum (page 49921) 0 64 3569 := join (a:=0) (n:=32) (m:=32) (z:=18451) (w:=(-14882)) p49921x0_1 p49921x1_2
private theorem p49921x2_3 : Sum (page 49921) 64 32 (-18934) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49921x3_4 : Sum (page 49921) 96 9 13742 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49921x2_4 : Sum (page 49921) 64 41 (-5192) := join (a:=64) (n:=32) (m:=9) (z:=(-18934)) (w:=13742) p49921x2_3 p49921x3_4
private theorem p49921x0_4 : Sum (page 49921) 0 105 (-1623) := join (a:=0) (n:=64) (m:=41) (z:=3569) (w:=(-5192)) p49921x0_2 p49921x2_4
private theorem r49921 : Mixed 49921 49922 := rect_one (certify (K:=186) (blocks:=105) (s:=508) (t:=(-1623)) (by decide +kernel) s49921x0_1 p49921x0_4 (by decide +kernel))
private theorem g49921 : Mixed 49922 49927 := from_sparse (skip_interval (n:=5) (w:=0x20c8103602) (by decide +kernel))
private theorem s49927x0_1 : Sum (candidate 49927) 1 186 482 := checked (by decide +kernel)
private theorem p49927x0_1 : Sum (page 49927) 0 32 18428 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49927x1_2 : Sum (page 49927) 32 32 (-14812) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49927x0_2 : Sum (page 49927) 0 64 3616 := join (a:=0) (n:=32) (m:=32) (z:=18428) (w:=(-14812)) p49927x0_1 p49927x1_2
private theorem p49927x2_3 : Sum (page 49927) 64 32 (-18964) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49927x3_4 : Sum (page 49927) 96 9 13751 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49927x2_4 : Sum (page 49927) 64 41 (-5213) := join (a:=64) (n:=32) (m:=9) (z:=(-18964)) (w:=13751) p49927x2_3 p49927x3_4
private theorem p49927x0_4 : Sum (page 49927) 0 105 (-1597) := join (a:=0) (n:=64) (m:=41) (z:=3616) (w:=(-5213)) p49927x0_2 p49927x2_4
private theorem r49927 : Mixed 49927 49928 := rect_one (certify (K:=186) (blocks:=105) (s:=482) (t:=(-1597)) (by decide +kernel) s49927x0_1 p49927x0_4 (by decide +kernel))
private theorem g49927 : Mixed 49928 49937 := from_sparse (skip_interval (n:=9) (w:=0x10018081a04188080608) (by decide +kernel))
private theorem s49937x0_1 : Sum (candidate 49937) 1 186 519 := checked (by decide +kernel)
private theorem p49937x0_1 : Sum (page 49937) 0 32 18384 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49937x1_2 : Sum (page 49937) 32 32 (-14840) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49937x0_2 : Sum (page 49937) 0 64 3544 := join (a:=0) (n:=32) (m:=32) (z:=18384) (w:=(-14840)) p49937x0_1 p49937x1_2
private theorem p49937x2_3 : Sum (page 49937) 64 32 (-18928) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49937x3_4 : Sum (page 49937) 96 9 13750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49937x2_4 : Sum (page 49937) 64 41 (-5178) := join (a:=64) (n:=32) (m:=9) (z:=(-18928)) (w:=13750) p49937x2_3 p49937x3_4
private theorem p49937x0_4 : Sum (page 49937) 0 105 (-1634) := join (a:=0) (n:=64) (m:=41) (z:=3544) (w:=(-5178)) p49937x0_2 p49937x2_4
private theorem r49937 : Mixed 49937 49938 := rect_one (certify (K:=186) (blocks:=105) (s:=519) (t:=(-1634)) (by decide +kernel) s49937x0_1 p49937x0_4 (by decide +kernel))
private theorem g49937 : Mixed 49938 49939 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s49939x0_1 : Sum (candidate 49939) 1 186 497 := checked (by decide +kernel)
private theorem p49939x0_1 : Sum (page 49939) 0 32 18388 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49939x1_2 : Sum (page 49939) 32 32 (-14842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49939x0_2 : Sum (page 49939) 0 64 3546 := join (a:=0) (n:=32) (m:=32) (z:=18388) (w:=(-14842)) p49939x0_1 p49939x1_2
private theorem p49939x2_3 : Sum (page 49939) 64 32 (-18910) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49939x3_4 : Sum (page 49939) 96 9 13752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49939x2_4 : Sum (page 49939) 64 41 (-5158) := join (a:=64) (n:=32) (m:=9) (z:=(-18910)) (w:=13752) p49939x2_3 p49939x3_4
private theorem p49939x0_4 : Sum (page 49939) 0 105 (-1612) := join (a:=0) (n:=64) (m:=41) (z:=3546) (w:=(-5158)) p49939x0_2 p49939x2_4
private theorem r49939 : Mixed 49939 49940 := rect_one (certify (K:=186) (blocks:=105) (s:=497) (t:=(-1612)) (by decide +kernel) s49939x0_1 p49939x0_4 (by decide +kernel))
private theorem g49939 : Mixed 49940 49943 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s49943x0_1 : Sum (candidate 49943) 1 186 503 := checked (by decide +kernel)
private theorem p49943x0_1 : Sum (page 49943) 0 32 18410 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49943x1_2 : Sum (page 49943) 32 32 (-14851) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49943x0_2 : Sum (page 49943) 0 64 3559 := join (a:=0) (n:=32) (m:=32) (z:=18410) (w:=(-14851)) p49943x0_1 p49943x1_2
private theorem p49943x2_3 : Sum (page 49943) 64 32 (-18931) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49943x3_4 : Sum (page 49943) 96 9 13754 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49943x2_4 : Sum (page 49943) 64 41 (-5177) := join (a:=64) (n:=32) (m:=9) (z:=(-18931)) (w:=13754) p49943x2_3 p49943x3_4
private theorem p49943x0_4 : Sum (page 49943) 0 105 (-1618) := join (a:=0) (n:=64) (m:=41) (z:=3559) (w:=(-5177)) p49943x0_2 p49943x2_4
private theorem r49943 : Mixed 49943 49944 := rect_one (certify (K:=186) (blocks:=105) (s:=503) (t:=(-1618)) (by decide +kernel) s49943x0_1 p49943x0_4 (by decide +kernel))
private theorem g49943 : Mixed 49944 49957 := from_sparse (skip_interval (n:=13) (w:=0x4028080620058098e04018080a08) (by decide +kernel))
private theorem s49957x0_1 : Sum (candidate 49957) 1 186 507 := checked (by decide +kernel)
private theorem p49957x0_1 : Sum (page 49957) 0 32 18488 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49957x1_2 : Sum (page 49957) 32 32 (-14920) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49957x0_2 : Sum (page 49957) 0 64 3568 := join (a:=0) (n:=32) (m:=32) (z:=18488) (w:=(-14920)) p49957x0_1 p49957x1_2
private theorem p49957x2_3 : Sum (page 49957) 64 32 (-18929) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49957x3_4 : Sum (page 49957) 96 9 13739 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49957x2_4 : Sum (page 49957) 64 41 (-5190) := join (a:=64) (n:=32) (m:=9) (z:=(-18929)) (w:=13739) p49957x2_3 p49957x3_4
private theorem p49957x0_4 : Sum (page 49957) 0 105 (-1622) := join (a:=0) (n:=64) (m:=41) (z:=3568) (w:=(-5190)) p49957x0_2 p49957x2_4
private theorem r49957 : Mixed 49957 49958 := rect_one (certify (K:=186) (blocks:=105) (s:=507) (t:=(-1622)) (by decide +kernel) s49957x0_1 p49957x0_4 (by decide +kernel))
private theorem g49957 : Mixed 49958 49991 := from_sparse (skip_interval (n:=33) (w:=0x2018100e020290006024b8102e02288203202038100602358403a02018102202178201202) (by decide +kernel))
private theorem s49991x0_1 : Sum (candidate 49991) 1 186 449 := checked (by decide +kernel)
private theorem p49991x0_1 : Sum (page 49991) 0 32 18428 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49991x1_2 : Sum (page 49991) 32 32 (-14842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49991x0_2 : Sum (page 49991) 0 64 3586 := join (a:=0) (n:=32) (m:=32) (z:=18428) (w:=(-14842)) p49991x0_1 p49991x1_2
private theorem p49991x2_3 : Sum (page 49991) 64 32 (-18892) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49991x3_4 : Sum (page 49991) 96 9 13742 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49991x2_4 : Sum (page 49991) 64 41 (-5150) := join (a:=64) (n:=32) (m:=9) (z:=(-18892)) (w:=13742) p49991x2_3 p49991x3_4
private theorem p49991x0_4 : Sum (page 49991) 0 105 (-1564) := join (a:=0) (n:=64) (m:=41) (z:=3586) (w:=(-5150)) p49991x0_2 p49991x2_4
private theorem r49991 : Mixed 49991 49992 := rect_one (certify (K:=186) (blocks:=105) (s:=449) (t:=(-1564)) (by decide +kernel) s49991x0_1 p49991x0_4 (by decide +kernel))
private theorem g49991 : Mixed 49992 49993 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s49993x0_1 : Sum (candidate 49993) 1 186 444 := checked (by decide +kernel)
private theorem p49993x0_1 : Sum (page 49993) 0 32 18407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49993x1_2 : Sum (page 49993) 32 32 (-14819) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49993x0_2 : Sum (page 49993) 0 64 3588 := join (a:=0) (n:=32) (m:=32) (z:=18407) (w:=(-14819)) p49993x0_1 p49993x1_2
private theorem p49993x2_3 : Sum (page 49993) 64 32 (-18893) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49993x3_4 : Sum (page 49993) 96 9 13746 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49993x2_4 : Sum (page 49993) 64 41 (-5147) := join (a:=64) (n:=32) (m:=9) (z:=(-18893)) (w:=13746) p49993x2_3 p49993x3_4
private theorem p49993x0_4 : Sum (page 49993) 0 105 (-1559) := join (a:=0) (n:=64) (m:=41) (z:=3588) (w:=(-5147)) p49993x0_2 p49993x2_4
private theorem r49993 : Mixed 49993 49994 := rect_one (certify (K:=186) (blocks:=105) (s:=444) (t:=(-1559)) (by decide +kernel) s49993x0_1 p49993x0_4 (by decide +kernel))
private theorem g49993 : Mixed 49994 49999 := from_sparse (skip_interval (n:=5) (w:=0x2568101202) (by decide +kernel))
private theorem s49999x0_1 : Sum (candidate 49999) 1 186 446 := checked (by decide +kernel)
private theorem p49999x0_1 : Sum (page 49999) 0 32 18416 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49999x1_2 : Sum (page 49999) 32 32 (-14848) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49999x0_2 : Sum (page 49999) 0 64 3568 := join (a:=0) (n:=32) (m:=32) (z:=18416) (w:=(-14848)) p49999x0_1 p49999x1_2
private theorem p49999x2_3 : Sum (page 49999) 64 32 (-18883) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49999x3_4 : Sum (page 49999) 96 9 13754 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49999x2_4 : Sum (page 49999) 64 41 (-5129) := join (a:=64) (n:=32) (m:=9) (z:=(-18883)) (w:=13754) p49999x2_3 p49999x3_4
private theorem p49999x0_4 : Sum (page 49999) 0 105 (-1561) := join (a:=0) (n:=64) (m:=41) (z:=3568) (w:=(-5129)) p49999x0_2 p49999x2_4
private theorem r49999 : Mixed 49999 50000 := rect_one (certify (K:=186) (blocks:=105) (s:=446) (t:=(-1561)) (by decide +kernel) s49999x0_1 p49999x0_4 (by decide +kernel))
private theorem g49999 : Mixed 50000 50021 := from_sparse (skip_interval (n:=21) (w:=0x4018081620028081204068085608018080a040f8080610) (by decide +kernel))
private theorem s50021x0_1 : Sum (candidate 50021) 1 185 439 := checked (by decide +kernel)
private theorem p50021x0_1 : Sum (page 50021) 0 32 18429 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50021x1_2 : Sum (page 50021) 32 32 (-14843) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50021x0_2 : Sum (page 50021) 0 64 3586 := join (a:=0) (n:=32) (m:=32) (z:=18429) (w:=(-14843)) p50021x0_1 p50021x1_2
private theorem p50021x2_3 : Sum (page 50021) 64 32 (-18916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50021x3_4 : Sum (page 50021) 96 9 13782 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50021x2_4 : Sum (page 50021) 64 41 (-5134) := join (a:=64) (n:=32) (m:=9) (z:=(-18916)) (w:=13782) p50021x2_3 p50021x3_4
private theorem p50021x0_4 : Sum (page 50021) 0 105 (-1548) := join (a:=0) (n:=64) (m:=41) (z:=3586) (w:=(-5134)) p50021x0_2 p50021x2_4
private theorem r50021 : Mixed 50021 50022 := rect_one (certify (K:=185) (blocks:=105) (s:=439) (t:=(-1548)) (by decide +kernel) s50021x0_1 p50021x0_4 (by decide +kernel))
private theorem g50021 : Mixed 50022 50023 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s50023x0_1 : Sum (candidate 50023) 1 185 439 := checked (by decide +kernel)
private theorem p50023x0_1 : Sum (page 50023) 0 32 18403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50023x1_2 : Sum (page 50023) 32 32 (-14816) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50023x0_2 : Sum (page 50023) 0 64 3587 := join (a:=0) (n:=32) (m:=32) (z:=18403) (w:=(-14816)) p50023x0_1 p50023x1_2
private theorem p50023x2_3 : Sum (page 50023) 64 32 (-18922) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50023x3_4 : Sum (page 50023) 96 9 13787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50023x2_4 : Sum (page 50023) 64 41 (-5135) := join (a:=64) (n:=32) (m:=9) (z:=(-18922)) (w:=13787) p50023x2_3 p50023x3_4
private theorem p50023x0_4 : Sum (page 50023) 0 105 (-1548) := join (a:=0) (n:=64) (m:=41) (z:=3587) (w:=(-5135)) p50023x0_2 p50023x2_4
private theorem r50023 : Mixed 50023 50024 := rect_one (certify (K:=185) (blocks:=105) (s:=439) (t:=(-1548)) (by decide +kernel) s50023x0_1 p50023x0_4 (by decide +kernel))
private theorem g50023 : Mixed 50024 50033 := from_sparse (skip_interval (n:=9) (w:=0x100d8086204098080608) (by decide +kernel))
private theorem s50033x0_1 : Sum (candidate 50033) 1 185 466 := checked (by decide +kernel)
private theorem p50033x0_1 : Sum (page 50033) 0 32 18402 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50033x1_2 : Sum (page 50033) 32 32 (-14779) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50033x0_2 : Sum (page 50033) 0 64 3623 := join (a:=0) (n:=32) (m:=32) (z:=18402) (w:=(-14779)) p50033x0_1 p50033x1_2
private theorem p50033x2_3 : Sum (page 50033) 64 32 (-18974) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50033x3_4 : Sum (page 50033) 96 9 13776 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50033x2_4 : Sum (page 50033) 64 41 (-5198) := join (a:=64) (n:=32) (m:=9) (z:=(-18974)) (w:=13776) p50033x2_3 p50033x3_4
private theorem p50033x0_4 : Sum (page 50033) 0 105 (-1575) := join (a:=0) (n:=64) (m:=41) (z:=3623) (w:=(-5198)) p50033x0_2 p50033x2_4
private theorem r50033 : Mixed 50033 50034 := rect_one (certify (K:=185) (blocks:=105) (s:=466) (t:=(-1575)) (by decide +kernel) s50033x0_1 p50033x0_4 (by decide +kernel))
private theorem g50033 : Mixed 50034 50047 := from_sparse (skip_interval (n:=13) (w:=0x2028100602518201602018100a02) (by decide +kernel))
private theorem s50047x0_1 : Sum (candidate 50047) 1 185 474 := checked (by decide +kernel)
private theorem p50047x0_1 : Sum (page 50047) 0 32 18460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50047x1_2 : Sum (page 50047) 32 32 (-14840) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50047x0_2 : Sum (page 50047) 0 64 3620 := join (a:=0) (n:=32) (m:=32) (z:=18460) (w:=(-14840)) p50047x0_1 p50047x1_2
private theorem p50047x2_3 : Sum (page 50047) 64 32 (-18966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50047x3_4 : Sum (page 50047) 96 9 13763 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50047x2_4 : Sum (page 50047) 64 41 (-5203) := join (a:=64) (n:=32) (m:=9) (z:=(-18966)) (w:=13763) p50047x2_3 p50047x3_4
private theorem p50047x0_4 : Sum (page 50047) 0 105 (-1583) := join (a:=0) (n:=64) (m:=41) (z:=3620) (w:=(-5203)) p50047x0_2 p50047x2_4
private theorem r50047 : Mixed 50047 50048 := rect_one (certify (K:=185) (blocks:=105) (s:=474) (t:=(-1583)) (by decide +kernel) s50047x0_1 p50047x0_4 (by decide +kernel))
private theorem g50047 : Mixed 50048 50051 := from_sparse (skip_interval (n:=3) (w:=0x81280) (by decide +kernel))
private theorem s50051x0_1 : Sum (candidate 50051) 1 185 486 := checked (by decide +kernel)
private theorem p50051x0_1 : Sum (page 50051) 0 32 18446 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50051x1_2 : Sum (page 50051) 32 32 (-14867) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50051x0_2 : Sum (page 50051) 0 64 3579 := join (a:=0) (n:=32) (m:=32) (z:=18446) (w:=(-14867)) p50051x0_1 p50051x1_2
private theorem p50051x2_3 : Sum (page 50051) 64 32 (-18937) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50051x3_4 : Sum (page 50051) 96 9 13763 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50051x2_4 : Sum (page 50051) 64 41 (-5174) := join (a:=64) (n:=32) (m:=9) (z:=(-18937)) (w:=13763) p50051x2_3 p50051x3_4
private theorem p50051x0_4 : Sum (page 50051) 0 105 (-1595) := join (a:=0) (n:=64) (m:=41) (z:=3579) (w:=(-5174)) p50051x0_2 p50051x2_4
private theorem r50051 : Mixed 50051 50052 := rect_one (certify (K:=185) (blocks:=105) (s:=486) (t:=(-1595)) (by decide +kernel) s50051x0_1 p50051x0_4 (by decide +kernel))
private theorem g50051 : Mixed 50052 50053 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s50053x0_1 : Sum (candidate 50053) 1 185 527 := checked (by decide +kernel)
private theorem p50053x0_1 : Sum (page 50053) 0 32 18426 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50053x1_2 : Sum (page 50053) 32 32 (-14884) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50053x0_2 : Sum (page 50053) 0 64 3542 := join (a:=0) (n:=32) (m:=32) (z:=18426) (w:=(-14884)) p50053x0_1 p50053x1_2
private theorem p50053x2_3 : Sum (page 50053) 64 32 (-18937) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50053x3_4 : Sum (page 50053) 96 9 13759 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50053x2_4 : Sum (page 50053) 64 41 (-5178) := join (a:=64) (n:=32) (m:=9) (z:=(-18937)) (w:=13759) p50053x2_3 p50053x3_4
private theorem p50053x0_4 : Sum (page 50053) 0 105 (-1636) := join (a:=0) (n:=64) (m:=41) (z:=3542) (w:=(-5178)) p50053x0_2 p50053x2_4
private theorem r50053 : Mixed 50053 50054 := rect_one (certify (K:=185) (blocks:=105) (s:=527) (t:=(-1636)) (by decide +kernel) s50053x0_1 p50053x0_4 (by decide +kernel))
private theorem g50053 : Mixed 50054 50069 := from_sparse (skip_interval (n:=15) (w:=0x101202028401a0201810e202038200602) (by decide +kernel))
private theorem s50069x0_1 : Sum (candidate 50069) 1 185 533 := checked (by decide +kernel)
private theorem p50069x0_1 : Sum (page 50069) 0 32 18348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50069x1_2 : Sum (page 50069) 32 32 (-14842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50069x0_2 : Sum (page 50069) 0 64 3506 := join (a:=0) (n:=32) (m:=32) (z:=18348) (w:=(-14842)) p50069x0_1 p50069x1_2
private theorem p50069x2_3 : Sum (page 50069) 64 32 (-18900) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50069x3_4 : Sum (page 50069) 96 9 13752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50069x2_4 : Sum (page 50069) 64 41 (-5148) := join (a:=64) (n:=32) (m:=9) (z:=(-18900)) (w:=13752) p50069x2_3 p50069x3_4
private theorem p50069x0_4 : Sum (page 50069) 0 105 (-1642) := join (a:=0) (n:=64) (m:=41) (z:=3506) (w:=(-5148)) p50069x0_2 p50069x2_4
private theorem r50069 : Mixed 50069 50070 := rect_one (certify (K:=185) (blocks:=105) (s:=533) (t:=(-1642)) (by decide +kernel) s50069x0_1 p50069x0_4 (by decide +kernel))
private theorem g50069 : Mixed 50070 50077 := from_sparse (skip_interval (n:=7) (w:=0x103202018200e02) (by decide +kernel))
private theorem s50077x0_1 : Sum (candidate 50077) 1 185 473 := checked (by decide +kernel)
private theorem p50077x0_1 : Sum (page 50077) 0 32 18365 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50077x1_2 : Sum (page 50077) 32 32 (-14813) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50077x0_2 : Sum (page 50077) 0 64 3552 := join (a:=0) (n:=32) (m:=32) (z:=18365) (w:=(-14813)) p50077x0_1 p50077x1_2
private theorem p50077x2_3 : Sum (page 50077) 64 32 (-18878) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50077x3_4 : Sum (page 50077) 96 9 13744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50077x2_4 : Sum (page 50077) 64 41 (-5134) := join (a:=64) (n:=32) (m:=9) (z:=(-18878)) (w:=13744) p50077x2_3 p50077x3_4
private theorem p50077x0_4 : Sum (page 50077) 0 105 (-1582) := join (a:=0) (n:=64) (m:=41) (z:=3552) (w:=(-5134)) p50077x0_2 p50077x2_4
private theorem r50077 : Mixed 50077 50078 := rect_one (certify (K:=185) (blocks:=105) (s:=473) (t:=(-1582)) (by decide +kernel) s50077x0_1 p50077x0_4 (by decide +kernel))
private theorem g50077 : Mixed 50078 50087 := from_sparse (skip_interval (n:=9) (w:=0x20d81016021e8800602) (by decide +kernel))
private theorem s50087x0_1 : Sum (candidate 50087) 1 185 476 := checked (by decide +kernel)
private theorem p50087x0_1 : Sum (page 50087) 0 32 18400 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50087x1_2 : Sum (page 50087) 32 32 (-14849) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50087x0_2 : Sum (page 50087) 0 64 3551 := join (a:=0) (n:=32) (m:=32) (z:=18400) (w:=(-14849)) p50087x0_1 p50087x1_2
private theorem p50087x2_3 : Sum (page 50087) 64 32 (-18883) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50087x3_4 : Sum (page 50087) 96 9 13747 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50087x2_4 : Sum (page 50087) 64 41 (-5136) := join (a:=64) (n:=32) (m:=9) (z:=(-18883)) (w:=13747) p50087x2_3 p50087x3_4
private theorem p50087x0_4 : Sum (page 50087) 0 105 (-1585) := join (a:=0) (n:=64) (m:=41) (z:=3551) (w:=(-5136)) p50087x0_2 p50087x2_4
private theorem r50087 : Mixed 50087 50088 := rect_one (certify (K:=185) (blocks:=105) (s:=476) (t:=(-1585)) (by decide +kernel) s50087x0_1 p50087x0_4 (by decide +kernel))
private theorem g50087 : Mixed 50088 50093 := from_sparse (skip_interval (n:=5) (w:=0x4018081a08) (by decide +kernel))
private theorem s50093x0_1 : Sum (candidate 50093) 1 185 496 := checked (by decide +kernel)
private theorem p50093x0_1 : Sum (page 50093) 0 32 18348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50093x1_2 : Sum (page 50093) 32 32 (-14788) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50093x0_2 : Sum (page 50093) 0 64 3560 := join (a:=0) (n:=32) (m:=32) (z:=18348) (w:=(-14788)) p50093x0_1 p50093x1_2
private theorem p50093x2_3 : Sum (page 50093) 64 32 (-18901) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50093x3_4 : Sum (page 50093) 96 9 13736 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50093x2_4 : Sum (page 50093) 64 41 (-5165) := join (a:=64) (n:=32) (m:=9) (z:=(-18901)) (w:=13736) p50093x2_3 p50093x3_4
private theorem p50093x0_4 : Sum (page 50093) 0 105 (-1605) := join (a:=0) (n:=64) (m:=41) (z:=3560) (w:=(-5165)) p50093x0_2 p50093x2_4
private theorem r50093 : Mixed 50093 50094 := rect_one (certify (K:=185) (blocks:=105) (s:=496) (t:=(-1605)) (by decide +kernel) s50093x0_1 p50093x0_4 (by decide +kernel))
private theorem g50093 : Mixed 50094 50101 := from_sparse (skip_interval (n:=7) (w:=0x100e02018400a02) (by decide +kernel))
private theorem s50101x0_1 : Sum (candidate 50101) 1 185 520 := checked (by decide +kernel)
private theorem p50101x0_1 : Sum (page 50101) 0 32 18393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50101x1_2 : Sum (page 50101) 32 32 (-14842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50101x0_2 : Sum (page 50101) 0 64 3551 := join (a:=0) (n:=32) (m:=32) (z:=18393) (w:=(-14842)) p50101x0_1 p50101x1_2
private theorem p50101x2_3 : Sum (page 50101) 64 32 (-18905) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50101x3_4 : Sum (page 50101) 96 9 13725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50101x2_4 : Sum (page 50101) 64 41 (-5180) := join (a:=64) (n:=32) (m:=9) (z:=(-18905)) (w:=13725) p50101x2_3 p50101x3_4
private theorem p50101x0_4 : Sum (page 50101) 0 105 (-1629) := join (a:=0) (n:=64) (m:=41) (z:=3551) (w:=(-5180)) p50101x0_2 p50101x2_4
private theorem r50101 : Mixed 50101 50102 := rect_one (certify (K:=185) (blocks:=105) (s:=520) (t:=(-1629)) (by decide +kernel) s50101x0_1 p50101x0_4 (by decide +kernel))
private theorem g50101 : Mixed 50102 50111 := from_sparse (skip_interval (n:=9) (w:=0x201810b202028201202) (by decide +kernel))
private theorem s50111x0_1 : Sum (candidate 50111) 1 185 526 := checked (by decide +kernel)
private theorem p50111x0_1 : Sum (page 50111) 0 32 18348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50111x1_2 : Sum (page 50111) 32 32 (-14824) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50111x0_2 : Sum (page 50111) 0 64 3524 := join (a:=0) (n:=32) (m:=32) (z:=18348) (w:=(-14824)) p50111x0_1 p50111x1_2
private theorem p50111x2_3 : Sum (page 50111) 64 32 (-18884) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50111x3_4 : Sum (page 50111) 96 9 13725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50111x2_4 : Sum (page 50111) 64 41 (-5159) := join (a:=64) (n:=32) (m:=9) (z:=(-18884)) (w:=13725) p50111x2_3 p50111x3_4
private theorem p50111x0_4 : Sum (page 50111) 0 105 (-1635) := join (a:=0) (n:=64) (m:=41) (z:=3524) (w:=(-5159)) p50111x0_2 p50111x2_4
private theorem r50111 : Mixed 50111 50112 := rect_one (certify (K:=185) (blocks:=105) (s:=526) (t:=(-1635)) (by decide +kernel) s50111x0_1 p50111x0_4 (by decide +kernel))
private theorem g50111 : Mixed 50112 50119 := from_sparse (skip_interval (n:=7) (w:=0x82e04018080e40) (by decide +kernel))
private theorem s50119x0_1 : Sum (candidate 50119) 1 185 561 := checked (by decide +kernel)
private theorem p50119x0_1 : Sum (page 50119) 0 32 18325 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50119x1_2 : Sum (page 50119) 32 32 (-14847) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50119x0_2 : Sum (page 50119) 0 64 3478 := join (a:=0) (n:=32) (m:=32) (z:=18325) (w:=(-14847)) p50119x0_1 p50119x1_2
private theorem p50119x2_3 : Sum (page 50119) 64 32 (-18868) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50119x3_4 : Sum (page 50119) 96 9 13720 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50119x2_4 : Sum (page 50119) 64 41 (-5148) := join (a:=64) (n:=32) (m:=9) (z:=(-18868)) (w:=13720) p50119x2_3 p50119x3_4
private theorem p50119x0_4 : Sum (page 50119) 0 105 (-1670) := join (a:=0) (n:=64) (m:=41) (z:=3478) (w:=(-5148)) p50119x0_2 p50119x2_4
private theorem r50119 : Mixed 50119 50120 := rect_one (certify (K:=185) (blocks:=105) (s:=561) (t:=(-1670)) (by decide +kernel) s50119x0_1 p50119x0_4 (by decide +kernel))
private theorem g50119 : Mixed 50120 50123 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s50123x0_1 : Sum (candidate 50123) 1 185 534 := checked (by decide +kernel)
private theorem p50123x0_1 : Sum (page 50123) 0 32 18339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50123x1_2 : Sum (page 50123) 32 32 (-14837) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50123x0_2 : Sum (page 50123) 0 64 3502 := join (a:=0) (n:=32) (m:=32) (z:=18339) (w:=(-14837)) p50123x0_1 p50123x1_2
private theorem p50123x2_3 : Sum (page 50123) 64 32 (-18866) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50123x3_4 : Sum (page 50123) 96 9 13721 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50123x2_4 : Sum (page 50123) 64 41 (-5145) := join (a:=64) (n:=32) (m:=9) (z:=(-18866)) (w:=13721) p50123x2_3 p50123x3_4
private theorem p50123x0_4 : Sum (page 50123) 0 105 (-1643) := join (a:=0) (n:=64) (m:=41) (z:=3502) (w:=(-5145)) p50123x0_2 p50123x2_4
private theorem r50123 : Mixed 50123 50124 := rect_one (certify (K:=185) (blocks:=105) (s:=534) (t:=(-1643)) (by decide +kernel) s50123x0_1 p50123x0_4 (by decide +kernel))
private theorem g50123 : Mixed 50124 50129 := from_sparse (skip_interval (n:=5) (w:=0x1001808fa04) (by decide +kernel))
private theorem s50129x0_1 : Sum (candidate 50129) 1 185 501 := checked (by decide +kernel)
private theorem p50129x0_1 : Sum (page 50129) 0 32 18405 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50129x1_2 : Sum (page 50129) 32 32 (-14826) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50129x0_2 : Sum (page 50129) 0 64 3579 := join (a:=0) (n:=32) (m:=32) (z:=18405) (w:=(-14826)) p50129x0_1 p50129x1_2
private theorem p50129x2_3 : Sum (page 50129) 64 32 (-18895) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50129x3_4 : Sum (page 50129) 96 9 13706 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50129x2_4 : Sum (page 50129) 64 41 (-5189) := join (a:=64) (n:=32) (m:=9) (z:=(-18895)) (w:=13706) p50129x2_3 p50129x3_4
private theorem p50129x0_4 : Sum (page 50129) 0 105 (-1610) := join (a:=0) (n:=64) (m:=41) (z:=3579) (w:=(-5189)) p50129x0_2 p50129x2_4
private theorem r50129 : Mixed 50129 50130 := rect_one (certify (K:=185) (blocks:=105) (s:=501) (t:=(-1610)) (by decide +kernel) s50129x0_1 p50129x0_4 (by decide +kernel))
private theorem g50129 : Mixed 50130 50131 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem h0_1 : Mixed 49669 49670 := r49669
private theorem h1_2 : Mixed 49670 49681 := g49669
private theorem h2_3 : Mixed 49681 49682 := r49681
private theorem h1_3 : Mixed 49670 49682 := mixed_join (b:=49681) h1_2 h2_3
private theorem h0_3 : Mixed 49669 49682 := mixed_join (b:=49670) h0_1 h1_3
private theorem h3_4 : Mixed 49682 49697 := g49681
private theorem h4_5 : Mixed 49697 49698 := r49697
private theorem h5_6 : Mixed 49698 49711 := g49697
private theorem h4_6 : Mixed 49697 49711 := mixed_join (b:=49698) h4_5 h5_6
private theorem h3_6 : Mixed 49682 49711 := mixed_join (b:=49697) h3_4 h4_6
private theorem h0_6 : Mixed 49669 49711 := mixed_join (b:=49682) h0_3 h3_6
private theorem h6_7 : Mixed 49711 49712 := r49711
private theorem h7_8 : Mixed 49712 49727 := g49711
private theorem h8_9 : Mixed 49727 49728 := r49727
private theorem h7_9 : Mixed 49712 49728 := mixed_join (b:=49727) h7_8 h8_9
private theorem h6_9 : Mixed 49711 49728 := mixed_join (b:=49712) h6_7 h7_9
private theorem h9_10 : Mixed 49728 49729 := g49727
private theorem h10_11 : Mixed 49729 49730 := r49729
private theorem h11_12 : Mixed 49730 49739 := g49729
private theorem h10_12 : Mixed 49729 49739 := mixed_join (b:=49730) h10_11 h11_12
private theorem h9_12 : Mixed 49728 49739 := mixed_join (b:=49729) h9_10 h10_12
private theorem h6_12 : Mixed 49711 49739 := mixed_join (b:=49728) h6_9 h9_12
private theorem h0_12 : Mixed 49669 49739 := mixed_join (b:=49711) h0_6 h6_12
private theorem h12_13 : Mixed 49739 49740 := r49739
private theorem h13_14 : Mixed 49740 49741 := g49739
private theorem h14_15 : Mixed 49741 49742 := r49741
private theorem h13_15 : Mixed 49740 49742 := mixed_join (b:=49741) h13_14 h14_15
private theorem h12_15 : Mixed 49739 49742 := mixed_join (b:=49740) h12_13 h13_15
private theorem h15_16 : Mixed 49742 49747 := g49741
private theorem h16_17 : Mixed 49747 49748 := r49747
private theorem h17_18 : Mixed 49748 49757 := g49747
private theorem h16_18 : Mixed 49747 49757 := mixed_join (b:=49748) h16_17 h17_18
private theorem h15_18 : Mixed 49742 49757 := mixed_join (b:=49747) h15_16 h16_18
private theorem h12_18 : Mixed 49739 49757 := mixed_join (b:=49742) h12_15 h15_18
private theorem h18_19 : Mixed 49757 49758 := r49757
private theorem h19_20 : Mixed 49758 49783 := g49757
private theorem h20_21 : Mixed 49783 49784 := r49783
private theorem h19_21 : Mixed 49758 49784 := mixed_join (b:=49783) h19_20 h20_21
private theorem h18_21 : Mixed 49757 49784 := mixed_join (b:=49758) h18_19 h19_21
private theorem h21_22 : Mixed 49784 49787 := g49783
private theorem h22_23 : Mixed 49787 49788 := r49787
private theorem h23_24 : Mixed 49788 49789 := g49787
private theorem h22_24 : Mixed 49787 49789 := mixed_join (b:=49788) h22_23 h23_24
private theorem h21_24 : Mixed 49784 49789 := mixed_join (b:=49787) h21_22 h22_24
private theorem h18_24 : Mixed 49757 49789 := mixed_join (b:=49784) h18_21 h21_24
private theorem h12_24 : Mixed 49739 49789 := mixed_join (b:=49757) h12_18 h18_24
private theorem h0_24 : Mixed 49669 49789 := mixed_join (b:=49739) h0_12 h12_24
private theorem h24_25 : Mixed 49789 49790 := r49789
private theorem h25_26 : Mixed 49790 49801 := g49789
private theorem h26_27 : Mixed 49801 49802 := r49801
private theorem h25_27 : Mixed 49790 49802 := mixed_join (b:=49801) h25_26 h26_27
private theorem h24_27 : Mixed 49789 49802 := mixed_join (b:=49790) h24_25 h25_27
private theorem h27_28 : Mixed 49802 49807 := g49801
private theorem h28_29 : Mixed 49807 49808 := r49807
private theorem h29_30 : Mixed 49808 49811 := g49807
private theorem h28_30 : Mixed 49807 49811 := mixed_join (b:=49808) h28_29 h29_30
private theorem h27_30 : Mixed 49802 49811 := mixed_join (b:=49807) h27_28 h28_30
private theorem h24_30 : Mixed 49789 49811 := mixed_join (b:=49802) h24_27 h27_30
private theorem h30_31 : Mixed 49811 49812 := r49811
private theorem h31_32 : Mixed 49812 49823 := g49811
private theorem h32_33 : Mixed 49823 49824 := r49823
private theorem h31_33 : Mixed 49812 49824 := mixed_join (b:=49823) h31_32 h32_33
private theorem h30_33 : Mixed 49811 49824 := mixed_join (b:=49812) h30_31 h31_33
private theorem h33_34 : Mixed 49824 49831 := g49823
private theorem h34_35 : Mixed 49831 49832 := r49831
private theorem h35_36 : Mixed 49832 49843 := g49831
private theorem h34_36 : Mixed 49831 49843 := mixed_join (b:=49832) h34_35 h35_36
private theorem h33_36 : Mixed 49824 49843 := mixed_join (b:=49831) h33_34 h34_36
private theorem h30_36 : Mixed 49811 49843 := mixed_join (b:=49824) h30_33 h33_36
private theorem h24_36 : Mixed 49789 49843 := mixed_join (b:=49811) h24_30 h30_36
private theorem h36_37 : Mixed 49843 49844 := r49843
private theorem h37_38 : Mixed 49844 49853 := g49843
private theorem h38_39 : Mixed 49853 49854 := r49853
private theorem h37_39 : Mixed 49844 49854 := mixed_join (b:=49853) h37_38 h38_39
private theorem h36_39 : Mixed 49843 49854 := mixed_join (b:=49844) h36_37 h37_39
private theorem h39_40 : Mixed 49854 49871 := g49853
private theorem h40_41 : Mixed 49871 49872 := r49871
private theorem h41_42 : Mixed 49872 49877 := g49871
private theorem h40_42 : Mixed 49871 49877 := mixed_join (b:=49872) h40_41 h41_42
private theorem h39_42 : Mixed 49854 49877 := mixed_join (b:=49871) h39_40 h40_42
private theorem h36_42 : Mixed 49843 49877 := mixed_join (b:=49854) h36_39 h39_42
private theorem h42_43 : Mixed 49877 49878 := r49877
private theorem h43_44 : Mixed 49878 49891 := g49877
private theorem h44_45 : Mixed 49891 49892 := r49891
private theorem h43_45 : Mixed 49878 49892 := mixed_join (b:=49891) h43_44 h44_45
private theorem h42_45 : Mixed 49877 49892 := mixed_join (b:=49878) h42_43 h43_45
private theorem h45_46 : Mixed 49892 49919 := g49891
private theorem h46_47 : Mixed 49919 49920 := r49919
private theorem h47_48 : Mixed 49920 49921 := g49919
private theorem h46_48 : Mixed 49919 49921 := mixed_join (b:=49920) h46_47 h47_48
private theorem h45_48 : Mixed 49892 49921 := mixed_join (b:=49919) h45_46 h46_48
private theorem h42_48 : Mixed 49877 49921 := mixed_join (b:=49892) h42_45 h45_48
private theorem h36_48 : Mixed 49843 49921 := mixed_join (b:=49877) h36_42 h42_48
private theorem h24_48 : Mixed 49789 49921 := mixed_join (b:=49843) h24_36 h36_48
private theorem h0_48 : Mixed 49669 49921 := mixed_join (b:=49789) h0_24 h24_48
private theorem h48_49 : Mixed 49921 49922 := r49921
private theorem h49_50 : Mixed 49922 49927 := g49921
private theorem h50_51 : Mixed 49927 49928 := r49927
private theorem h49_51 : Mixed 49922 49928 := mixed_join (b:=49927) h49_50 h50_51
private theorem h48_51 : Mixed 49921 49928 := mixed_join (b:=49922) h48_49 h49_51
private theorem h51_52 : Mixed 49928 49937 := g49927
private theorem h52_53 : Mixed 49937 49938 := r49937
private theorem h53_54 : Mixed 49938 49939 := g49937
private theorem h52_54 : Mixed 49937 49939 := mixed_join (b:=49938) h52_53 h53_54
private theorem h51_54 : Mixed 49928 49939 := mixed_join (b:=49937) h51_52 h52_54
private theorem h48_54 : Mixed 49921 49939 := mixed_join (b:=49928) h48_51 h51_54
private theorem h54_55 : Mixed 49939 49940 := r49939
private theorem h55_56 : Mixed 49940 49943 := g49939
private theorem h56_57 : Mixed 49943 49944 := r49943
private theorem h55_57 : Mixed 49940 49944 := mixed_join (b:=49943) h55_56 h56_57
private theorem h54_57 : Mixed 49939 49944 := mixed_join (b:=49940) h54_55 h55_57
private theorem h57_58 : Mixed 49944 49957 := g49943
private theorem h58_59 : Mixed 49957 49958 := r49957
private theorem h59_60 : Mixed 49958 49991 := g49957
private theorem h58_60 : Mixed 49957 49991 := mixed_join (b:=49958) h58_59 h59_60
private theorem h57_60 : Mixed 49944 49991 := mixed_join (b:=49957) h57_58 h58_60
private theorem h54_60 : Mixed 49939 49991 := mixed_join (b:=49944) h54_57 h57_60
private theorem h48_60 : Mixed 49921 49991 := mixed_join (b:=49939) h48_54 h54_60
private theorem h60_61 : Mixed 49991 49992 := r49991
private theorem h61_62 : Mixed 49992 49993 := g49991
private theorem h62_63 : Mixed 49993 49994 := r49993
private theorem h61_63 : Mixed 49992 49994 := mixed_join (b:=49993) h61_62 h62_63
private theorem h60_63 : Mixed 49991 49994 := mixed_join (b:=49992) h60_61 h61_63
private theorem h63_64 : Mixed 49994 49999 := g49993
private theorem h64_65 : Mixed 49999 50000 := r49999
private theorem h65_66 : Mixed 50000 50021 := g49999
private theorem h64_66 : Mixed 49999 50021 := mixed_join (b:=50000) h64_65 h65_66
private theorem h63_66 : Mixed 49994 50021 := mixed_join (b:=49999) h63_64 h64_66
private theorem h60_66 : Mixed 49991 50021 := mixed_join (b:=49994) h60_63 h63_66
private theorem h66_67 : Mixed 50021 50022 := r50021
private theorem h67_68 : Mixed 50022 50023 := g50021
private theorem h68_69 : Mixed 50023 50024 := r50023
private theorem h67_69 : Mixed 50022 50024 := mixed_join (b:=50023) h67_68 h68_69
private theorem h66_69 : Mixed 50021 50024 := mixed_join (b:=50022) h66_67 h67_69
private theorem h69_70 : Mixed 50024 50033 := g50023
private theorem h70_71 : Mixed 50033 50034 := r50033
private theorem h71_72 : Mixed 50034 50047 := g50033
private theorem h70_72 : Mixed 50033 50047 := mixed_join (b:=50034) h70_71 h71_72
private theorem h69_72 : Mixed 50024 50047 := mixed_join (b:=50033) h69_70 h70_72
private theorem h66_72 : Mixed 50021 50047 := mixed_join (b:=50024) h66_69 h69_72
private theorem h60_72 : Mixed 49991 50047 := mixed_join (b:=50021) h60_66 h66_72
private theorem h48_72 : Mixed 49921 50047 := mixed_join (b:=49991) h48_60 h60_72
private theorem h72_73 : Mixed 50047 50048 := r50047
private theorem h73_74 : Mixed 50048 50051 := g50047
private theorem h74_75 : Mixed 50051 50052 := r50051
private theorem h73_75 : Mixed 50048 50052 := mixed_join (b:=50051) h73_74 h74_75
private theorem h72_75 : Mixed 50047 50052 := mixed_join (b:=50048) h72_73 h73_75
private theorem h75_76 : Mixed 50052 50053 := g50051
private theorem h76_77 : Mixed 50053 50054 := r50053
private theorem h77_78 : Mixed 50054 50069 := g50053
private theorem h76_78 : Mixed 50053 50069 := mixed_join (b:=50054) h76_77 h77_78
private theorem h75_78 : Mixed 50052 50069 := mixed_join (b:=50053) h75_76 h76_78
private theorem h72_78 : Mixed 50047 50069 := mixed_join (b:=50052) h72_75 h75_78
private theorem h78_79 : Mixed 50069 50070 := r50069
private theorem h79_80 : Mixed 50070 50077 := g50069
private theorem h80_81 : Mixed 50077 50078 := r50077
private theorem h79_81 : Mixed 50070 50078 := mixed_join (b:=50077) h79_80 h80_81
private theorem h78_81 : Mixed 50069 50078 := mixed_join (b:=50070) h78_79 h79_81
private theorem h81_82 : Mixed 50078 50087 := g50077
private theorem h82_83 : Mixed 50087 50088 := r50087
private theorem h83_84 : Mixed 50088 50093 := g50087
private theorem h82_84 : Mixed 50087 50093 := mixed_join (b:=50088) h82_83 h83_84
private theorem h81_84 : Mixed 50078 50093 := mixed_join (b:=50087) h81_82 h82_84
private theorem h78_84 : Mixed 50069 50093 := mixed_join (b:=50078) h78_81 h81_84
private theorem h72_84 : Mixed 50047 50093 := mixed_join (b:=50069) h72_78 h78_84
private theorem h84_85 : Mixed 50093 50094 := r50093
private theorem h85_86 : Mixed 50094 50101 := g50093
private theorem h86_87 : Mixed 50101 50102 := r50101
private theorem h85_87 : Mixed 50094 50102 := mixed_join (b:=50101) h85_86 h86_87
private theorem h84_87 : Mixed 50093 50102 := mixed_join (b:=50094) h84_85 h85_87
private theorem h87_88 : Mixed 50102 50111 := g50101
private theorem h88_89 : Mixed 50111 50112 := r50111
private theorem h89_90 : Mixed 50112 50119 := g50111
private theorem h88_90 : Mixed 50111 50119 := mixed_join (b:=50112) h88_89 h89_90
private theorem h87_90 : Mixed 50102 50119 := mixed_join (b:=50111) h87_88 h88_90
private theorem h84_90 : Mixed 50093 50119 := mixed_join (b:=50102) h84_87 h87_90
private theorem h90_91 : Mixed 50119 50120 := r50119
private theorem h91_92 : Mixed 50120 50123 := g50119
private theorem h92_93 : Mixed 50123 50124 := r50123
private theorem h91_93 : Mixed 50120 50124 := mixed_join (b:=50123) h91_92 h92_93
private theorem h90_93 : Mixed 50119 50124 := mixed_join (b:=50120) h90_91 h91_93
private theorem h93_94 : Mixed 50124 50129 := g50123
private theorem h94_95 : Mixed 50129 50130 := r50129
private theorem h95_96 : Mixed 50130 50131 := g50129
private theorem h94_96 : Mixed 50129 50131 := mixed_join (b:=50130) h94_95 h95_96
private theorem h93_96 : Mixed 50124 50131 := mixed_join (b:=50129) h93_94 h94_96
private theorem h90_96 : Mixed 50119 50131 := mixed_join (b:=50124) h90_93 h93_96
private theorem h84_96 : Mixed 50093 50131 := mixed_join (b:=50119) h84_90 h90_96
private theorem h72_96 : Mixed 50047 50131 := mixed_join (b:=50093) h72_84 h84_96
private theorem h48_96 : Mixed 49921 50131 := mixed_join (b:=50047) h48_72 h72_96
private theorem h0_96 : Mixed 49669 50131 := mixed_join (b:=49921) h0_48 h48_96
public theorem rows : Mixed 49669 50131 := h0_96
end ButheNumeric.Rect.RectGroup108
