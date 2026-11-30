module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup161
private theorem s77641x0_1 : Sum (candidate 77641) 1 147 (-568) := checked (by decide +kernel)
private theorem p77641x0_1 : Sum (page 77641) 0 32 11824 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77641x1_2 : Sum (page 77641) 32 32 (-9570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77641x2_3 : Sum (page 77641) 64 21 2725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77641x1_3 : Sum (page 77641) 32 53 (-6845) := join (a:=32) (n:=32) (m:=21) (z:=(-9570)) (w:=2725) p77641x1_2 p77641x2_3
private theorem p77641x0_3 : Sum (page 77641) 0 85 4979 := join (a:=0) (n:=32) (m:=53) (z:=11824) (w:=(-6845)) p77641x0_1 p77641x1_3
private theorem r77641 : Mixed 77641 77642 := rect_one (certify (K:=147) (blocks:=85) (s:=(-568)) (t:=4979) (by decide +kernel) s77641x0_1 p77641x0_3 (by decide +kernel))
private theorem g77641 : Mixed 77642 77647 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s77647x0_1 : Sum (candidate 77647) 1 147 (-593) := checked (by decide +kernel)
private theorem p77647x0_1 : Sum (page 77647) 0 32 11827 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77647x1_2 : Sum (page 77647) 32 32 (-9566) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77647x2_3 : Sum (page 77647) 64 21 2743 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77647x1_3 : Sum (page 77647) 32 53 (-6823) := join (a:=32) (n:=32) (m:=21) (z:=(-9566)) (w:=2743) p77647x1_2 p77647x2_3
private theorem p77647x0_3 : Sum (page 77647) 0 85 5004 := join (a:=0) (n:=32) (m:=53) (z:=11827) (w:=(-6823)) p77647x0_1 p77647x1_3
private theorem r77647 : Mixed 77647 77648 := rect_one (certify (K:=147) (blocks:=85) (s:=(-593)) (t:=5004) (by decide +kernel) s77647x0_1 p77647x0_3 (by decide +kernel))
private theorem g77647 : Mixed 77648 77659 := from_sparse (skip_interval (n:=11) (w:=0x89e08018082604038080610) (by decide +kernel))
private theorem s77659x0_1 : Sum (candidate 77659) 1 147 (-598) := checked (by decide +kernel)
private theorem p77659x0_1 : Sum (page 77659) 0 32 11835 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77659x1_2 : Sum (page 77659) 32 32 (-9551) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77659x2_3 : Sum (page 77659) 64 21 2725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77659x1_3 : Sum (page 77659) 32 53 (-6826) := join (a:=32) (n:=32) (m:=21) (z:=(-9551)) (w:=2725) p77659x1_2 p77659x2_3
private theorem p77659x0_3 : Sum (page 77659) 0 85 5009 := join (a:=0) (n:=32) (m:=53) (z:=11835) (w:=(-6826)) p77659x0_1 p77659x1_3
private theorem r77659 : Mixed 77659 77660 := rect_one (certify (K:=147) (blocks:=85) (s:=(-598)) (t:=5009) (by decide +kernel) s77659x0_1 p77659x0_3 (by decide +kernel))
private theorem g77659 : Mixed 77660 77681 := from_sparse (skip_interval (n:=21) (w:=0x10288095a040c808060805808ca04018080a20128081204) (by decide +kernel))
private theorem s77681x0_1 : Sum (candidate 77681) 1 147 (-624) := checked (by decide +kernel)
private theorem p77681x0_1 : Sum (page 77681) 0 32 11862 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77681x1_2 : Sum (page 77681) 32 32 (-9569) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77681x2_3 : Sum (page 77681) 64 21 2742 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77681x1_3 : Sum (page 77681) 32 53 (-6827) := join (a:=32) (n:=32) (m:=21) (z:=(-9569)) (w:=2742) p77681x1_2 p77681x2_3
private theorem p77681x0_3 : Sum (page 77681) 0 85 5035 := join (a:=0) (n:=32) (m:=53) (z:=11862) (w:=(-6827)) p77681x0_1 p77681x1_3
private theorem r77681 : Mixed 77681 77682 := rect_one (certify (K:=147) (blocks:=85) (s:=(-624)) (t:=5035) (by decide +kernel) s77681x0_1 p77681x0_3 (by decide +kernel))
private theorem g77681 : Mixed 77682 77687 := from_sparse (skip_interval (n:=5) (w:=0x2018110602) (by decide +kernel))
private theorem s77687x0_1 : Sum (candidate 77687) 1 147 (-644) := checked (by decide +kernel)
private theorem p77687x0_1 : Sum (page 77687) 0 32 11903 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77687x1_2 : Sum (page 77687) 32 32 (-9581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77687x2_3 : Sum (page 77687) 64 21 2733 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77687x1_3 : Sum (page 77687) 32 53 (-6848) := join (a:=32) (n:=32) (m:=21) (z:=(-9581)) (w:=2733) p77687x1_2 p77687x2_3
private theorem p77687x0_3 : Sum (page 77687) 0 85 5055 := join (a:=0) (n:=32) (m:=53) (z:=11903) (w:=(-6848)) p77687x0_1 p77687x1_3
private theorem r77687 : Mixed 77687 77688 := rect_one (certify (K:=147) (blocks:=85) (s:=(-644)) (t:=5055) (by decide +kernel) s77687x0_1 p77687x0_3 (by decide +kernel))
private theorem g77687 : Mixed 77688 77689 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s77689x0_1 : Sum (candidate 77689) 1 147 (-652) := checked (by decide +kernel)
private theorem p77689x0_1 : Sum (page 77689) 0 32 11905 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77689x1_2 : Sum (page 77689) 32 32 (-9575) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77689x2_3 : Sum (page 77689) 64 21 2733 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77689x1_3 : Sum (page 77689) 32 53 (-6842) := join (a:=32) (n:=32) (m:=21) (z:=(-9575)) (w:=2733) p77689x1_2 p77689x2_3
private theorem p77689x0_3 : Sum (page 77689) 0 85 5063 := join (a:=0) (n:=32) (m:=53) (z:=11905) (w:=(-6842)) p77689x0_1 p77689x1_3
private theorem r77689 : Mixed 77689 77690 := rect_one (certify (K:=147) (blocks:=85) (s:=(-652)) (t:=5063) (by decide +kernel) s77689x0_1 p77689x0_3 (by decide +kernel))
private theorem g77689 : Mixed 77690 77699 := from_sparse (skip_interval (n:=9) (w:=0x204a000a02038100602) (by decide +kernel))
private theorem s77699x0_1 : Sum (candidate 77699) 1 147 (-638) := checked (by decide +kernel)
private theorem p77699x0_1 : Sum (page 77699) 0 32 11926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77699x1_2 : Sum (page 77699) 32 32 (-9592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77699x2_3 : Sum (page 77699) 64 21 2715 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77699x1_3 : Sum (page 77699) 32 53 (-6877) := join (a:=32) (n:=32) (m:=21) (z:=(-9592)) (w:=2715) p77699x1_2 p77699x2_3
private theorem p77699x0_3 : Sum (page 77699) 0 85 5049 := join (a:=0) (n:=32) (m:=53) (z:=11926) (w:=(-6877)) p77699x0_1 p77699x1_3
private theorem r77699 : Mixed 77699 77700 := rect_one (certify (K:=147) (blocks:=85) (s:=(-638)) (t:=5049) (by decide +kernel) s77699x0_1 p77699x0_3 (by decide +kernel))
private theorem g77699 : Mixed 77700 77711 := from_sparse (skip_interval (n:=11) (w:=0x80604038080a08018081a04) (by decide +kernel))
private theorem s77711x0_1 : Sum (candidate 77711) 1 147 (-642) := checked (by decide +kernel)
private theorem p77711x0_1 : Sum (page 77711) 0 32 11903 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77711x1_2 : Sum (page 77711) 32 32 (-9567) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77711x2_3 : Sum (page 77711) 64 21 2717 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77711x1_3 : Sum (page 77711) 32 53 (-6850) := join (a:=32) (n:=32) (m:=21) (z:=(-9567)) (w:=2717) p77711x1_2 p77711x2_3
private theorem p77711x0_3 : Sum (page 77711) 0 85 5053 := join (a:=0) (n:=32) (m:=53) (z:=11903) (w:=(-6850)) p77711x0_1 p77711x1_3
private theorem r77711 : Mixed 77711 77712 := rect_one (certify (K:=147) (blocks:=85) (s:=(-642)) (t:=5053) (by decide +kernel) s77711x0_1 p77711x0_3 (by decide +kernel))
private theorem g77711 : Mixed 77712 77713 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s77713x0_1 : Sum (candidate 77713) 1 147 (-653) := checked (by decide +kernel)
private theorem p77713x0_1 : Sum (page 77713) 0 32 11923 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77713x1_2 : Sum (page 77713) 32 32 (-9585) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77713x2_3 : Sum (page 77713) 64 21 2726 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77713x1_3 : Sum (page 77713) 32 53 (-6859) := join (a:=32) (n:=32) (m:=21) (z:=(-9585)) (w:=2726) p77713x1_2 p77713x2_3
private theorem p77713x0_3 : Sum (page 77713) 0 85 5064 := join (a:=0) (n:=32) (m:=53) (z:=11923) (w:=(-6859)) p77713x0_1 p77713x1_3
private theorem r77713 : Mixed 77713 77714 := rect_one (certify (K:=147) (blocks:=85) (s:=(-653)) (t:=5064) (by decide +kernel) s77713x0_1 p77713x0_3 (by decide +kernel))
private theorem g77713 : Mixed 77714 77719 := from_sparse (skip_interval (n:=5) (w:=0x20b8101202) (by decide +kernel))
private theorem s77719x0_1 : Sum (candidate 77719) 1 147 (-627) := checked (by decide +kernel)
private theorem p77719x0_1 : Sum (page 77719) 0 32 11900 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77719x1_2 : Sum (page 77719) 32 32 (-9611) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77719x2_3 : Sum (page 77719) 64 21 2749 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77719x1_3 : Sum (page 77719) 32 53 (-6862) := join (a:=32) (n:=32) (m:=21) (z:=(-9611)) (w:=2749) p77719x1_2 p77719x2_3
private theorem p77719x0_3 : Sum (page 77719) 0 85 5038 := join (a:=0) (n:=32) (m:=53) (z:=11900) (w:=(-6862)) p77719x0_1 p77719x1_3
private theorem r77719 : Mixed 77719 77720 := rect_one (certify (K:=147) (blocks:=85) (s:=(-627)) (t:=5038) (by decide +kernel) s77719x0_1 p77719x0_3 (by decide +kernel))
private theorem g77719 : Mixed 77720 77723 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s77723x0_1 : Sum (candidate 77723) 1 147 (-639) := checked (by decide +kernel)
private theorem p77723x0_1 : Sum (page 77723) 0 32 11905 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77723x1_2 : Sum (page 77723) 32 32 (-9608) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77723x2_3 : Sum (page 77723) 64 21 2753 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77723x1_3 : Sum (page 77723) 32 53 (-6855) := join (a:=32) (n:=32) (m:=21) (z:=(-9608)) (w:=2753) p77723x1_2 p77723x2_3
private theorem p77723x0_3 : Sum (page 77723) 0 85 5050 := join (a:=0) (n:=32) (m:=53) (z:=11905) (w:=(-6855)) p77723x0_1 p77723x1_3
private theorem r77723 : Mixed 77723 77724 := rect_one (certify (K:=147) (blocks:=85) (s:=(-639)) (t:=5050) (by decide +kernel) s77723x0_1 p77723x0_3 (by decide +kernel))
private theorem g77723 : Mixed 77724 77731 := from_sparse (skip_interval (n:=7) (w:=0x82620018083204) (by decide +kernel))
private theorem s77731x0_1 : Sum (candidate 77731) 1 147 (-612) := checked (by decide +kernel)
private theorem p77731x0_1 : Sum (page 77731) 0 32 11860 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77731x1_2 : Sum (page 77731) 32 32 (-9584) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77731x2_3 : Sum (page 77731) 64 21 2747 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77731x1_3 : Sum (page 77731) 32 53 (-6837) := join (a:=32) (n:=32) (m:=21) (z:=(-9584)) (w:=2747) p77731x1_2 p77731x2_3
private theorem p77731x0_3 : Sum (page 77731) 0 85 5023 := join (a:=0) (n:=32) (m:=53) (z:=11860) (w:=(-6837)) p77731x0_1 p77731x1_3
private theorem r77731 : Mixed 77731 77732 := rect_one (certify (K:=147) (blocks:=85) (s:=(-612)) (t:=5023) (by decide +kernel) s77731x0_1 p77731x0_3 (by decide +kernel))
private theorem g77731 : Mixed 77732 77743 := from_sparse (skip_interval (n:=11) (w:=0xa1a04018081608028083604) (by decide +kernel))
private theorem s77743x0_1 : Sum (candidate 77743) 1 147 (-594) := checked (by decide +kernel)
private theorem p77743x0_1 : Sum (page 77743) 0 32 11779 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77743x1_2 : Sum (page 77743) 32 32 (-9542) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77743x2_3 : Sum (page 77743) 64 21 2768 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77743x1_3 : Sum (page 77743) 32 53 (-6774) := join (a:=32) (n:=32) (m:=21) (z:=(-9542)) (w:=2768) p77743x1_2 p77743x2_3
private theorem p77743x0_3 : Sum (page 77743) 0 85 5005 := join (a:=0) (n:=32) (m:=53) (z:=11779) (w:=(-6774)) p77743x0_1 p77743x1_3
private theorem r77743 : Mixed 77743 77744 := rect_one (certify (K:=147) (blocks:=85) (s:=(-594)) (t:=5005) (by decide +kernel) s77743x0_1 p77743x0_3 (by decide +kernel))
private theorem g77743 : Mixed 77744 77747 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s77747x0_1 : Sum (candidate 77747) 1 147 (-598) := checked (by decide +kernel)
private theorem p77747x0_1 : Sum (page 77747) 0 32 11764 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77747x1_2 : Sum (page 77747) 32 32 (-9516) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77747x2_3 : Sum (page 77747) 64 21 2761 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77747x1_3 : Sum (page 77747) 32 53 (-6755) := join (a:=32) (n:=32) (m:=21) (z:=(-9516)) (w:=2761) p77747x1_2 p77747x2_3
private theorem p77747x0_3 : Sum (page 77747) 0 85 5009 := join (a:=0) (n:=32) (m:=53) (z:=11764) (w:=(-6755)) p77747x0_1 p77747x1_3
private theorem r77747 : Mixed 77747 77748 := rect_one (certify (K:=147) (blocks:=85) (s:=(-598)) (t:=5009) (by decide +kernel) s77747x0_1 p77747x0_3 (by decide +kernel))
private theorem g77747 : Mixed 77748 77761 := from_sparse (skip_interval (n:=13) (w:=0x40058080604028081a08048080e04) (by decide +kernel))
private theorem s77761x0_1 : Sum (candidate 77761) 1 147 (-562) := checked (by decide +kernel)
private theorem p77761x0_1 : Sum (page 77761) 0 32 11769 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77761x1_2 : Sum (page 77761) 32 32 (-9519) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77761x2_3 : Sum (page 77761) 64 21 2723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77761x1_3 : Sum (page 77761) 32 53 (-6796) := join (a:=32) (n:=32) (m:=21) (z:=(-9519)) (w:=2723) p77761x1_2 p77761x2_3
private theorem p77761x0_3 : Sum (page 77761) 0 85 4973 := join (a:=0) (n:=32) (m:=53) (z:=11769) (w:=(-6796)) p77761x0_1 p77761x1_3
private theorem r77761 : Mixed 77761 77762 := rect_one (certify (K:=147) (blocks:=85) (s:=(-562)) (t:=4973) (by decide +kernel) s77761x0_1 p77761x0_3 (by decide +kernel))
private theorem g77761 : Mixed 77762 77773 := from_sparse (skip_interval (n:=11) (w:=0x10a602048202602028100602) (by decide +kernel))
private theorem s77773x0_1 : Sum (candidate 77773) 1 147 (-574) := checked (by decide +kernel)
private theorem p77773x0_1 : Sum (page 77773) 0 32 11843 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77773x1_2 : Sum (page 77773) 32 32 (-9562) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77773x2_3 : Sum (page 77773) 64 21 2704 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77773x1_3 : Sum (page 77773) 32 53 (-6858) := join (a:=32) (n:=32) (m:=21) (z:=(-9562)) (w:=2704) p77773x1_2 p77773x2_3
private theorem p77773x0_3 : Sum (page 77773) 0 85 4985 := join (a:=0) (n:=32) (m:=53) (z:=11843) (w:=(-6858)) p77773x0_1 p77773x1_3
private theorem r77773 : Mixed 77773 77774 := rect_one (certify (K:=147) (blocks:=85) (s:=(-574)) (t:=4985) (by decide +kernel) s77773x0_1 p77773x0_3 (by decide +kernel))
private theorem g77773 : Mixed 77774 77783 := from_sparse (skip_interval (n:=9) (w:=0x2018101a02038400602) (by decide +kernel))
private theorem s77783x0_1 : Sum (candidate 77783) 1 147 (-577) := checked (by decide +kernel)
private theorem p77783x0_1 : Sum (page 77783) 0 32 11821 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77783x1_2 : Sum (page 77783) 32 32 (-9518) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77783x2_3 : Sum (page 77783) 64 21 2685 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77783x1_3 : Sum (page 77783) 32 53 (-6833) := join (a:=32) (n:=32) (m:=21) (z:=(-9518)) (w:=2685) p77783x1_2 p77783x2_3
private theorem p77783x0_3 : Sum (page 77783) 0 85 4988 := join (a:=0) (n:=32) (m:=53) (z:=11821) (w:=(-6833)) p77783x0_1 p77783x1_3
private theorem r77783 : Mixed 77783 77784 := rect_one (certify (K:=147) (blocks:=85) (s:=(-577)) (t:=4988) (by decide +kernel) s77783x0_1 p77783x0_3 (by decide +kernel))
private theorem g77783 : Mixed 77784 77797 := from_sparse (skip_interval (n:=13) (w:=0x402808062003808d6040d8080a08) (by decide +kernel))
private theorem s77797x0_1 : Sum (candidate 77797) 1 147 (-569) := checked (by decide +kernel)
private theorem p77797x0_1 : Sum (page 77797) 0 32 11814 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77797x1_2 : Sum (page 77797) 32 32 (-9528) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77797x2_3 : Sum (page 77797) 64 21 2694 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77797x1_3 : Sum (page 77797) 32 53 (-6834) := join (a:=32) (n:=32) (m:=21) (z:=(-9528)) (w:=2694) p77797x1_2 p77797x2_3
private theorem p77797x0_3 : Sum (page 77797) 0 85 4980 := join (a:=0) (n:=32) (m:=53) (z:=11814) (w:=(-6834)) p77797x0_1 p77797x1_3
private theorem r77797 : Mixed 77797 77798 := rect_one (certify (K:=147) (blocks:=85) (s:=(-569)) (t:=4980) (by decide +kernel) s77797x0_1 p77797x0_3 (by decide +kernel))
private theorem g77797 : Mixed 77798 77801 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s77801x0_1 : Sum (candidate 77801) 1 147 (-586) := checked (by decide +kernel)
private theorem p77801x0_1 : Sum (page 77801) 0 32 11827 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77801x1_2 : Sum (page 77801) 32 32 (-9537) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77801x2_3 : Sum (page 77801) 64 21 2707 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77801x1_3 : Sum (page 77801) 32 53 (-6830) := join (a:=32) (n:=32) (m:=21) (z:=(-9537)) (w:=2707) p77801x1_2 p77801x2_3
private theorem p77801x0_3 : Sum (page 77801) 0 85 4997 := join (a:=0) (n:=32) (m:=53) (z:=11827) (w:=(-6830)) p77801x0_1 p77801x1_3
private theorem r77801 : Mixed 77801 77802 := rect_one (certify (K:=147) (blocks:=85) (s:=(-586)) (t:=4997) (by decide +kernel) s77801x0_1 p77801x0_3 (by decide +kernel))
private theorem g77801 : Mixed 77802 77813 := from_sparse (skip_interval (n:=11) (w:=0x100602088403a0204810f202) (by decide +kernel))
private theorem s77813x0_1 : Sum (candidate 77813) 1 149 (-486) := checked (by decide +kernel)
private theorem p77813x0_1 : Sum (page 77813) 0 32 11849 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77813x1_2 : Sum (page 77813) 32 32 (-9563) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77813x2_3 : Sum (page 77813) 64 20 7290 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77813x1_3 : Sum (page 77813) 32 52 (-2273) := join (a:=32) (n:=32) (m:=20) (z:=(-9563)) (w:=7290) p77813x1_2 p77813x2_3
private theorem p77813x0_3 : Sum (page 77813) 0 84 9576 := join (a:=0) (n:=32) (m:=52) (z:=11849) (w:=(-2273)) p77813x0_1 p77813x1_3
private theorem r77813 : Mixed 77813 77814 := rect_one (certify (K:=149) (blocks:=84) (s:=(-486)) (t:=9576) (by decide +kernel) s77813x0_1 p77813x0_3 (by decide +kernel))
private theorem g77813 : Mixed 77814 77839 := from_sparse (skip_interval (n:=25) (w:=0x28a8100602038201a0201811be020c84c12021d8100e02018200a02) (by decide +kernel))
private theorem s77839x0_1 : Sum (candidate 77839) 1 149 (-490) := checked (by decide +kernel)
private theorem p77839x0_1 : Sum (page 77839) 0 32 11810 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77839x1_2 : Sum (page 77839) 32 32 (-9513) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77839x2_3 : Sum (page 77839) 64 20 7283 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77839x1_3 : Sum (page 77839) 32 52 (-2230) := join (a:=32) (n:=32) (m:=20) (z:=(-9513)) (w:=7283) p77839x1_2 p77839x2_3
private theorem p77839x0_3 : Sum (page 77839) 0 84 9580 := join (a:=0) (n:=32) (m:=52) (z:=11810) (w:=(-2230)) p77839x0_1 p77839x1_3
private theorem r77839 : Mixed 77839 77840 := rect_one (certify (K:=149) (blocks:=84) (s:=(-490)) (t:=9580) (by decide +kernel) s77839x0_1 p77839x0_3 (by decide +kernel))
private theorem g77839 : Mixed 77840 77849 := from_sparse (skip_interval (n:=9) (w:=0x8018080a0408808a210) (by decide +kernel))
private theorem s77849x0_1 : Sum (candidate 77849) 1 149 (-461) := checked (by decide +kernel)
private theorem p77849x0_1 : Sum (page 77849) 0 32 11790 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77849x1_2 : Sum (page 77849) 32 32 (-9515) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77849x2_3 : Sum (page 77849) 64 20 7276 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77849x1_3 : Sum (page 77849) 32 52 (-2239) := join (a:=32) (n:=32) (m:=20) (z:=(-9515)) (w:=7276) p77849x1_2 p77849x2_3
private theorem p77849x0_3 : Sum (page 77849) 0 84 9551 := join (a:=0) (n:=32) (m:=52) (z:=11790) (w:=(-2239)) p77849x0_1 p77849x1_3
private theorem r77849 : Mixed 77849 77850 := rect_one (certify (K:=149) (blocks:=84) (s:=(-461)) (t:=9551) (by decide +kernel) s77849x0_1 p77849x0_3 (by decide +kernel))
private theorem g77849 : Mixed 77850 77863 := from_sparse (skip_interval (n:=13) (w:=0x2718101202068800a0201810fe02) (by decide +kernel))
private theorem s77863x0_1 : Sum (candidate 77863) 1 149 (-456) := checked (by decide +kernel)
private theorem p77863x0_1 : Sum (page 77863) 0 32 11794 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77863x1_2 : Sum (page 77863) 32 32 (-9530) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77863x2_3 : Sum (page 77863) 64 20 7282 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77863x1_3 : Sum (page 77863) 32 52 (-2248) := join (a:=32) (n:=32) (m:=20) (z:=(-9530)) (w:=7282) p77863x1_2 p77863x2_3
private theorem p77863x0_3 : Sum (page 77863) 0 84 9546 := join (a:=0) (n:=32) (m:=52) (z:=11794) (w:=(-2248)) p77863x0_1 p77863x1_3
private theorem r77863 : Mixed 77863 77864 := rect_one (certify (K:=149) (blocks:=84) (s:=(-456)) (t:=9546) (by decide +kernel) s77863x0_1 p77863x0_3 (by decide +kernel))
private theorem g77863 : Mixed 77864 77867 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s77867x0_1 : Sum (candidate 77867) 1 149 (-462) := checked (by decide +kernel)
private theorem p77867x0_1 : Sum (page 77867) 0 32 11798 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77867x1_2 : Sum (page 77867) 32 32 (-9534) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77867x2_3 : Sum (page 77867) 64 20 7288 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77867x1_3 : Sum (page 77867) 32 52 (-2246) := join (a:=32) (n:=32) (m:=20) (z:=(-9534)) (w:=7288) p77867x1_2 p77867x2_3
private theorem p77867x0_3 : Sum (page 77867) 0 84 9552 := join (a:=0) (n:=32) (m:=52) (z:=11798) (w:=(-2246)) p77867x0_1 p77867x1_3
private theorem r77867 : Mixed 77867 77868 := rect_one (certify (K:=149) (blocks:=84) (s:=(-462)) (t:=9552) (by decide +kernel) s77867x0_1 p77867x0_3 (by decide +kernel))
private theorem g77867 : Mixed 77868 77893 := from_sparse (skip_interval (n:=25) (w:=0x4058080640238080a040180826081780812043e8085610018081604) (by decide +kernel))
private theorem s77893x0_1 : Sum (candidate 77893) 1 149 (-523) := checked (by decide +kernel)
private theorem p77893x0_1 : Sum (page 77893) 0 32 11854 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77893x1_2 : Sum (page 77893) 32 32 (-9551) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77893x2_3 : Sum (page 77893) 64 20 7310 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77893x1_3 : Sum (page 77893) 32 52 (-2241) := join (a:=32) (n:=32) (m:=20) (z:=(-9551)) (w:=7310) p77893x1_2 p77893x2_3
private theorem p77893x0_3 : Sum (page 77893) 0 84 9613 := join (a:=0) (n:=32) (m:=52) (z:=11854) (w:=(-2241)) p77893x0_1 p77893x1_3
private theorem r77893 : Mixed 77893 77894 := rect_one (certify (K:=149) (blocks:=84) (s:=(-523)) (t:=9613) (by decide +kernel) s77893x0_1 p77893x0_3 (by decide +kernel))
private theorem g77893 : Mixed 77894 77899 := from_sparse (skip_interval (n:=5) (w:=0x21e8203602) (by decide +kernel))
private theorem s77899x0_1 : Sum (candidate 77899) 1 149 (-516) := checked (by decide +kernel)
private theorem p77899x0_1 : Sum (page 77899) 0 32 11843 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77899x1_2 : Sum (page 77899) 32 32 (-9556) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77899x2_3 : Sum (page 77899) 64 20 7319 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77899x1_3 : Sum (page 77899) 32 52 (-2237) := join (a:=32) (n:=32) (m:=20) (z:=(-9556)) (w:=7319) p77899x1_2 p77899x2_3
private theorem p77899x0_3 : Sum (page 77899) 0 84 9606 := join (a:=0) (n:=32) (m:=52) (z:=11843) (w:=(-2237)) p77899x0_1 p77899x1_3
private theorem r77899 : Mixed 77899 77900 := rect_one (certify (K:=149) (blocks:=84) (s:=(-516)) (t:=9606) (by decide +kernel) s77899x0_1 p77899x0_3 (by decide +kernel))
private theorem g77899 : Mixed 77900 77929 := from_sparse (skip_interval (n:=29) (w:=0x84a80806040e8088620018080e04028081208088095204018080a10038080604) (by decide +kernel))
private theorem s77929x0_1 : Sum (candidate 77929) 1 149 (-564) := checked (by decide +kernel)
private theorem p77929x0_1 : Sum (page 77929) 0 32 11833 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77929x1_2 : Sum (page 77929) 32 32 (-9491) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77929x2_3 : Sum (page 77929) 64 20 7312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77929x1_3 : Sum (page 77929) 32 52 (-2179) := join (a:=32) (n:=32) (m:=20) (z:=(-9491)) (w:=7312) p77929x1_2 p77929x2_3
private theorem p77929x0_3 : Sum (page 77929) 0 84 9654 := join (a:=0) (n:=32) (m:=52) (z:=11833) (w:=(-2179)) p77929x0_1 p77929x1_3
private theorem r77929 : Mixed 77929 77930 := rect_one (certify (K:=149) (blocks:=84) (s:=(-564)) (t:=9654) (by decide +kernel) s77929x0_1 p77929x0_3 (by decide +kernel))
private theorem g77929 : Mixed 77930 77933 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s77933x0_1 : Sum (candidate 77933) 1 149 (-559) := checked (by decide +kernel)
private theorem p77933x0_1 : Sum (page 77933) 0 32 11828 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77933x1_2 : Sum (page 77933) 32 32 (-9494) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77933x2_3 : Sum (page 77933) 64 20 7315 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77933x1_3 : Sum (page 77933) 32 52 (-2179) := join (a:=32) (n:=32) (m:=20) (z:=(-9494)) (w:=7315) p77933x1_2 p77933x2_3
private theorem p77933x0_3 : Sum (page 77933) 0 84 9649 := join (a:=0) (n:=32) (m:=52) (z:=11828) (w:=(-2179)) p77933x0_1 p77933x1_3
private theorem r77933 : Mixed 77933 77934 := rect_one (certify (K:=149) (blocks:=84) (s:=(-559)) (t:=9649) (by decide +kernel) s77933x0_1 p77933x0_3 (by decide +kernel))
private theorem g77933 : Mixed 77934 77951 := from_sparse (skip_interval (n:=17) (w:=0x20d8102e02028200602148107602018400a02) (by decide +kernel))
private theorem s77951x0_1 : Sum (candidate 77951) 1 149 (-547) := checked (by decide +kernel)
private theorem p77951x0_1 : Sum (page 77951) 0 32 11788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77951x1_2 : Sum (page 77951) 32 32 (-9436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77951x2_3 : Sum (page 77951) 64 20 7285 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77951x1_3 : Sum (page 77951) 32 52 (-2151) := join (a:=32) (n:=32) (m:=20) (z:=(-9436)) (w:=7285) p77951x1_2 p77951x2_3
private theorem p77951x0_3 : Sum (page 77951) 0 84 9637 := join (a:=0) (n:=32) (m:=52) (z:=11788) (w:=(-2151)) p77951x0_1 p77951x1_3
private theorem r77951 : Mixed 77951 77952 := rect_one (certify (K:=149) (blocks:=84) (s:=(-547)) (t:=9637) (by decide +kernel) s77951x0_1 p77951x0_3 (by decide +kernel))
private theorem g77951 : Mixed 77952 77969 := from_sparse (skip_interval (n:=17) (w:=0x10048080a041a8080608188081604018091280) (by decide +kernel))
private theorem s77969x0_1 : Sum (candidate 77969) 1 149 (-536) := checked (by decide +kernel)
private theorem p77969x0_1 : Sum (page 77969) 0 32 11795 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77969x1_2 : Sum (page 77969) 32 32 (-9462) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77969x2_3 : Sum (page 77969) 64 20 7293 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77969x1_3 : Sum (page 77969) 32 52 (-2169) := join (a:=32) (n:=32) (m:=20) (z:=(-9462)) (w:=7293) p77969x1_2 p77969x2_3
private theorem p77969x0_3 : Sum (page 77969) 0 84 9626 := join (a:=0) (n:=32) (m:=52) (z:=11795) (w:=(-2169)) p77969x0_1 p77969x1_3
private theorem r77969 : Mixed 77969 77970 := rect_one (certify (K:=149) (blocks:=84) (s:=(-536)) (t:=9626) (by decide +kernel) s77969x0_1 p77969x0_3 (by decide +kernel))
private theorem g77969 : Mixed 77970 77977 := from_sparse (skip_interval (n:=7) (w:=0x20320201810ce02) (by decide +kernel))
private theorem s77977x0_1 : Sum (candidate 77977) 1 149 (-523) := checked (by decide +kernel)
private theorem p77977x0_1 : Sum (page 77977) 0 32 11785 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77977x1_2 : Sum (page 77977) 32 32 (-9460) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77977x2_3 : Sum (page 77977) 64 20 7288 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77977x1_3 : Sum (page 77977) 32 52 (-2172) := join (a:=32) (n:=32) (m:=20) (z:=(-9460)) (w:=7288) p77977x1_2 p77977x2_3
private theorem p77977x0_3 : Sum (page 77977) 0 84 9613 := join (a:=0) (n:=32) (m:=52) (z:=11785) (w:=(-2172)) p77977x0_1 p77977x1_3
private theorem r77977 : Mixed 77977 77978 := rect_one (certify (K:=149) (blocks:=84) (s:=(-523)) (t:=9613) (by decide +kernel) s77977x0_1 p77977x0_3 (by decide +kernel))
private theorem g77977 : Mixed 77978 77983 := from_sparse (skip_interval (n:=5) (w:=0x20e8100602) (by decide +kernel))
private theorem s77983x0_1 : Sum (candidate 77983) 1 149 (-471) := checked (by decide +kernel)
private theorem p77983x0_1 : Sum (page 77983) 0 32 11771 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77983x1_2 : Sum (page 77983) 32 32 (-9501) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77983x2_3 : Sum (page 77983) 64 20 7291 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77983x1_3 : Sum (page 77983) 32 52 (-2210) := join (a:=32) (n:=32) (m:=20) (z:=(-9501)) (w:=7291) p77983x1_2 p77983x2_3
private theorem p77983x0_3 : Sum (page 77983) 0 84 9561 := join (a:=0) (n:=32) (m:=52) (z:=11771) (w:=(-2210)) p77983x0_1 p77983x1_3
private theorem r77983 : Mixed 77983 77984 := rect_one (certify (K:=149) (blocks:=84) (s:=(-471)) (t:=9561) (by decide +kernel) s77983x0_1 p77983x0_3 (by decide +kernel))
private theorem g77983 : Mixed 77984 77999 := from_sparse (skip_interval (n:=15) (w:=0x80604028082e08018094e04038081220) (by decide +kernel))
private theorem s77999x0_1 : Sum (candidate 77999) 1 149 (-405) := checked (by decide +kernel)
private theorem p77999x0_1 : Sum (page 77999) 0 32 11739 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77999x1_2 : Sum (page 77999) 32 32 (-9525) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77999x2_3 : Sum (page 77999) 64 20 7281 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77999x1_3 : Sum (page 77999) 32 52 (-2244) := join (a:=32) (n:=32) (m:=20) (z:=(-9525)) (w:=7281) p77999x1_2 p77999x2_3
private theorem p77999x0_3 : Sum (page 77999) 0 84 9495 := join (a:=0) (n:=32) (m:=52) (z:=11739) (w:=(-2244)) p77999x0_1 p77999x1_3
private theorem r77999 : Mixed 77999 78000 := rect_one (certify (K:=149) (blocks:=84) (s:=(-405)) (t:=9495) (by decide +kernel) s77999x0_1 p77999x0_3 (by decide +kernel))
private theorem g77999 : Mixed 78000 78007 := from_sparse (skip_interval (n:=7) (w:=0x80a04358080e10) (by decide +kernel))
private theorem s78007x0_1 : Sum (candidate 78007) 1 149 (-424) := checked (by decide +kernel)
private theorem p78007x0_1 : Sum (page 78007) 0 32 11747 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78007x1_2 : Sum (page 78007) 32 32 (-9514) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78007x2_3 : Sum (page 78007) 64 20 7281 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78007x1_3 : Sum (page 78007) 32 52 (-2233) := join (a:=32) (n:=32) (m:=20) (z:=(-9514)) (w:=7281) p78007x1_2 p78007x2_3
private theorem p78007x0_3 : Sum (page 78007) 0 84 9514 := join (a:=0) (n:=32) (m:=52) (z:=11747) (w:=(-2233)) p78007x0_1 p78007x1_3
private theorem r78007 : Mixed 78007 78008 := rect_one (certify (K:=149) (blocks:=84) (s:=(-424)) (t:=9514) (by decide +kernel) s78007x0_1 p78007x0_3 (by decide +kernel))
private theorem g78007 : Mixed 78008 78017 := from_sparse (skip_interval (n:=9) (w:=0x40018081a045a8080608) (by decide +kernel))
private theorem s78017x0_1 : Sum (candidate 78017) 1 149 (-438) := checked (by decide +kernel)
private theorem p78017x0_1 : Sum (page 78017) 0 32 11779 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78017x1_2 : Sum (page 78017) 32 32 (-9521) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78017x2_3 : Sum (page 78017) 64 20 7270 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78017x1_3 : Sum (page 78017) 32 52 (-2251) := join (a:=32) (n:=32) (m:=20) (z:=(-9521)) (w:=7270) p78017x1_2 p78017x2_3
private theorem p78017x0_3 : Sum (page 78017) 0 84 9528 := join (a:=0) (n:=32) (m:=52) (z:=11779) (w:=(-2251)) p78017x0_1 p78017x1_3
private theorem r78017 : Mixed 78017 78018 := rect_one (certify (K:=149) (blocks:=84) (s:=(-438)) (t:=9528) (by decide +kernel) s78017x0_1 p78017x0_3 (by decide +kernel))
private theorem g78017 : Mixed 78018 78031 := from_sparse (skip_interval (n:=13) (w:=0x20381006020c8201602048107a02) (by decide +kernel))
private theorem s78031x0_1 : Sum (candidate 78031) 1 148 (-503) := checked (by decide +kernel)
private theorem p78031x0_1 : Sum (page 78031) 0 32 11789 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78031x1_2 : Sum (page 78031) 32 32 (-9543) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78031x2_3 : Sum (page 78031) 64 20 7286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78031x1_3 : Sum (page 78031) 32 52 (-2257) := join (a:=32) (n:=32) (m:=20) (z:=(-9543)) (w:=7286) p78031x1_2 p78031x2_3
private theorem p78031x0_3 : Sum (page 78031) 0 84 9532 := join (a:=0) (n:=32) (m:=52) (z:=11789) (w:=(-2257)) p78031x0_1 p78031x1_3
private theorem r78031 : Mixed 78031 78032 := rect_one (certify (K:=148) (blocks:=84) (s:=(-503)) (t:=9532) (by decide +kernel) s78031x0_1 p78031x0_3 (by decide +kernel))
private theorem g78031 : Mixed 78032 78041 := from_sparse (skip_interval (n:=9) (w:=0x8048089204028080610) (by decide +kernel))
private theorem s78041x0_1 : Sum (candidate 78041) 1 148 (-537) := checked (by decide +kernel)
private theorem p78041x0_1 : Sum (page 78041) 0 32 11808 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78041x1_2 : Sum (page 78041) 32 32 (-9546) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78041x2_3 : Sum (page 78041) 64 20 7304 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78041x1_3 : Sum (page 78041) 32 52 (-2242) := join (a:=32) (n:=32) (m:=20) (z:=(-9546)) (w:=7304) p78041x1_2 p78041x2_3
private theorem p78041x0_3 : Sum (page 78041) 0 84 9566 := join (a:=0) (n:=32) (m:=52) (z:=11808) (w:=(-2242)) p78041x0_1 p78041x1_3
private theorem r78041 : Mixed 78041 78042 := rect_one (certify (K:=148) (blocks:=84) (s:=(-537)) (t:=9566) (by decide +kernel) s78041x0_1 p78041x0_3 (by decide +kernel))
private theorem g78041 : Mixed 78042 78049 := from_sparse (skip_interval (n:=7) (w:=0x802202018100e02) (by decide +kernel))
private theorem s78049x0_1 : Sum (candidate 78049) 1 148 (-514) := checked (by decide +kernel)
private theorem p78049x0_1 : Sum (page 78049) 0 32 11810 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78049x1_2 : Sum (page 78049) 32 32 (-9570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78049x2_3 : Sum (page 78049) 64 20 7303 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78049x1_3 : Sum (page 78049) 32 52 (-2267) := join (a:=32) (n:=32) (m:=20) (z:=(-9570)) (w:=7303) p78049x1_2 p78049x2_3
private theorem p78049x0_3 : Sum (page 78049) 0 84 9543 := join (a:=0) (n:=32) (m:=52) (z:=11810) (w:=(-2267)) p78049x0_1 p78049x1_3
private theorem r78049 : Mixed 78049 78050 := rect_one (certify (K:=148) (blocks:=84) (s:=(-514)) (t:=9543) (by decide +kernel) s78049x0_1 p78049x0_3 (by decide +kernel))
private theorem g78049 : Mixed 78050 78059 := from_sparse (skip_interval (n:=9) (w:=0x20d8200a022c8100602) (by decide +kernel))
private theorem s78059x0_1 : Sum (candidate 78059) 1 148 (-507) := checked (by decide +kernel)
private theorem p78059x0_1 : Sum (page 78059) 0 32 11818 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78059x1_2 : Sum (page 78059) 32 32 (-9585) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78059x2_3 : Sum (page 78059) 64 20 7303 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78059x1_3 : Sum (page 78059) 32 52 (-2282) := join (a:=32) (n:=32) (m:=20) (z:=(-9585)) (w:=7303) p78059x1_2 p78059x2_3
private theorem p78059x0_3 : Sum (page 78059) 0 84 9536 := join (a:=0) (n:=32) (m:=52) (z:=11818) (w:=(-2282)) p78059x0_1 p78059x1_3
private theorem r78059 : Mixed 78059 78060 := rect_one (certify (K:=148) (blocks:=84) (s:=(-507)) (t:=9536) (by decide +kernel) s78059x0_1 p78059x0_3 (by decide +kernel))
private theorem g78059 : Mixed 78060 78079 := from_sparse (skip_interval (n:=19) (w:=0x9460404808ca08038080604058080a1001809f604) (by decide +kernel))
private theorem s78079x0_1 : Sum (candidate 78079) 1 148 (-558) := checked (by decide +kernel)
private theorem p78079x0_1 : Sum (page 78079) 0 32 11847 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78079x1_2 : Sum (page 78079) 32 32 (-9554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78079x2_3 : Sum (page 78079) 64 20 7294 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78079x1_3 : Sum (page 78079) 32 52 (-2260) := join (a:=32) (n:=32) (m:=20) (z:=(-9554)) (w:=7294) p78079x1_2 p78079x2_3
private theorem p78079x0_3 : Sum (page 78079) 0 84 9587 := join (a:=0) (n:=32) (m:=52) (z:=11847) (w:=(-2260)) p78079x0_1 p78079x1_3
private theorem r78079 : Mixed 78079 78080 := rect_one (certify (K:=148) (blocks:=84) (s:=(-558)) (t:=9587) (by decide +kernel) s78079x0_1 p78079x0_3 (by decide +kernel))
private theorem g78079 : Mixed 78080 78101 := from_sparse (skip_interval (n:=21) (w:=0x4018083a10028081204068081608018080a04388080700) (by decide +kernel))
private theorem s78101x0_1 : Sum (candidate 78101) 1 148 (-536) := checked (by decide +kernel)
private theorem p78101x0_1 : Sum (page 78101) 0 32 11771 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78101x1_2 : Sum (page 78101) 32 32 (-9517) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78101x2_3 : Sum (page 78101) 64 20 7311 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78101x1_3 : Sum (page 78101) 32 52 (-2206) := join (a:=32) (n:=32) (m:=20) (z:=(-9517)) (w:=7311) p78101x1_2 p78101x2_3
private theorem p78101x0_3 : Sum (page 78101) 0 84 9565 := join (a:=0) (n:=32) (m:=52) (z:=11771) (w:=(-2206)) p78101x0_1 p78101x1_3
private theorem r78101 : Mixed 78101 78102 := rect_one (certify (K:=148) (blocks:=84) (s:=(-536)) (t:=9565) (by decide +kernel) s78101x0_1 p78101x0_3 (by decide +kernel))
private theorem g78101 : Mixed 78102 78121 := from_sparse (skip_interval (n:=19) (w:=0x217e02018100a02038803602098104a0201820a602) (by decide +kernel))
private theorem s78121x0_1 : Sum (candidate 78121) 1 148 (-576) := checked (by decide +kernel)
private theorem p78121x0_1 : Sum (page 78121) 0 32 11802 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78121x1_2 : Sum (page 78121) 32 32 (-9502) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78121x2_3 : Sum (page 78121) 64 20 7305 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78121x1_3 : Sum (page 78121) 32 52 (-2197) := join (a:=32) (n:=32) (m:=20) (z:=(-9502)) (w:=7305) p78121x1_2 p78121x2_3
private theorem p78121x0_3 : Sum (page 78121) 0 84 9605 := join (a:=0) (n:=32) (m:=52) (z:=11802) (w:=(-2197)) p78121x0_1 p78121x1_3
private theorem r78121 : Mixed 78121 78122 := rect_one (certify (K:=148) (blocks:=84) (s:=(-576)) (t:=9605) (by decide +kernel) s78121x0_1 p78121x0_3 (by decide +kernel))
private theorem g78121 : Mixed 78122 78125 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s78125x0_1 : Sum (candidate 78125) 1 148 (-567) := checked (by decide +kernel)
private theorem p78125x0_1 : Sum (page 78125) 0 32 11776 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78125x1_2 : Sum (page 78125) 32 32 (-9479) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78125x2_3 : Sum (page 78125) 64 20 7299 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78125x1_3 : Sum (page 78125) 32 52 (-2180) := join (a:=32) (n:=32) (m:=20) (z:=(-9479)) (w:=7299) p78125x1_2 p78125x2_3
private theorem p78125x0_3 : Sum (page 78125) 0 84 9596 := join (a:=0) (n:=32) (m:=52) (z:=11776) (w:=(-2180)) p78125x0_1 p78125x1_3
private theorem r78125 : Mixed 78125 78126 := rect_one (certify (K:=148) (blocks:=84) (s:=(-567)) (t:=9596) (by decide +kernel) s78125x0_1 p78125x0_3 (by decide +kernel))
private theorem g78125 : Mixed 78126 78137 := from_sparse (skip_interval (n:=11) (w:=0x200602058102e02048400e02) (by decide +kernel))
private theorem s78137x0_1 : Sum (candidate 78137) 1 148 (-546) := checked (by decide +kernel)
private theorem p78137x0_1 : Sum (page 78137) 0 32 11780 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78137x1_2 : Sum (page 78137) 32 32 (-9505) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78137x2_3 : Sum (page 78137) 64 20 7300 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78137x1_3 : Sum (page 78137) 32 52 (-2205) := join (a:=32) (n:=32) (m:=20) (z:=(-9505)) (w:=7300) p78137x1_2 p78137x2_3
private theorem p78137x0_3 : Sum (page 78137) 0 84 9575 := join (a:=0) (n:=32) (m:=52) (z:=11780) (w:=(-2205)) p78137x0_1 p78137x1_3
private theorem r78137 : Mixed 78137 78138 := rect_one (certify (K:=148) (blocks:=84) (s:=(-546)) (t:=9575) (by decide +kernel) s78137x0_1 p78137x0_3 (by decide +kernel))
private theorem g78137 : Mixed 78138 78139 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s78139x0_1 : Sum (candidate 78139) 1 148 (-522) := checked (by decide +kernel)
private theorem p78139x0_1 : Sum (page 78139) 0 32 11775 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78139x1_2 : Sum (page 78139) 32 32 (-9510) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78139x2_3 : Sum (page 78139) 64 20 7286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78139x1_3 : Sum (page 78139) 32 52 (-2224) := join (a:=32) (n:=32) (m:=20) (z:=(-9510)) (w:=7286) p78139x1_2 p78139x2_3
private theorem p78139x0_3 : Sum (page 78139) 0 84 9551 := join (a:=0) (n:=32) (m:=52) (z:=11775) (w:=(-2224)) p78139x0_1 p78139x1_3
private theorem r78139 : Mixed 78139 78140 := rect_one (certify (K:=148) (blocks:=84) (s:=(-522)) (t:=9551) (by decide +kernel) s78139x0_1 p78139x0_3 (by decide +kernel))
private theorem g78139 : Mixed 78140 78157 := from_sparse (skip_interval (n:=17) (w:=0x40280806080f8082204048080a40068080604) (by decide +kernel))
private theorem s78157x0_1 : Sum (candidate 78157) 1 148 (-551) := checked (by decide +kernel)
private theorem p78157x0_1 : Sum (page 78157) 0 32 11710 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78157x1_2 : Sum (page 78157) 32 32 (-9412) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78157x2_3 : Sum (page 78157) 64 20 7282 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78157x1_3 : Sum (page 78157) 32 52 (-2130) := join (a:=32) (n:=32) (m:=20) (z:=(-9412)) (w:=7282) p78157x1_2 p78157x2_3
private theorem p78157x0_3 : Sum (page 78157) 0 84 9580 := join (a:=0) (n:=32) (m:=52) (z:=11710) (w:=(-2130)) p78157x0_1 p78157x1_3
private theorem r78157 : Mixed 78157 78158 := rect_one (certify (K:=148) (blocks:=84) (s:=(-551)) (t:=9580) (by decide +kernel) s78157x0_1 p78157x0_3 (by decide +kernel))
private theorem g78157 : Mixed 78158 78163 := from_sparse (skip_interval (n:=5) (w:=0x2178400602) (by decide +kernel))
private theorem s78163x0_1 : Sum (candidate 78163) 1 148 (-531) := checked (by decide +kernel)
private theorem p78163x0_1 : Sum (page 78163) 0 32 11708 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78163x1_2 : Sum (page 78163) 32 32 (-9423) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78163x2_3 : Sum (page 78163) 64 20 7275 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78163x1_3 : Sum (page 78163) 32 52 (-2148) := join (a:=32) (n:=32) (m:=20) (z:=(-9423)) (w:=7275) p78163x1_2 p78163x2_3
private theorem p78163x0_3 : Sum (page 78163) 0 84 9560 := join (a:=0) (n:=32) (m:=52) (z:=11708) (w:=(-2148)) p78163x0_1 p78163x1_3
private theorem r78163 : Mixed 78163 78164 := rect_one (certify (K:=148) (blocks:=84) (s:=(-531)) (t:=9560) (by decide +kernel) s78163x0_1 p78163x0_3 (by decide +kernel))
private theorem g78163 : Mixed 78164 78167 := from_sparse (skip_interval (n:=3) (w:=0x8a204) (by decide +kernel))
private theorem s78167x0_1 : Sum (candidate 78167) 1 148 (-536) := checked (by decide +kernel)
private theorem p78167x0_1 : Sum (page 78167) 0 32 11708 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78167x1_2 : Sum (page 78167) 32 32 (-9406) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78167x2_3 : Sum (page 78167) 64 20 7263 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p78167x1_3 : Sum (page 78167) 32 52 (-2143) := join (a:=32) (n:=32) (m:=20) (z:=(-9406)) (w:=7263) p78167x1_2 p78167x2_3
private theorem p78167x0_3 : Sum (page 78167) 0 84 9565 := join (a:=0) (n:=32) (m:=52) (z:=11708) (w:=(-2143)) p78167x0_1 p78167x1_3
private theorem r78167 : Mixed 78167 78168 := rect_one (certify (K:=148) (blocks:=84) (s:=(-536)) (t:=9565) (by decide +kernel) s78167x0_1 p78167x0_3 (by decide +kernel))
private theorem g78167 : Mixed 78168 78173 := from_sparse (skip_interval (n:=5) (w:=0x4018080e08) (by decide +kernel))
private theorem h0_1 : Mixed 77641 77642 := r77641
private theorem h1_2 : Mixed 77642 77647 := g77641
private theorem h2_3 : Mixed 77647 77648 := r77647
private theorem h1_3 : Mixed 77642 77648 := mixed_join (b:=77647) h1_2 h2_3
private theorem h0_3 : Mixed 77641 77648 := mixed_join (b:=77642) h0_1 h1_3
private theorem h3_4 : Mixed 77648 77659 := g77647
private theorem h4_5 : Mixed 77659 77660 := r77659
private theorem h5_6 : Mixed 77660 77681 := g77659
private theorem h4_6 : Mixed 77659 77681 := mixed_join (b:=77660) h4_5 h5_6
private theorem h3_6 : Mixed 77648 77681 := mixed_join (b:=77659) h3_4 h4_6
private theorem h0_6 : Mixed 77641 77681 := mixed_join (b:=77648) h0_3 h3_6
private theorem h6_7 : Mixed 77681 77682 := r77681
private theorem h7_8 : Mixed 77682 77687 := g77681
private theorem h8_9 : Mixed 77687 77688 := r77687
private theorem h7_9 : Mixed 77682 77688 := mixed_join (b:=77687) h7_8 h8_9
private theorem h6_9 : Mixed 77681 77688 := mixed_join (b:=77682) h6_7 h7_9
private theorem h9_10 : Mixed 77688 77689 := g77687
private theorem h10_11 : Mixed 77689 77690 := r77689
private theorem h11_12 : Mixed 77690 77699 := g77689
private theorem h10_12 : Mixed 77689 77699 := mixed_join (b:=77690) h10_11 h11_12
private theorem h9_12 : Mixed 77688 77699 := mixed_join (b:=77689) h9_10 h10_12
private theorem h6_12 : Mixed 77681 77699 := mixed_join (b:=77688) h6_9 h9_12
private theorem h0_12 : Mixed 77641 77699 := mixed_join (b:=77681) h0_6 h6_12
private theorem h12_13 : Mixed 77699 77700 := r77699
private theorem h13_14 : Mixed 77700 77711 := g77699
private theorem h14_15 : Mixed 77711 77712 := r77711
private theorem h13_15 : Mixed 77700 77712 := mixed_join (b:=77711) h13_14 h14_15
private theorem h12_15 : Mixed 77699 77712 := mixed_join (b:=77700) h12_13 h13_15
private theorem h15_16 : Mixed 77712 77713 := g77711
private theorem h16_17 : Mixed 77713 77714 := r77713
private theorem h17_18 : Mixed 77714 77719 := g77713
private theorem h16_18 : Mixed 77713 77719 := mixed_join (b:=77714) h16_17 h17_18
private theorem h15_18 : Mixed 77712 77719 := mixed_join (b:=77713) h15_16 h16_18
private theorem h12_18 : Mixed 77699 77719 := mixed_join (b:=77712) h12_15 h15_18
private theorem h18_19 : Mixed 77719 77720 := r77719
private theorem h19_20 : Mixed 77720 77723 := g77719
private theorem h20_21 : Mixed 77723 77724 := r77723
private theorem h19_21 : Mixed 77720 77724 := mixed_join (b:=77723) h19_20 h20_21
private theorem h18_21 : Mixed 77719 77724 := mixed_join (b:=77720) h18_19 h19_21
private theorem h21_22 : Mixed 77724 77731 := g77723
private theorem h22_23 : Mixed 77731 77732 := r77731
private theorem h23_24 : Mixed 77732 77743 := g77731
private theorem h22_24 : Mixed 77731 77743 := mixed_join (b:=77732) h22_23 h23_24
private theorem h21_24 : Mixed 77724 77743 := mixed_join (b:=77731) h21_22 h22_24
private theorem h18_24 : Mixed 77719 77743 := mixed_join (b:=77724) h18_21 h21_24
private theorem h12_24 : Mixed 77699 77743 := mixed_join (b:=77719) h12_18 h18_24
private theorem h0_24 : Mixed 77641 77743 := mixed_join (b:=77699) h0_12 h12_24
private theorem h24_25 : Mixed 77743 77744 := r77743
private theorem h25_26 : Mixed 77744 77747 := g77743
private theorem h26_27 : Mixed 77747 77748 := r77747
private theorem h25_27 : Mixed 77744 77748 := mixed_join (b:=77747) h25_26 h26_27
private theorem h24_27 : Mixed 77743 77748 := mixed_join (b:=77744) h24_25 h25_27
private theorem h27_28 : Mixed 77748 77761 := g77747
private theorem h28_29 : Mixed 77761 77762 := r77761
private theorem h29_30 : Mixed 77762 77773 := g77761
private theorem h28_30 : Mixed 77761 77773 := mixed_join (b:=77762) h28_29 h29_30
private theorem h27_30 : Mixed 77748 77773 := mixed_join (b:=77761) h27_28 h28_30
private theorem h24_30 : Mixed 77743 77773 := mixed_join (b:=77748) h24_27 h27_30
private theorem h30_31 : Mixed 77773 77774 := r77773
private theorem h31_32 : Mixed 77774 77783 := g77773
private theorem h32_33 : Mixed 77783 77784 := r77783
private theorem h31_33 : Mixed 77774 77784 := mixed_join (b:=77783) h31_32 h32_33
private theorem h30_33 : Mixed 77773 77784 := mixed_join (b:=77774) h30_31 h31_33
private theorem h33_34 : Mixed 77784 77797 := g77783
private theorem h34_35 : Mixed 77797 77798 := r77797
private theorem h35_36 : Mixed 77798 77801 := g77797
private theorem h34_36 : Mixed 77797 77801 := mixed_join (b:=77798) h34_35 h35_36
private theorem h33_36 : Mixed 77784 77801 := mixed_join (b:=77797) h33_34 h34_36
private theorem h30_36 : Mixed 77773 77801 := mixed_join (b:=77784) h30_33 h33_36
private theorem h24_36 : Mixed 77743 77801 := mixed_join (b:=77773) h24_30 h30_36
private theorem h36_37 : Mixed 77801 77802 := r77801
private theorem h37_38 : Mixed 77802 77813 := g77801
private theorem h38_39 : Mixed 77813 77814 := r77813
private theorem h37_39 : Mixed 77802 77814 := mixed_join (b:=77813) h37_38 h38_39
private theorem h36_39 : Mixed 77801 77814 := mixed_join (b:=77802) h36_37 h37_39
private theorem h39_40 : Mixed 77814 77839 := g77813
private theorem h40_41 : Mixed 77839 77840 := r77839
private theorem h41_42 : Mixed 77840 77849 := g77839
private theorem h40_42 : Mixed 77839 77849 := mixed_join (b:=77840) h40_41 h41_42
private theorem h39_42 : Mixed 77814 77849 := mixed_join (b:=77839) h39_40 h40_42
private theorem h36_42 : Mixed 77801 77849 := mixed_join (b:=77814) h36_39 h39_42
private theorem h42_43 : Mixed 77849 77850 := r77849
private theorem h43_44 : Mixed 77850 77863 := g77849
private theorem h44_45 : Mixed 77863 77864 := r77863
private theorem h43_45 : Mixed 77850 77864 := mixed_join (b:=77863) h43_44 h44_45
private theorem h42_45 : Mixed 77849 77864 := mixed_join (b:=77850) h42_43 h43_45
private theorem h45_46 : Mixed 77864 77867 := g77863
private theorem h46_47 : Mixed 77867 77868 := r77867
private theorem h47_48 : Mixed 77868 77893 := g77867
private theorem h46_48 : Mixed 77867 77893 := mixed_join (b:=77868) h46_47 h47_48
private theorem h45_48 : Mixed 77864 77893 := mixed_join (b:=77867) h45_46 h46_48
private theorem h42_48 : Mixed 77849 77893 := mixed_join (b:=77864) h42_45 h45_48
private theorem h36_48 : Mixed 77801 77893 := mixed_join (b:=77849) h36_42 h42_48
private theorem h24_48 : Mixed 77743 77893 := mixed_join (b:=77801) h24_36 h36_48
private theorem h0_48 : Mixed 77641 77893 := mixed_join (b:=77743) h0_24 h24_48
private theorem h48_49 : Mixed 77893 77894 := r77893
private theorem h49_50 : Mixed 77894 77899 := g77893
private theorem h50_51 : Mixed 77899 77900 := r77899
private theorem h49_51 : Mixed 77894 77900 := mixed_join (b:=77899) h49_50 h50_51
private theorem h48_51 : Mixed 77893 77900 := mixed_join (b:=77894) h48_49 h49_51
private theorem h51_52 : Mixed 77900 77929 := g77899
private theorem h52_53 : Mixed 77929 77930 := r77929
private theorem h53_54 : Mixed 77930 77933 := g77929
private theorem h52_54 : Mixed 77929 77933 := mixed_join (b:=77930) h52_53 h53_54
private theorem h51_54 : Mixed 77900 77933 := mixed_join (b:=77929) h51_52 h52_54
private theorem h48_54 : Mixed 77893 77933 := mixed_join (b:=77900) h48_51 h51_54
private theorem h54_55 : Mixed 77933 77934 := r77933
private theorem h55_56 : Mixed 77934 77951 := g77933
private theorem h56_57 : Mixed 77951 77952 := r77951
private theorem h55_57 : Mixed 77934 77952 := mixed_join (b:=77951) h55_56 h56_57
private theorem h54_57 : Mixed 77933 77952 := mixed_join (b:=77934) h54_55 h55_57
private theorem h57_58 : Mixed 77952 77969 := g77951
private theorem h58_59 : Mixed 77969 77970 := r77969
private theorem h59_60 : Mixed 77970 77977 := g77969
private theorem h58_60 : Mixed 77969 77977 := mixed_join (b:=77970) h58_59 h59_60
private theorem h57_60 : Mixed 77952 77977 := mixed_join (b:=77969) h57_58 h58_60
private theorem h54_60 : Mixed 77933 77977 := mixed_join (b:=77952) h54_57 h57_60
private theorem h48_60 : Mixed 77893 77977 := mixed_join (b:=77933) h48_54 h54_60
private theorem h60_61 : Mixed 77977 77978 := r77977
private theorem h61_62 : Mixed 77978 77983 := g77977
private theorem h62_63 : Mixed 77983 77984 := r77983
private theorem h61_63 : Mixed 77978 77984 := mixed_join (b:=77983) h61_62 h62_63
private theorem h60_63 : Mixed 77977 77984 := mixed_join (b:=77978) h60_61 h61_63
private theorem h63_64 : Mixed 77984 77999 := g77983
private theorem h64_65 : Mixed 77999 78000 := r77999
private theorem h65_66 : Mixed 78000 78007 := g77999
private theorem h64_66 : Mixed 77999 78007 := mixed_join (b:=78000) h64_65 h65_66
private theorem h63_66 : Mixed 77984 78007 := mixed_join (b:=77999) h63_64 h64_66
private theorem h60_66 : Mixed 77977 78007 := mixed_join (b:=77984) h60_63 h63_66
private theorem h66_67 : Mixed 78007 78008 := r78007
private theorem h67_68 : Mixed 78008 78017 := g78007
private theorem h68_69 : Mixed 78017 78018 := r78017
private theorem h67_69 : Mixed 78008 78018 := mixed_join (b:=78017) h67_68 h68_69
private theorem h66_69 : Mixed 78007 78018 := mixed_join (b:=78008) h66_67 h67_69
private theorem h69_70 : Mixed 78018 78031 := g78017
private theorem h70_71 : Mixed 78031 78032 := r78031
private theorem h71_72 : Mixed 78032 78041 := g78031
private theorem h70_72 : Mixed 78031 78041 := mixed_join (b:=78032) h70_71 h71_72
private theorem h69_72 : Mixed 78018 78041 := mixed_join (b:=78031) h69_70 h70_72
private theorem h66_72 : Mixed 78007 78041 := mixed_join (b:=78018) h66_69 h69_72
private theorem h60_72 : Mixed 77977 78041 := mixed_join (b:=78007) h60_66 h66_72
private theorem h48_72 : Mixed 77893 78041 := mixed_join (b:=77977) h48_60 h60_72
private theorem h72_73 : Mixed 78041 78042 := r78041
private theorem h73_74 : Mixed 78042 78049 := g78041
private theorem h74_75 : Mixed 78049 78050 := r78049
private theorem h73_75 : Mixed 78042 78050 := mixed_join (b:=78049) h73_74 h74_75
private theorem h72_75 : Mixed 78041 78050 := mixed_join (b:=78042) h72_73 h73_75
private theorem h75_76 : Mixed 78050 78059 := g78049
private theorem h76_77 : Mixed 78059 78060 := r78059
private theorem h77_78 : Mixed 78060 78079 := g78059
private theorem h76_78 : Mixed 78059 78079 := mixed_join (b:=78060) h76_77 h77_78
private theorem h75_78 : Mixed 78050 78079 := mixed_join (b:=78059) h75_76 h76_78
private theorem h72_78 : Mixed 78041 78079 := mixed_join (b:=78050) h72_75 h75_78
private theorem h78_79 : Mixed 78079 78080 := r78079
private theorem h79_80 : Mixed 78080 78101 := g78079
private theorem h80_81 : Mixed 78101 78102 := r78101
private theorem h79_81 : Mixed 78080 78102 := mixed_join (b:=78101) h79_80 h80_81
private theorem h78_81 : Mixed 78079 78102 := mixed_join (b:=78080) h78_79 h79_81
private theorem h81_82 : Mixed 78102 78121 := g78101
private theorem h82_83 : Mixed 78121 78122 := r78121
private theorem h83_84 : Mixed 78122 78125 := g78121
private theorem h82_84 : Mixed 78121 78125 := mixed_join (b:=78122) h82_83 h83_84
private theorem h81_84 : Mixed 78102 78125 := mixed_join (b:=78121) h81_82 h82_84
private theorem h78_84 : Mixed 78079 78125 := mixed_join (b:=78102) h78_81 h81_84
private theorem h72_84 : Mixed 78041 78125 := mixed_join (b:=78079) h72_78 h78_84
private theorem h84_85 : Mixed 78125 78126 := r78125
private theorem h85_86 : Mixed 78126 78137 := g78125
private theorem h86_87 : Mixed 78137 78138 := r78137
private theorem h85_87 : Mixed 78126 78138 := mixed_join (b:=78137) h85_86 h86_87
private theorem h84_87 : Mixed 78125 78138 := mixed_join (b:=78126) h84_85 h85_87
private theorem h87_88 : Mixed 78138 78139 := g78137
private theorem h88_89 : Mixed 78139 78140 := r78139
private theorem h89_90 : Mixed 78140 78157 := g78139
private theorem h88_90 : Mixed 78139 78157 := mixed_join (b:=78140) h88_89 h89_90
private theorem h87_90 : Mixed 78138 78157 := mixed_join (b:=78139) h87_88 h88_90
private theorem h84_90 : Mixed 78125 78157 := mixed_join (b:=78138) h84_87 h87_90
private theorem h90_91 : Mixed 78157 78158 := r78157
private theorem h91_92 : Mixed 78158 78163 := g78157
private theorem h92_93 : Mixed 78163 78164 := r78163
private theorem h91_93 : Mixed 78158 78164 := mixed_join (b:=78163) h91_92 h92_93
private theorem h90_93 : Mixed 78157 78164 := mixed_join (b:=78158) h90_91 h91_93
private theorem h93_94 : Mixed 78164 78167 := g78163
private theorem h94_95 : Mixed 78167 78168 := r78167
private theorem h95_96 : Mixed 78168 78173 := g78167
private theorem h94_96 : Mixed 78167 78173 := mixed_join (b:=78168) h94_95 h95_96
private theorem h93_96 : Mixed 78164 78173 := mixed_join (b:=78167) h93_94 h94_96
private theorem h90_96 : Mixed 78157 78173 := mixed_join (b:=78164) h90_93 h93_96
private theorem h84_96 : Mixed 78125 78173 := mixed_join (b:=78157) h84_90 h90_96
private theorem h72_96 : Mixed 78041 78173 := mixed_join (b:=78125) h72_84 h84_96
private theorem h48_96 : Mixed 77893 78173 := mixed_join (b:=78041) h48_72 h72_96
private theorem h0_96 : Mixed 77641 78173 := mixed_join (b:=77893) h0_48 h48_96
public theorem rows : Mixed 77641 78173 := h0_96
end ButheNumeric.Rect.RectGroup161
