module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup159
private theorem s76603x0_1 : Sum (candidate 76603) 1 149 (-577) := checked (by decide +kernel)
private theorem p76603x0_1 : Sum (page 76603) 0 32 12048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76603x1_2 : Sum (page 76603) 32 32 (-9726) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76603x2_3 : Sum (page 76603) 64 21 2726 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76603x1_3 : Sum (page 76603) 32 53 (-7000) := join (a:=32) (n:=32) (m:=21) (z:=(-9726)) (w:=2726) p76603x1_2 p76603x2_3
private theorem p76603x0_3 : Sum (page 76603) 0 85 5048 := join (a:=0) (n:=32) (m:=53) (z:=12048) (w:=(-7000)) p76603x0_1 p76603x1_3
private theorem r76603 : Mixed 76603 76604 := rect_one (certify (K:=149) (blocks:=85) (s:=(-577)) (t:=5048) (by decide +kernel) s76603x0_1 p76603x0_3 (by decide +kernel))
private theorem g76603 : Mixed 76604 76607 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s76607x0_1 : Sum (candidate 76607) 1 149 (-575) := checked (by decide +kernel)
private theorem p76607x0_1 : Sum (page 76607) 0 32 12058 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76607x1_2 : Sum (page 76607) 32 32 (-9747) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76607x2_3 : Sum (page 76607) 64 21 2735 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76607x1_3 : Sum (page 76607) 32 53 (-7012) := join (a:=32) (n:=32) (m:=21) (z:=(-9747)) (w:=2735) p76607x1_2 p76607x2_3
private theorem p76607x0_3 : Sum (page 76607) 0 85 5046 := join (a:=0) (n:=32) (m:=53) (z:=12058) (w:=(-7012)) p76607x0_1 p76607x1_3
private theorem r76607 : Mixed 76607 76608 := rect_one (certify (K:=149) (blocks:=85) (s:=(-575)) (t:=5046) (by decide +kernel) s76607x0_1 p76607x0_3 (by decide +kernel))
private theorem g76607 : Mixed 76608 76631 := from_sparse (skip_interval (n:=23) (w:=0x8060409808fa10018098204088081208028082e04018081a40) (by decide +kernel))
private theorem s76631x0_1 : Sum (candidate 76631) 1 149 (-505) := checked (by decide +kernel)
private theorem p76631x0_1 : Sum (page 76631) 0 32 11994 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76631x1_2 : Sum (page 76631) 32 32 (-9763) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76631x2_3 : Sum (page 76631) 64 21 2745 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76631x1_3 : Sum (page 76631) 32 53 (-7018) := join (a:=32) (n:=32) (m:=21) (z:=(-9763)) (w:=2745) p76631x1_2 p76631x2_3
private theorem p76631x0_3 : Sum (page 76631) 0 85 4976 := join (a:=0) (n:=32) (m:=53) (z:=11994) (w:=(-7018)) p76631x0_1 p76631x1_3
private theorem r76631 : Mixed 76631 76632 := rect_one (certify (K:=149) (blocks:=85) (s:=(-505)) (t:=4976) (by decide +kernel) s76631x0_1 p76631x0_3 (by decide +kernel))
private theorem g76631 : Mixed 76632 76649 := from_sparse (skip_interval (n:=17) (w:=0x8018080a04038080620568081604048098a08) (by decide +kernel))
private theorem s76649x0_1 : Sum (candidate 76649) 1 149 (-514) := checked (by decide +kernel)
private theorem p76649x0_1 : Sum (page 76649) 0 32 11979 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76649x1_2 : Sum (page 76649) 32 32 (-9741) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76649x2_3 : Sum (page 76649) 64 21 2747 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76649x1_3 : Sum (page 76649) 32 53 (-6994) := join (a:=32) (n:=32) (m:=21) (z:=(-9741)) (w:=2747) p76649x1_2 p76649x2_3
private theorem p76649x0_3 : Sum (page 76649) 0 85 4985 := join (a:=0) (n:=32) (m:=53) (z:=11979) (w:=(-6994)) p76649x0_1 p76649x1_3
private theorem r76649 : Mixed 76649 76650 := rect_one (certify (K:=149) (blocks:=85) (s:=(-514)) (t:=4985) (by decide +kernel) s76649x0_1 p76649x0_3 (by decide +kernel))
private theorem g76649 : Mixed 76650 76651 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s76651x0_1 : Sum (candidate 76651) 1 149 (-507) := checked (by decide +kernel)
private theorem p76651x0_1 : Sum (page 76651) 0 32 11968 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76651x1_2 : Sum (page 76651) 32 32 (-9742) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76651x2_3 : Sum (page 76651) 64 21 2752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76651x1_3 : Sum (page 76651) 32 53 (-6990) := join (a:=32) (n:=32) (m:=21) (z:=(-9742)) (w:=2752) p76651x1_2 p76651x2_3
private theorem p76651x0_3 : Sum (page 76651) 0 85 4978 := join (a:=0) (n:=32) (m:=53) (z:=11968) (w:=(-6990)) p76651x0_1 p76651x1_3
private theorem r76651 : Mixed 76651 76652 := rect_one (certify (K:=149) (blocks:=85) (s:=(-507)) (t:=4978) (by decide +kernel) s76651x0_1 p76651x0_3 (by decide +kernel))
private theorem g76651 : Mixed 76652 76667 := from_sparse (skip_interval (n:=15) (w:=0x806080f8081a04018080e10028083604) (by decide +kernel))
private theorem s76667x0_1 : Sum (candidate 76667) 1 149 (-528) := checked (by decide +kernel)
private theorem p76667x0_1 : Sum (page 76667) 0 32 11982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76667x1_2 : Sum (page 76667) 32 32 (-9744) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76667x2_3 : Sum (page 76667) 64 21 2761 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76667x1_3 : Sum (page 76667) 32 53 (-6983) := join (a:=32) (n:=32) (m:=21) (z:=(-9744)) (w:=2761) p76667x1_2 p76667x2_3
private theorem p76667x0_3 : Sum (page 76667) 0 85 4999 := join (a:=0) (n:=32) (m:=53) (z:=11982) (w:=(-6983)) p76667x0_1 p76667x1_3
private theorem r76667 : Mixed 76667 76668 := rect_one (certify (K:=149) (blocks:=85) (s:=(-528)) (t:=4999) (by decide +kernel) s76667x0_1 p76667x0_3 (by decide +kernel))
private theorem g76667 : Mixed 76668 76673 := from_sparse (skip_interval (n:=5) (w:=0x80048085604) (by decide +kernel))
private theorem s76673x0_1 : Sum (candidate 76673) 1 149 (-554) := checked (by decide +kernel)
private theorem p76673x0_1 : Sum (page 76673) 0 32 11976 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76673x1_2 : Sum (page 76673) 32 32 (-9726) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76673x2_3 : Sum (page 76673) 64 21 2775 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76673x1_3 : Sum (page 76673) 32 53 (-6951) := join (a:=32) (n:=32) (m:=21) (z:=(-9726)) (w:=2775) p76673x1_2 p76673x2_3
private theorem p76673x0_3 : Sum (page 76673) 0 85 5025 := join (a:=0) (n:=32) (m:=53) (z:=11976) (w:=(-6951)) p76673x0_1 p76673x1_3
private theorem r76673 : Mixed 76673 76674 := rect_one (certify (K:=149) (blocks:=85) (s:=(-554)) (t:=5025) (by decide +kernel) s76673x0_1 p76673x0_3 (by decide +kernel))
private theorem g76673 : Mixed 76674 76679 := from_sparse (skip_interval (n:=5) (w:=0x2018103202) (by decide +kernel))
private theorem s76679x0_1 : Sum (candidate 76679) 1 149 (-574) := checked (by decide +kernel)
private theorem p76679x0_1 : Sum (page 76679) 0 32 12000 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76679x1_2 : Sum (page 76679) 32 32 (-9715) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76679x2_3 : Sum (page 76679) 64 21 2760 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76679x1_3 : Sum (page 76679) 32 53 (-6955) := join (a:=32) (n:=32) (m:=21) (z:=(-9715)) (w:=2760) p76679x1_2 p76679x2_3
private theorem p76679x0_3 : Sum (page 76679) 0 85 5045 := join (a:=0) (n:=32) (m:=53) (z:=12000) (w:=(-6955)) p76679x0_1 p76679x1_3
private theorem r76679 : Mixed 76679 76680 := rect_one (certify (K:=149) (blocks:=85) (s:=(-574)) (t:=5045) (by decide +kernel) s76679x0_1 p76679x0_3 (by decide +kernel))
private theorem g76679 : Mixed 76680 76697 := from_sparse (skip_interval (n:=17) (w:=0x80180a1e041a8081210068080a04018081608) (by decide +kernel))
private theorem s76697x0_1 : Sum (candidate 76697) 1 149 (-646) := checked (by decide +kernel)
private theorem p76697x0_1 : Sum (page 76697) 0 32 12035 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76697x1_2 : Sum (page 76697) 32 32 (-9696) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76697x2_3 : Sum (page 76697) 64 21 2778 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76697x1_3 : Sum (page 76697) 32 53 (-6918) := join (a:=32) (n:=32) (m:=21) (z:=(-9696)) (w:=2778) p76697x1_2 p76697x2_3
private theorem p76697x0_3 : Sum (page 76697) 0 85 5117 := join (a:=0) (n:=32) (m:=53) (z:=12035) (w:=(-6918)) p76697x0_1 p76697x1_3
private theorem r76697 : Mixed 76697 76698 := rect_one (certify (K:=149) (blocks:=85) (s:=(-646)) (t:=5117) (by decide +kernel) s76697x0_1 p76697x0_3 (by decide +kernel))
private theorem g76697 : Mixed 76698 76717 := from_sparse (skip_interval (n:=19) (w:=0x100a0201820520227810a202028801602018100e02) (by decide +kernel))
private theorem s76717x0_1 : Sum (candidate 76717) 1 149 (-611) := checked (by decide +kernel)
private theorem p76717x0_1 : Sum (page 76717) 0 32 11988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76717x1_2 : Sum (page 76717) 32 32 (-9697) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76717x2_3 : Sum (page 76717) 64 21 2791 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76717x1_3 : Sum (page 76717) 32 53 (-6906) := join (a:=32) (n:=32) (m:=21) (z:=(-9697)) (w:=2791) p76717x1_2 p76717x2_3
private theorem p76717x0_3 : Sum (page 76717) 0 85 5082 := join (a:=0) (n:=32) (m:=53) (z:=11988) (w:=(-6906)) p76717x0_1 p76717x1_3
private theorem r76717 : Mixed 76717 76718 := rect_one (certify (K:=149) (blocks:=85) (s:=(-611)) (t:=5082) (by decide +kernel) s76717x0_1 p76717x0_3 (by decide +kernel))
private theorem g76717 : Mixed 76718 76729 := from_sparse (skip_interval (n:=11) (w:=0x200e02048109202088400602) (by decide +kernel))
private theorem s76729x0_1 : Sum (candidate 76729) 1 149 (-650) := checked (by decide +kernel)
private theorem p76729x0_1 : Sum (page 76729) 0 32 11986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76729x1_2 : Sum (page 76729) 32 32 (-9672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76729x2_3 : Sum (page 76729) 64 21 2807 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76729x1_3 : Sum (page 76729) 32 53 (-6865) := join (a:=32) (n:=32) (m:=21) (z:=(-9672)) (w:=2807) p76729x1_2 p76729x2_3
private theorem p76729x0_3 : Sum (page 76729) 0 85 5121 := join (a:=0) (n:=32) (m:=53) (z:=11986) (w:=(-6865)) p76729x0_1 p76729x1_3
private theorem r76729 : Mixed 76729 76730 := rect_one (certify (K:=149) (blocks:=85) (s:=(-650)) (t:=5121) (by decide +kernel) s76729x0_1 p76729x0_3 (by decide +kernel))
private theorem g76729 : Mixed 76730 76733 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s76733x0_1 : Sum (candidate 76733) 1 149 (-640) := checked (by decide +kernel)
private theorem p76733x0_1 : Sum (page 76733) 0 32 11993 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76733x1_2 : Sum (page 76733) 32 32 (-9669) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76733x2_3 : Sum (page 76733) 64 21 2787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76733x1_3 : Sum (page 76733) 32 53 (-6882) := join (a:=32) (n:=32) (m:=21) (z:=(-9669)) (w:=2787) p76733x1_2 p76733x2_3
private theorem p76733x0_3 : Sum (page 76733) 0 85 5111 := join (a:=0) (n:=32) (m:=53) (z:=11993) (w:=(-6882)) p76733x0_1 p76733x1_3
private theorem r76733 : Mixed 76733 76734 := rect_one (certify (K:=149) (blocks:=85) (s:=(-640)) (t:=5111) (by decide +kernel) s76733x0_1 p76733x0_3 (by decide +kernel))
private theorem g76733 : Mixed 76734 76753 := from_sparse (skip_interval (n:=19) (w:=0x402e02018101602028201202038101a02019000a02) (by decide +kernel))
private theorem s76753x0_1 : Sum (candidate 76753) 1 149 (-671) := checked (by decide +kernel)
private theorem p76753x0_1 : Sum (page 76753) 0 32 11980 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76753x1_2 : Sum (page 76753) 32 32 (-9625) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76753x2_3 : Sum (page 76753) 64 21 2787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76753x1_3 : Sum (page 76753) 32 53 (-6838) := join (a:=32) (n:=32) (m:=21) (z:=(-9625)) (w:=2787) p76753x1_2 p76753x2_3
private theorem p76753x0_3 : Sum (page 76753) 0 85 5142 := join (a:=0) (n:=32) (m:=53) (z:=11980) (w:=(-6838)) p76753x0_1 p76753x1_3
private theorem r76753 : Mixed 76753 76754 := rect_one (certify (K:=149) (blocks:=85) (s:=(-671)) (t:=5142) (by decide +kernel) s76753x0_1 p76753x0_3 (by decide +kernel))
private theorem g76753 : Mixed 76754 76757 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s76757x0_1 : Sum (candidate 76757) 1 149 (-658) := checked (by decide +kernel)
private theorem p76757x0_1 : Sum (page 76757) 0 32 11960 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76757x1_2 : Sum (page 76757) 32 32 (-9610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76757x2_3 : Sum (page 76757) 64 21 2779 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76757x1_3 : Sum (page 76757) 32 53 (-6831) := join (a:=32) (n:=32) (m:=21) (z:=(-9610)) (w:=2779) p76757x1_2 p76757x2_3
private theorem p76757x0_3 : Sum (page 76757) 0 85 5129 := join (a:=0) (n:=32) (m:=53) (z:=11960) (w:=(-6831)) p76757x0_1 p76757x1_3
private theorem r76757 : Mixed 76757 76758 := rect_one (certify (K:=149) (blocks:=85) (s:=(-658)) (t:=5129) (by decide +kernel) s76757x0_1 p76757x0_3 (by decide +kernel))
private theorem g76757 : Mixed 76758 76771 := from_sparse (skip_interval (n:=13) (w:=0x2038800602028103a020d8207602) (by decide +kernel))
private theorem s76771x0_1 : Sum (candidate 76771) 1 149 (-661) := checked (by decide +kernel)
private theorem p76771x0_1 : Sum (page 76771) 0 32 12000 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76771x1_2 : Sum (page 76771) 32 32 (-9614) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76771x2_3 : Sum (page 76771) 64 21 2746 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76771x1_3 : Sum (page 76771) 32 53 (-6868) := join (a:=32) (n:=32) (m:=21) (z:=(-9614)) (w:=2746) p76771x1_2 p76771x2_3
private theorem p76771x0_3 : Sum (page 76771) 0 85 5132 := join (a:=0) (n:=32) (m:=53) (z:=12000) (w:=(-6868)) p76771x0_1 p76771x1_3
private theorem r76771 : Mixed 76771 76772 := rect_one (certify (K:=149) (blocks:=85) (s:=(-661)) (t:=5132) (by decide +kernel) s76771x0_1 p76771x0_3 (by decide +kernel))
private theorem g76771 : Mixed 76772 76777 := from_sparse (skip_interval (n:=5) (w:=0x80c8080604) (by decide +kernel))
private theorem s76777x0_1 : Sum (candidate 76777) 1 149 (-646) := checked (by decide +kernel)
private theorem p76777x0_1 : Sum (page 76777) 0 32 12023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76777x1_2 : Sum (page 76777) 32 32 (-9650) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76777x2_3 : Sum (page 76777) 64 21 2744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76777x1_3 : Sum (page 76777) 32 53 (-6906) := join (a:=32) (n:=32) (m:=21) (z:=(-9650)) (w:=2744) p76777x1_2 p76777x2_3
private theorem p76777x0_3 : Sum (page 76777) 0 85 5117 := join (a:=0) (n:=32) (m:=53) (z:=12023) (w:=(-6906)) p76777x0_1 p76777x1_3
private theorem r76777 : Mixed 76777 76778 := rect_one (certify (K:=149) (blocks:=85) (s:=(-646)) (t:=5117) (by decide +kernel) s76777x0_1 p76777x0_3 (by decide +kernel))
private theorem g76777 : Mixed 76778 76781 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s76781x0_1 : Sum (candidate 76781) 1 149 (-648) := checked (by decide +kernel)
private theorem p76781x0_1 : Sum (page 76781) 0 32 12047 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76781x1_2 : Sum (page 76781) 32 32 (-9650) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76781x2_3 : Sum (page 76781) 64 21 2722 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76781x1_3 : Sum (page 76781) 32 53 (-6928) := join (a:=32) (n:=32) (m:=21) (z:=(-9650)) (w:=2722) p76781x1_2 p76781x2_3
private theorem p76781x0_3 : Sum (page 76781) 0 85 5119 := join (a:=0) (n:=32) (m:=53) (z:=12047) (w:=(-6928)) p76781x0_1 p76781x1_3
private theorem r76781 : Mixed 76781 76782 := rect_one (certify (K:=149) (blocks:=85) (s:=(-648)) (t:=5119) (by decide +kernel) s76781x0_1 p76781x0_3 (by decide +kernel))
private theorem g76781 : Mixed 76782 76801 := from_sparse (skip_interval (n:=19) (w:=0x12c7a02048100a02148200602088103e02018406202) (by decide +kernel))
private theorem s76801x0_1 : Sum (candidate 76801) 1 149 (-637) := checked (by decide +kernel)
private theorem p76801x0_1 : Sum (page 76801) 0 32 11943 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76801x1_2 : Sum (page 76801) 32 32 (-9587) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76801x2_3 : Sum (page 76801) 64 21 2752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76801x1_3 : Sum (page 76801) 32 53 (-6835) := join (a:=32) (n:=32) (m:=21) (z:=(-9587)) (w:=2752) p76801x1_2 p76801x2_3
private theorem p76801x0_3 : Sum (page 76801) 0 85 5108 := join (a:=0) (n:=32) (m:=53) (z:=11943) (w:=(-6835)) p76801x0_1 p76801x1_3
private theorem r76801 : Mixed 76801 76802 := rect_one (certify (K:=149) (blocks:=85) (s:=(-637)) (t:=5108) (by decide +kernel) s76801x0_1 p76801x0_3 (by decide +kernel))
private theorem g76801 : Mixed 76802 76819 := from_sparse (skip_interval (n:=17) (w:=0x2068403602058100e0201820b202028100602) (by decide +kernel))
private theorem s76819x0_1 : Sum (candidate 76819) 1 149 (-664) := checked (by decide +kernel)
private theorem p76819x0_1 : Sum (page 76819) 0 32 11977 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76819x1_2 : Sum (page 76819) 32 32 (-9594) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76819x2_3 : Sum (page 76819) 64 21 2752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76819x1_3 : Sum (page 76819) 32 53 (-6842) := join (a:=32) (n:=32) (m:=21) (z:=(-9594)) (w:=2752) p76819x1_2 p76819x2_3
private theorem p76819x0_3 : Sum (page 76819) 0 85 5135 := join (a:=0) (n:=32) (m:=53) (z:=11977) (w:=(-6842)) p76819x0_1 p76819x1_3
private theorem r76819 : Mixed 76819 76820 := rect_one (certify (K:=149) (blocks:=85) (s:=(-664)) (t:=5135) (by decide +kernel) s76819x0_1 p76819x0_3 (by decide +kernel))
private theorem g76819 : Mixed 76820 76829 := from_sparse (skip_interval (n:=9) (w:=0x4018083208088080604) (by decide +kernel))
private theorem s76829x0_1 : Sum (candidate 76829) 1 149 (-655) := checked (by decide +kernel)
private theorem p76829x0_1 : Sum (page 76829) 0 32 11967 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76829x1_2 : Sum (page 76829) 32 32 (-9586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76829x2_3 : Sum (page 76829) 64 21 2745 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76829x1_3 : Sum (page 76829) 32 53 (-6841) := join (a:=32) (n:=32) (m:=21) (z:=(-9586)) (w:=2745) p76829x1_2 p76829x2_3
private theorem p76829x0_3 : Sum (page 76829) 0 85 5126 := join (a:=0) (n:=32) (m:=53) (z:=11967) (w:=(-6841)) p76829x0_1 p76829x1_3
private theorem r76829 : Mixed 76829 76830 := rect_one (certify (K:=149) (blocks:=85) (s:=(-655)) (t:=5126) (by decide +kernel) s76829x0_1 p76829x0_3 (by decide +kernel))
private theorem g76829 : Mixed 76830 76831 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s76831x0_1 : Sum (candidate 76831) 1 149 (-637) := checked (by decide +kernel)
private theorem p76831x0_1 : Sum (page 76831) 0 32 11964 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76831x1_2 : Sum (page 76831) 32 32 (-9601) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76831x2_3 : Sum (page 76831) 64 21 2745 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76831x1_3 : Sum (page 76831) 32 53 (-6856) := join (a:=32) (n:=32) (m:=21) (z:=(-9601)) (w:=2745) p76831x1_2 p76831x2_3
private theorem p76831x0_3 : Sum (page 76831) 0 85 5108 := join (a:=0) (n:=32) (m:=53) (z:=11964) (w:=(-6856)) p76831x0_1 p76831x1_3
private theorem r76831 : Mixed 76831 76832 := rect_one (certify (K:=149) (blocks:=85) (s:=(-637)) (t:=5108) (by decide +kernel) s76831x0_1 p76831x0_3 (by decide +kernel))
private theorem g76831 : Mixed 76832 76837 := from_sparse (skip_interval (n:=5) (w:=0x4028081220) (by decide +kernel))
private theorem s76837x0_1 : Sum (candidate 76837) 1 149 (-639) := checked (by decide +kernel)
private theorem p76837x0_1 : Sum (page 76837) 0 32 11965 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76837x1_2 : Sum (page 76837) 32 32 (-9610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76837x2_3 : Sum (page 76837) 64 21 2755 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76837x1_3 : Sum (page 76837) 32 53 (-6855) := join (a:=32) (n:=32) (m:=21) (z:=(-9610)) (w:=2755) p76837x1_2 p76837x2_3
private theorem p76837x0_3 : Sum (page 76837) 0 85 5110 := join (a:=0) (n:=32) (m:=53) (z:=11965) (w:=(-6855)) p76837x0_1 p76837x1_3
private theorem r76837 : Mixed 76837 76838 := rect_one (certify (K:=149) (blocks:=85) (s:=(-639)) (t:=5110) (by decide +kernel) s76837x0_1 p76837x0_3 (by decide +kernel))
private theorem g76837 : Mixed 76838 76847 := from_sparse (skip_interval (n:=9) (w:=0x2018101a02158200602) (by decide +kernel))
private theorem s76847x0_1 : Sum (candidate 76847) 1 149 (-650) := checked (by decide +kernel)
private theorem p76847x0_1 : Sum (page 76847) 0 32 11965 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76847x1_2 : Sum (page 76847) 32 32 (-9611) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76847x2_3 : Sum (page 76847) 64 21 2767 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76847x1_3 : Sum (page 76847) 32 53 (-6844) := join (a:=32) (n:=32) (m:=21) (z:=(-9611)) (w:=2767) p76847x1_2 p76847x2_3
private theorem p76847x0_3 : Sum (page 76847) 0 85 5121 := join (a:=0) (n:=32) (m:=53) (z:=11965) (w:=(-6844)) p76847x0_1 p76847x1_3
private theorem r76847 : Mixed 76847 76848 := rect_one (certify (K:=149) (blocks:=85) (s:=(-650)) (t:=5121) (by decide +kernel) s76847x0_1 p76847x0_3 (by decide +kernel))
private theorem g76847 : Mixed 76848 76871 := from_sparse (skip_interval (n:=23) (w:=0x8a204038080a4001808ca044b8080608028080e04048083e10) (by decide +kernel))
private theorem s76871x0_1 : Sum (candidate 76871) 1 149 (-648) := checked (by decide +kernel)
private theorem p76871x0_1 : Sum (page 76871) 0 32 11979 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76871x1_2 : Sum (page 76871) 32 32 (-9634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76871x2_3 : Sum (page 76871) 64 21 2774 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76871x1_3 : Sum (page 76871) 32 53 (-6860) := join (a:=32) (n:=32) (m:=21) (z:=(-9634)) (w:=2774) p76871x1_2 p76871x2_3
private theorem p76871x0_3 : Sum (page 76871) 0 85 5119 := join (a:=0) (n:=32) (m:=53) (z:=11979) (w:=(-6860)) p76871x0_1 p76871x1_3
private theorem r76871 : Mixed 76871 76872 := rect_one (certify (K:=149) (blocks:=85) (s:=(-648)) (t:=5119) (by decide +kernel) s76871x0_1 p76871x0_3 (by decide +kernel))
private theorem g76871 : Mixed 76872 76873 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s76873x0_1 : Sum (candidate 76873) 1 149 (-634) := checked (by decide +kernel)
private theorem p76873x0_1 : Sum (page 76873) 0 32 11977 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76873x1_2 : Sum (page 76873) 32 32 (-9647) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76873x2_3 : Sum (page 76873) 64 21 2775 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76873x1_3 : Sum (page 76873) 32 53 (-6872) := join (a:=32) (n:=32) (m:=21) (z:=(-9647)) (w:=2775) p76873x1_2 p76873x2_3
private theorem p76873x0_3 : Sum (page 76873) 0 85 5105 := join (a:=0) (n:=32) (m:=53) (z:=11977) (w:=(-6872)) p76873x0_1 p76873x1_3
private theorem r76873 : Mixed 76873 76874 := rect_one (certify (K:=149) (blocks:=85) (s:=(-634)) (t:=5105) (by decide +kernel) s76873x0_1 p76873x0_3 (by decide +kernel))
private theorem g76873 : Mixed 76874 76883 := from_sparse (skip_interval (n:=9) (w:=0x20184016021d8100602) (by decide +kernel))
private theorem s76883x0_1 : Sum (candidate 76883) 1 149 (-627) := checked (by decide +kernel)
private theorem p76883x0_1 : Sum (page 76883) 0 32 11985 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76883x1_2 : Sum (page 76883) 32 32 (-9686) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76883x2_3 : Sum (page 76883) 64 21 2799 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76883x1_3 : Sum (page 76883) 32 53 (-6887) := join (a:=32) (n:=32) (m:=21) (z:=(-9686)) (w:=2799) p76883x1_2 p76883x2_3
private theorem p76883x0_3 : Sum (page 76883) 0 85 5098 := join (a:=0) (n:=32) (m:=53) (z:=11985) (w:=(-6887)) p76883x0_1 p76883x1_3
private theorem r76883 : Mixed 76883 76884 := rect_one (certify (K:=149) (blocks:=85) (s:=(-627)) (t:=5098) (by decide +kernel) s76883x0_1 p76883x0_3 (by decide +kernel))
private theorem g76883 : Mixed 76884 76907 := from_sparse (skip_interval (n:=23) (w:=0x812081a8081604018090620028080604088082e08048080a04) (by decide +kernel))
private theorem s76907x0_1 : Sum (candidate 76907) 1 149 (-605) := checked (by decide +kernel)
private theorem p76907x0_1 : Sum (page 76907) 0 32 11959 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76907x1_2 : Sum (page 76907) 32 32 (-9683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76907x2_3 : Sum (page 76907) 64 21 2800 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76907x1_3 : Sum (page 76907) 32 53 (-6883) := join (a:=32) (n:=32) (m:=21) (z:=(-9683)) (w:=2800) p76907x1_2 p76907x2_3
private theorem p76907x0_3 : Sum (page 76907) 0 85 5076 := join (a:=0) (n:=32) (m:=53) (z:=11959) (w:=(-6883)) p76907x0_1 p76907x1_3
private theorem r76907 : Mixed 76907 76908 := rect_one (certify (K:=149) (blocks:=85) (s:=(-605)) (t:=5076) (by decide +kernel) s76907x0_1 p76907x0_3 (by decide +kernel))
private theorem g76907 : Mixed 76908 76913 := from_sparse (skip_interval (n:=5) (w:=0x10018080e04) (by decide +kernel))
private theorem s76913x0_1 : Sum (candidate 76913) 1 149 (-601) := checked (by decide +kernel)
private theorem p76913x0_1 : Sum (page 76913) 0 32 11965 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76913x1_2 : Sum (page 76913) 32 32 (-9690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76913x2_3 : Sum (page 76913) 64 21 2797 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76913x1_3 : Sum (page 76913) 32 53 (-6893) := join (a:=32) (n:=32) (m:=21) (z:=(-9690)) (w:=2797) p76913x1_2 p76913x2_3
private theorem p76913x0_3 : Sum (page 76913) 0 85 5072 := join (a:=0) (n:=32) (m:=53) (z:=11965) (w:=(-6893)) p76913x0_1 p76913x1_3
private theorem r76913 : Mixed 76913 76914 := rect_one (certify (K:=149) (blocks:=85) (s:=(-601)) (t:=5072) (by decide +kernel) s76913x0_1 p76913x0_3 (by decide +kernel))
private theorem g76913 : Mixed 76914 76919 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s76919x0_1 : Sum (candidate 76919) 1 149 (-587) := checked (by decide +kernel)
private theorem p76919x0_1 : Sum (page 76919) 0 32 11975 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76919x1_2 : Sum (page 76919) 32 32 (-9700) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76919x2_3 : Sum (page 76919) 64 21 2783 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76919x1_3 : Sum (page 76919) 32 53 (-6917) := join (a:=32) (n:=32) (m:=21) (z:=(-9700)) (w:=2783) p76919x1_2 p76919x2_3
private theorem p76919x0_3 : Sum (page 76919) 0 85 5058 := join (a:=0) (n:=32) (m:=53) (z:=11975) (w:=(-6917)) p76919x0_1 p76919x1_3
private theorem r76919 : Mixed 76919 76920 := rect_one (certify (K:=149) (blocks:=85) (s:=(-587)) (t:=5058) (by decide +kernel) s76919x0_1 p76919x0_3 (by decide +kernel))
private theorem g76919 : Mixed 76920 76943 := from_sparse (skip_interval (n:=23) (w:=0x81204178080e0801808d6040980806801580832040d8081a08) (by decide +kernel))
private theorem s76943x0_1 : Sum (candidate 76943) 1 149 (-564) := checked (by decide +kernel)
private theorem p76943x0_1 : Sum (page 76943) 0 32 11947 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76943x1_2 : Sum (page 76943) 32 32 (-9682) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76943x2_3 : Sum (page 76943) 64 21 2770 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76943x1_3 : Sum (page 76943) 32 53 (-6912) := join (a:=32) (n:=32) (m:=21) (z:=(-9682)) (w:=2770) p76943x1_2 p76943x2_3
private theorem p76943x0_3 : Sum (page 76943) 0 85 5035 := join (a:=0) (n:=32) (m:=53) (z:=11947) (w:=(-6912)) p76943x0_1 p76943x1_3
private theorem r76943 : Mixed 76943 76944 := rect_one (certify (K:=149) (blocks:=85) (s:=(-564)) (t:=5035) (by decide +kernel) s76943x0_1 p76943x0_3 (by decide +kernel))
private theorem g76943 : Mixed 76944 76949 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s76949x0_1 : Sum (candidate 76949) 1 149 (-584) := checked (by decide +kernel)
private theorem p76949x0_1 : Sum (page 76949) 0 32 11943 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76949x1_2 : Sum (page 76949) 32 32 (-9643) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76949x2_3 : Sum (page 76949) 64 21 2755 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76949x1_3 : Sum (page 76949) 32 53 (-6888) := join (a:=32) (n:=32) (m:=21) (z:=(-9643)) (w:=2755) p76949x1_2 p76949x2_3
private theorem p76949x0_3 : Sum (page 76949) 0 85 5055 := join (a:=0) (n:=32) (m:=53) (z:=11943) (w:=(-6888)) p76949x0_1 p76949x1_3
private theorem r76949 : Mixed 76949 76950 := rect_one (certify (K:=149) (blocks:=85) (s:=(-584)) (t:=5055) (by decide +kernel) s76949x0_1 p76949x0_3 (by decide +kernel))
private theorem g76949 : Mixed 76950 76961 := from_sparse (skip_interval (n:=11) (w:=0x801202148100a02018200e02) (by decide +kernel))
private theorem s76961x0_1 : Sum (candidate 76961) 1 149 (-564) := checked (by decide +kernel)
private theorem p76961x0_1 : Sum (page 76961) 0 32 11943 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76961x1_2 : Sum (page 76961) 32 32 (-9633) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76961x2_3 : Sum (page 76961) 64 21 2725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76961x1_3 : Sum (page 76961) 32 53 (-6908) := join (a:=32) (n:=32) (m:=21) (z:=(-9633)) (w:=2725) p76961x1_2 p76961x2_3
private theorem p76961x0_3 : Sum (page 76961) 0 85 5035 := join (a:=0) (n:=32) (m:=53) (z:=11943) (w:=(-6908)) p76961x0_1 p76961x1_3
private theorem r76961 : Mixed 76961 76962 := rect_one (certify (K:=149) (blocks:=85) (s:=(-564)) (t:=5035) (by decide +kernel) s76961x0_1 p76961x0_3 (by decide +kernel))
private theorem g76961 : Mixed 76962 76963 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s76963x0_1 : Sum (candidate 76963) 1 149 (-580) := checked (by decide +kernel)
private theorem p76963x0_1 : Sum (page 76963) 0 32 11958 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76963x1_2 : Sum (page 76963) 32 32 (-9625) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76963x2_3 : Sum (page 76963) 64 21 2718 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76963x1_3 : Sum (page 76963) 32 53 (-6907) := join (a:=32) (n:=32) (m:=21) (z:=(-9625)) (w:=2718) p76963x1_2 p76963x2_3
private theorem p76963x0_3 : Sum (page 76963) 0 85 5051 := join (a:=0) (n:=32) (m:=53) (z:=11958) (w:=(-6907)) p76963x0_1 p76963x1_3
private theorem r76963 : Mixed 76963 76964 := rect_one (certify (K:=149) (blocks:=85) (s:=(-580)) (t:=5051) (by decide +kernel) s76963x0_1 p76963x0_3 (by decide +kernel))
private theorem g76963 : Mixed 76964 76991 := from_sparse (skip_interval (n:=27) (w:=0x80604538080a08018082e041880836100c8081a04018082608058080604) (by decide +kernel))
private theorem s76991x0_1 : Sum (candidate 76991) 1 149 (-494) := checked (by decide +kernel)
private theorem p76991x0_1 : Sum (page 76991) 0 32 11921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76991x1_2 : Sum (page 76991) 32 32 (-9652) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76991x2_3 : Sum (page 76991) 64 21 2696 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p76991x1_3 : Sum (page 76991) 32 53 (-6956) := join (a:=32) (n:=32) (m:=21) (z:=(-9652)) (w:=2696) p76991x1_2 p76991x2_3
private theorem p76991x0_3 : Sum (page 76991) 0 85 4965 := join (a:=0) (n:=32) (m:=53) (z:=11921) (w:=(-6956)) p76991x0_1 p76991x1_3
private theorem r76991 : Mixed 76991 76992 := rect_one (certify (K:=149) (blocks:=85) (s:=(-494)) (t:=4965) (by decide +kernel) s76991x0_1 p76991x0_3 (by decide +kernel))
private theorem g76991 : Mixed 76992 77003 := from_sparse (skip_interval (n:=11) (w:=0x80608068084a04048080e40) (by decide +kernel))
private theorem s77003x0_1 : Sum (candidate 77003) 1 149 (-505) := checked (by decide +kernel)
private theorem p77003x0_1 : Sum (page 77003) 0 32 11974 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77003x1_2 : Sum (page 77003) 32 32 (-9689) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77003x2_3 : Sum (page 77003) 64 21 2691 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77003x1_3 : Sum (page 77003) 32 53 (-6998) := join (a:=32) (n:=32) (m:=21) (z:=(-9689)) (w:=2691) p77003x1_2 p77003x2_3
private theorem p77003x0_3 : Sum (page 77003) 0 85 4976 := join (a:=0) (n:=32) (m:=53) (z:=11974) (w:=(-6998)) p77003x0_1 p77003x1_3
private theorem r77003 : Mixed 77003 77004 := rect_one (certify (K:=149) (blocks:=85) (s:=(-505)) (t:=4976) (by decide +kernel) s77003x0_1 p77003x0_3 (by decide +kernel))
private theorem g77003 : Mixed 77004 77017 := from_sparse (skip_interval (n:=13) (w:=0x8028081204058086a10018080a04) (by decide +kernel))
private theorem s77017x0_1 : Sum (candidate 77017) 1 149 (-529) := checked (by decide +kernel)
private theorem p77017x0_1 : Sum (page 77017) 0 32 11952 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77017x1_2 : Sum (page 77017) 32 32 (-9678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77017x2_3 : Sum (page 77017) 64 21 2726 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77017x1_3 : Sum (page 77017) 32 53 (-6952) := join (a:=32) (n:=32) (m:=21) (z:=(-9678)) (w:=2726) p77017x1_2 p77017x2_3
private theorem p77017x0_3 : Sum (page 77017) 0 85 5000 := join (a:=0) (n:=32) (m:=53) (z:=11952) (w:=(-6952)) p77017x0_1 p77017x1_3
private theorem r77017 : Mixed 77017 77018 := rect_one (certify (K:=149) (blocks:=85) (s:=(-529)) (t:=5000) (by decide +kernel) s77017x0_1 p77017x0_3 (by decide +kernel))
private theorem g77017 : Mixed 77018 77023 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s77023x0_1 : Sum (candidate 77023) 1 149 (-559) := checked (by decide +kernel)
private theorem p77023x0_1 : Sum (page 77023) 0 32 11966 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77023x1_2 : Sum (page 77023) 32 32 (-9664) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77023x2_3 : Sum (page 77023) 64 21 2728 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77023x1_3 : Sum (page 77023) 32 53 (-6936) := join (a:=32) (n:=32) (m:=21) (z:=(-9664)) (w:=2728) p77023x1_2 p77023x2_3
private theorem p77023x0_3 : Sum (page 77023) 0 85 5030 := join (a:=0) (n:=32) (m:=53) (z:=11966) (w:=(-6936)) p77023x0_1 p77023x1_3
private theorem r77023 : Mixed 77023 77024 := rect_one (certify (K:=149) (blocks:=85) (s:=(-559)) (t:=5030) (by decide +kernel) s77023x0_1 p77023x0_3 (by decide +kernel))
private theorem g77023 : Mixed 77024 77029 := from_sparse (skip_interval (n:=5) (w:=0x4088080620) (by decide +kernel))
private theorem s77029x0_1 : Sum (candidate 77029) 1 149 (-572) := checked (by decide +kernel)
private theorem p77029x0_1 : Sum (page 77029) 0 32 11952 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77029x1_2 : Sum (page 77029) 32 32 (-9652) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77029x2_3 : Sum (page 77029) 64 21 2743 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77029x1_3 : Sum (page 77029) 32 53 (-6909) := join (a:=32) (n:=32) (m:=21) (z:=(-9652)) (w:=2743) p77029x1_2 p77029x2_3
private theorem p77029x0_3 : Sum (page 77029) 0 85 5043 := join (a:=0) (n:=32) (m:=53) (z:=11952) (w:=(-6909)) p77029x0_1 p77029x1_3
private theorem r77029 : Mixed 77029 77030 := rect_one (certify (K:=149) (blocks:=85) (s:=(-572)) (t:=5043) (by decide +kernel) s77029x0_1 p77029x0_3 (by decide +kernel))
private theorem g77029 : Mixed 77030 77041 := from_sparse (skip_interval (n:=11) (w:=0x405202018100a0205821e602) (by decide +kernel))
private theorem s77041x0_1 : Sum (candidate 77041) 1 149 (-554) := checked (by decide +kernel)
private theorem p77041x0_1 : Sum (page 77041) 0 32 11934 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77041x1_2 : Sum (page 77041) 32 32 (-9632) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77041x2_3 : Sum (page 77041) 64 21 2723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77041x1_3 : Sum (page 77041) 32 53 (-6909) := join (a:=32) (n:=32) (m:=21) (z:=(-9632)) (w:=2723) p77041x1_2 p77041x2_3
private theorem p77041x0_3 : Sum (page 77041) 0 85 5025 := join (a:=0) (n:=32) (m:=53) (z:=11934) (w:=(-6909)) p77041x0_1 p77041x1_3
private theorem r77041 : Mixed 77041 77042 := rect_one (certify (K:=149) (blocks:=85) (s:=(-554)) (t:=5025) (by decide +kernel) s77041x0_1 p77041x0_3 (by decide +kernel))
private theorem g77041 : Mixed 77042 77047 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s77047x0_1 : Sum (candidate 77047) 1 149 (-605) := checked (by decide +kernel)
private theorem p77047x0_1 : Sum (page 77047) 0 32 11953 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77047x1_2 : Sum (page 77047) 32 32 (-9595) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77047x2_3 : Sum (page 77047) 64 21 2718 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77047x1_3 : Sum (page 77047) 32 53 (-6877) := join (a:=32) (n:=32) (m:=21) (z:=(-9595)) (w:=2718) p77047x1_2 p77047x2_3
private theorem p77047x0_3 : Sum (page 77047) 0 85 5076 := join (a:=0) (n:=32) (m:=53) (z:=11953) (w:=(-6877)) p77047x0_1 p77047x1_3
private theorem r77047 : Mixed 77047 77048 := rect_one (certify (K:=149) (blocks:=85) (s:=(-605)) (t:=5076) (by decide +kernel) s77047x0_1 p77047x0_3 (by decide +kernel))
private theorem g77047 : Mixed 77048 77069 := from_sparse (skip_interval (n:=21) (w:=0x4048080a0803808060483809f700018083a04068081208) (by decide +kernel))
private theorem s77069x0_1 : Sum (candidate 77069) 1 149 (-625) := checked (by decide +kernel)
private theorem p77069x0_1 : Sum (page 77069) 0 32 11958 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77069x1_2 : Sum (page 77069) 32 32 (-9607) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77069x2_3 : Sum (page 77069) 64 21 2745 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77069x1_3 : Sum (page 77069) 32 53 (-6862) := join (a:=32) (n:=32) (m:=21) (z:=(-9607)) (w:=2745) p77069x1_2 p77069x2_3
private theorem p77069x0_3 : Sum (page 77069) 0 85 5096 := join (a:=0) (n:=32) (m:=53) (z:=11958) (w:=(-6862)) p77069x0_1 p77069x1_3
private theorem r77069 : Mixed 77069 77070 := rect_one (certify (K:=149) (blocks:=85) (s:=(-625)) (t:=5096) (by decide +kernel) s77069x0_1 p77069x0_3 (by decide +kernel))
private theorem g77069 : Mixed 77070 77081 := from_sparse (skip_interval (n:=11) (w:=0x200602188103202018404a02) (by decide +kernel))
private theorem s77081x0_1 : Sum (candidate 77081) 1 149 (-629) := checked (by decide +kernel)
private theorem p77081x0_1 : Sum (page 77081) 0 32 11987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77081x1_2 : Sum (page 77081) 32 32 (-9605) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77081x2_3 : Sum (page 77081) 64 21 2718 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77081x1_3 : Sum (page 77081) 32 53 (-6887) := join (a:=32) (n:=32) (m:=21) (z:=(-9605)) (w:=2718) p77081x1_2 p77081x2_3
private theorem p77081x0_3 : Sum (page 77081) 0 85 5100 := join (a:=0) (n:=32) (m:=53) (z:=11987) (w:=(-6887)) p77081x0_1 p77081x1_3
private theorem r77081 : Mixed 77081 77082 := rect_one (certify (K:=149) (blocks:=85) (s:=(-629)) (t:=5100) (by decide +kernel) s77081x0_1 p77081x0_3 (by decide +kernel))
private theorem g77081 : Mixed 77082 77093 := from_sparse (skip_interval (n:=11) (w:=0x1006023f8813a020d8102602) (by decide +kernel))
private theorem s77093x0_1 : Sum (candidate 77093) 1 149 (-612) := checked (by decide +kernel)
private theorem p77093x0_1 : Sum (page 77093) 0 32 11926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77093x1_2 : Sum (page 77093) 32 32 (-9587) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77093x2_3 : Sum (page 77093) 64 21 2744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77093x1_3 : Sum (page 77093) 32 53 (-6843) := join (a:=32) (n:=32) (m:=21) (z:=(-9587)) (w:=2744) p77093x1_2 p77093x2_3
private theorem p77093x0_3 : Sum (page 77093) 0 85 5083 := join (a:=0) (n:=32) (m:=53) (z:=11926) (w:=(-6843)) p77093x0_1 p77093x1_3
private theorem r77093 : Mixed 77093 77094 := rect_one (certify (K:=149) (blocks:=85) (s:=(-612)) (t:=5083) (by decide +kernel) s77093x0_1 p77093x0_3 (by decide +kernel))
private theorem g77093 : Mixed 77094 77101 := from_sparse (skip_interval (n:=7) (w:=0x101602018200a02) (by decide +kernel))
private theorem s77101x0_1 : Sum (candidate 77101) 1 149 (-587) := checked (by decide +kernel)
private theorem p77101x0_1 : Sum (page 77101) 0 32 11901 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77101x1_2 : Sum (page 77101) 32 32 (-9591) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77101x2_3 : Sum (page 77101) 64 21 2748 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77101x1_3 : Sum (page 77101) 32 53 (-6843) := join (a:=32) (n:=32) (m:=21) (z:=(-9591)) (w:=2748) p77101x1_2 p77101x2_3
private theorem p77101x0_3 : Sum (page 77101) 0 85 5058 := join (a:=0) (n:=32) (m:=53) (z:=11901) (w:=(-6843)) p77101x0_1 p77101x1_3
private theorem r77101 : Mixed 77101 77102 := rect_one (certify (K:=149) (blocks:=85) (s:=(-587)) (t:=5058) (by decide +kernel) s77101x0_1 p77101x0_3 (by decide +kernel))
private theorem g77101 : Mixed 77102 77137 := from_sparse (skip_interval (n:=35) (w:=0x400a020181112020682006023e811d202049000e022181006021d8203a0201810a602028401202) (by decide +kernel))
private theorem s77137x0_1 : Sum (candidate 77137) 1 148 (-560) := checked (by decide +kernel)
private theorem p77137x0_1 : Sum (page 77137) 0 32 11926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77137x1_2 : Sum (page 77137) 32 32 (-9679) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77137x2_3 : Sum (page 77137) 64 21 2754 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77137x1_3 : Sum (page 77137) 32 53 (-6925) := join (a:=32) (n:=32) (m:=21) (z:=(-9679)) (w:=2754) p77137x1_2 p77137x2_3
private theorem p77137x0_3 : Sum (page 77137) 0 85 5001 := join (a:=0) (n:=32) (m:=53) (z:=11926) (w:=(-6925)) p77137x0_1 p77137x1_3
private theorem r77137 : Mixed 77137 77138 := rect_one (certify (K:=148) (blocks:=85) (s:=(-560)) (t:=5001) (by decide +kernel) s77137x0_1 p77137x0_3 (by decide +kernel))
private theorem g77137 : Mixed 77138 77141 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s77141x0_1 : Sum (candidate 77141) 1 148 (-560) := checked (by decide +kernel)
private theorem p77141x0_1 : Sum (page 77141) 0 32 11927 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77141x1_2 : Sum (page 77141) 32 32 (-9682) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77141x2_3 : Sum (page 77141) 64 21 2756 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77141x1_3 : Sum (page 77141) 32 53 (-6926) := join (a:=32) (n:=32) (m:=21) (z:=(-9682)) (w:=2756) p77141x1_2 p77141x2_3
private theorem p77141x0_3 : Sum (page 77141) 0 85 5001 := join (a:=0) (n:=32) (m:=53) (z:=11927) (w:=(-6926)) p77141x0_1 p77141x1_3
private theorem r77141 : Mixed 77141 77142 := rect_one (certify (K:=148) (blocks:=85) (s:=(-560)) (t:=5001) (by decide +kernel) s77141x0_1 p77141x0_3 (by decide +kernel))
private theorem g77141 : Mixed 77142 77153 := from_sparse (skip_interval (n:=11) (w:=0x800602598100e02018201602) (by decide +kernel))
private theorem s77153x0_1 : Sum (candidate 77153) 1 148 (-567) := checked (by decide +kernel)
private theorem p77153x0_1 : Sum (page 77153) 0 32 11952 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77153x1_2 : Sum (page 77153) 32 32 (-9680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77153x2_3 : Sum (page 77153) 64 21 2736 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77153x1_3 : Sum (page 77153) 32 53 (-6944) := join (a:=32) (n:=32) (m:=21) (z:=(-9680)) (w:=2736) p77153x1_2 p77153x2_3
private theorem p77153x0_3 : Sum (page 77153) 0 85 5008 := join (a:=0) (n:=32) (m:=53) (z:=11952) (w:=(-6944)) p77153x0_1 p77153x1_3
private theorem r77153 : Mixed 77153 77154 := rect_one (certify (K:=148) (blocks:=85) (s:=(-567)) (t:=5008) (by decide +kernel) s77153x0_1 p77153x0_3 (by decide +kernel))
private theorem g77153 : Mixed 77154 77167 := from_sparse (skip_interval (n:=13) (w:=0x2028100602038202602048100a02) (by decide +kernel))
private theorem s77167x0_1 : Sum (candidate 77167) 1 148 (-597) := checked (by decide +kernel)
private theorem p77167x0_1 : Sum (page 77167) 0 32 11931 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77167x1_2 : Sum (page 77167) 32 32 (-9642) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77167x2_3 : Sum (page 77167) 64 21 2749 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p77167x1_3 : Sum (page 77167) 32 53 (-6893) := join (a:=32) (n:=32) (m:=21) (z:=(-9642)) (w:=2749) p77167x1_2 p77167x2_3
private theorem p77167x0_3 : Sum (page 77167) 0 85 5038 := join (a:=0) (n:=32) (m:=53) (z:=11931) (w:=(-6893)) p77167x0_1 p77167x1_3
private theorem r77167 : Mixed 77167 77168 := rect_one (certify (K:=148) (blocks:=85) (s:=(-597)) (t:=5038) (by decide +kernel) s77167x0_1 p77167x0_3 (by decide +kernel))
private theorem g77167 : Mixed 77168 77171 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem h0_1 : Mixed 76603 76604 := r76603
private theorem h1_2 : Mixed 76604 76607 := g76603
private theorem h2_3 : Mixed 76607 76608 := r76607
private theorem h1_3 : Mixed 76604 76608 := mixed_join (b:=76607) h1_2 h2_3
private theorem h0_3 : Mixed 76603 76608 := mixed_join (b:=76604) h0_1 h1_3
private theorem h3_4 : Mixed 76608 76631 := g76607
private theorem h4_5 : Mixed 76631 76632 := r76631
private theorem h5_6 : Mixed 76632 76649 := g76631
private theorem h4_6 : Mixed 76631 76649 := mixed_join (b:=76632) h4_5 h5_6
private theorem h3_6 : Mixed 76608 76649 := mixed_join (b:=76631) h3_4 h4_6
private theorem h0_6 : Mixed 76603 76649 := mixed_join (b:=76608) h0_3 h3_6
private theorem h6_7 : Mixed 76649 76650 := r76649
private theorem h7_8 : Mixed 76650 76651 := g76649
private theorem h8_9 : Mixed 76651 76652 := r76651
private theorem h7_9 : Mixed 76650 76652 := mixed_join (b:=76651) h7_8 h8_9
private theorem h6_9 : Mixed 76649 76652 := mixed_join (b:=76650) h6_7 h7_9
private theorem h9_10 : Mixed 76652 76667 := g76651
private theorem h10_11 : Mixed 76667 76668 := r76667
private theorem h11_12 : Mixed 76668 76673 := g76667
private theorem h10_12 : Mixed 76667 76673 := mixed_join (b:=76668) h10_11 h11_12
private theorem h9_12 : Mixed 76652 76673 := mixed_join (b:=76667) h9_10 h10_12
private theorem h6_12 : Mixed 76649 76673 := mixed_join (b:=76652) h6_9 h9_12
private theorem h0_12 : Mixed 76603 76673 := mixed_join (b:=76649) h0_6 h6_12
private theorem h12_13 : Mixed 76673 76674 := r76673
private theorem h13_14 : Mixed 76674 76679 := g76673
private theorem h14_15 : Mixed 76679 76680 := r76679
private theorem h13_15 : Mixed 76674 76680 := mixed_join (b:=76679) h13_14 h14_15
private theorem h12_15 : Mixed 76673 76680 := mixed_join (b:=76674) h12_13 h13_15
private theorem h15_16 : Mixed 76680 76697 := g76679
private theorem h16_17 : Mixed 76697 76698 := r76697
private theorem h17_18 : Mixed 76698 76717 := g76697
private theorem h16_18 : Mixed 76697 76717 := mixed_join (b:=76698) h16_17 h17_18
private theorem h15_18 : Mixed 76680 76717 := mixed_join (b:=76697) h15_16 h16_18
private theorem h12_18 : Mixed 76673 76717 := mixed_join (b:=76680) h12_15 h15_18
private theorem h18_19 : Mixed 76717 76718 := r76717
private theorem h19_20 : Mixed 76718 76729 := g76717
private theorem h20_21 : Mixed 76729 76730 := r76729
private theorem h19_21 : Mixed 76718 76730 := mixed_join (b:=76729) h19_20 h20_21
private theorem h18_21 : Mixed 76717 76730 := mixed_join (b:=76718) h18_19 h19_21
private theorem h21_22 : Mixed 76730 76733 := g76729
private theorem h22_23 : Mixed 76733 76734 := r76733
private theorem h23_24 : Mixed 76734 76753 := g76733
private theorem h22_24 : Mixed 76733 76753 := mixed_join (b:=76734) h22_23 h23_24
private theorem h21_24 : Mixed 76730 76753 := mixed_join (b:=76733) h21_22 h22_24
private theorem h18_24 : Mixed 76717 76753 := mixed_join (b:=76730) h18_21 h21_24
private theorem h12_24 : Mixed 76673 76753 := mixed_join (b:=76717) h12_18 h18_24
private theorem h0_24 : Mixed 76603 76753 := mixed_join (b:=76673) h0_12 h12_24
private theorem h24_25 : Mixed 76753 76754 := r76753
private theorem h25_26 : Mixed 76754 76757 := g76753
private theorem h26_27 : Mixed 76757 76758 := r76757
private theorem h25_27 : Mixed 76754 76758 := mixed_join (b:=76757) h25_26 h26_27
private theorem h24_27 : Mixed 76753 76758 := mixed_join (b:=76754) h24_25 h25_27
private theorem h27_28 : Mixed 76758 76771 := g76757
private theorem h28_29 : Mixed 76771 76772 := r76771
private theorem h29_30 : Mixed 76772 76777 := g76771
private theorem h28_30 : Mixed 76771 76777 := mixed_join (b:=76772) h28_29 h29_30
private theorem h27_30 : Mixed 76758 76777 := mixed_join (b:=76771) h27_28 h28_30
private theorem h24_30 : Mixed 76753 76777 := mixed_join (b:=76758) h24_27 h27_30
private theorem h30_31 : Mixed 76777 76778 := r76777
private theorem h31_32 : Mixed 76778 76781 := g76777
private theorem h32_33 : Mixed 76781 76782 := r76781
private theorem h31_33 : Mixed 76778 76782 := mixed_join (b:=76781) h31_32 h32_33
private theorem h30_33 : Mixed 76777 76782 := mixed_join (b:=76778) h30_31 h31_33
private theorem h33_34 : Mixed 76782 76801 := g76781
private theorem h34_35 : Mixed 76801 76802 := r76801
private theorem h35_36 : Mixed 76802 76819 := g76801
private theorem h34_36 : Mixed 76801 76819 := mixed_join (b:=76802) h34_35 h35_36
private theorem h33_36 : Mixed 76782 76819 := mixed_join (b:=76801) h33_34 h34_36
private theorem h30_36 : Mixed 76777 76819 := mixed_join (b:=76782) h30_33 h33_36
private theorem h24_36 : Mixed 76753 76819 := mixed_join (b:=76777) h24_30 h30_36
private theorem h36_37 : Mixed 76819 76820 := r76819
private theorem h37_38 : Mixed 76820 76829 := g76819
private theorem h38_39 : Mixed 76829 76830 := r76829
private theorem h37_39 : Mixed 76820 76830 := mixed_join (b:=76829) h37_38 h38_39
private theorem h36_39 : Mixed 76819 76830 := mixed_join (b:=76820) h36_37 h37_39
private theorem h39_40 : Mixed 76830 76831 := g76829
private theorem h40_41 : Mixed 76831 76832 := r76831
private theorem h41_42 : Mixed 76832 76837 := g76831
private theorem h40_42 : Mixed 76831 76837 := mixed_join (b:=76832) h40_41 h41_42
private theorem h39_42 : Mixed 76830 76837 := mixed_join (b:=76831) h39_40 h40_42
private theorem h36_42 : Mixed 76819 76837 := mixed_join (b:=76830) h36_39 h39_42
private theorem h42_43 : Mixed 76837 76838 := r76837
private theorem h43_44 : Mixed 76838 76847 := g76837
private theorem h44_45 : Mixed 76847 76848 := r76847
private theorem h43_45 : Mixed 76838 76848 := mixed_join (b:=76847) h43_44 h44_45
private theorem h42_45 : Mixed 76837 76848 := mixed_join (b:=76838) h42_43 h43_45
private theorem h45_46 : Mixed 76848 76871 := g76847
private theorem h46_47 : Mixed 76871 76872 := r76871
private theorem h47_48 : Mixed 76872 76873 := g76871
private theorem h46_48 : Mixed 76871 76873 := mixed_join (b:=76872) h46_47 h47_48
private theorem h45_48 : Mixed 76848 76873 := mixed_join (b:=76871) h45_46 h46_48
private theorem h42_48 : Mixed 76837 76873 := mixed_join (b:=76848) h42_45 h45_48
private theorem h36_48 : Mixed 76819 76873 := mixed_join (b:=76837) h36_42 h42_48
private theorem h24_48 : Mixed 76753 76873 := mixed_join (b:=76819) h24_36 h36_48
private theorem h0_48 : Mixed 76603 76873 := mixed_join (b:=76753) h0_24 h24_48
private theorem h48_49 : Mixed 76873 76874 := r76873
private theorem h49_50 : Mixed 76874 76883 := g76873
private theorem h50_51 : Mixed 76883 76884 := r76883
private theorem h49_51 : Mixed 76874 76884 := mixed_join (b:=76883) h49_50 h50_51
private theorem h48_51 : Mixed 76873 76884 := mixed_join (b:=76874) h48_49 h49_51
private theorem h51_52 : Mixed 76884 76907 := g76883
private theorem h52_53 : Mixed 76907 76908 := r76907
private theorem h53_54 : Mixed 76908 76913 := g76907
private theorem h52_54 : Mixed 76907 76913 := mixed_join (b:=76908) h52_53 h53_54
private theorem h51_54 : Mixed 76884 76913 := mixed_join (b:=76907) h51_52 h52_54
private theorem h48_54 : Mixed 76873 76913 := mixed_join (b:=76884) h48_51 h51_54
private theorem h54_55 : Mixed 76913 76914 := r76913
private theorem h55_56 : Mixed 76914 76919 := g76913
private theorem h56_57 : Mixed 76919 76920 := r76919
private theorem h55_57 : Mixed 76914 76920 := mixed_join (b:=76919) h55_56 h56_57
private theorem h54_57 : Mixed 76913 76920 := mixed_join (b:=76914) h54_55 h55_57
private theorem h57_58 : Mixed 76920 76943 := g76919
private theorem h58_59 : Mixed 76943 76944 := r76943
private theorem h59_60 : Mixed 76944 76949 := g76943
private theorem h58_60 : Mixed 76943 76949 := mixed_join (b:=76944) h58_59 h59_60
private theorem h57_60 : Mixed 76920 76949 := mixed_join (b:=76943) h57_58 h58_60
private theorem h54_60 : Mixed 76913 76949 := mixed_join (b:=76920) h54_57 h57_60
private theorem h48_60 : Mixed 76873 76949 := mixed_join (b:=76913) h48_54 h54_60
private theorem h60_61 : Mixed 76949 76950 := r76949
private theorem h61_62 : Mixed 76950 76961 := g76949
private theorem h62_63 : Mixed 76961 76962 := r76961
private theorem h61_63 : Mixed 76950 76962 := mixed_join (b:=76961) h61_62 h62_63
private theorem h60_63 : Mixed 76949 76962 := mixed_join (b:=76950) h60_61 h61_63
private theorem h63_64 : Mixed 76962 76963 := g76961
private theorem h64_65 : Mixed 76963 76964 := r76963
private theorem h65_66 : Mixed 76964 76991 := g76963
private theorem h64_66 : Mixed 76963 76991 := mixed_join (b:=76964) h64_65 h65_66
private theorem h63_66 : Mixed 76962 76991 := mixed_join (b:=76963) h63_64 h64_66
private theorem h60_66 : Mixed 76949 76991 := mixed_join (b:=76962) h60_63 h63_66
private theorem h66_67 : Mixed 76991 76992 := r76991
private theorem h67_68 : Mixed 76992 77003 := g76991
private theorem h68_69 : Mixed 77003 77004 := r77003
private theorem h67_69 : Mixed 76992 77004 := mixed_join (b:=77003) h67_68 h68_69
private theorem h66_69 : Mixed 76991 77004 := mixed_join (b:=76992) h66_67 h67_69
private theorem h69_70 : Mixed 77004 77017 := g77003
private theorem h70_71 : Mixed 77017 77018 := r77017
private theorem h71_72 : Mixed 77018 77023 := g77017
private theorem h70_72 : Mixed 77017 77023 := mixed_join (b:=77018) h70_71 h71_72
private theorem h69_72 : Mixed 77004 77023 := mixed_join (b:=77017) h69_70 h70_72
private theorem h66_72 : Mixed 76991 77023 := mixed_join (b:=77004) h66_69 h69_72
private theorem h60_72 : Mixed 76949 77023 := mixed_join (b:=76991) h60_66 h66_72
private theorem h48_72 : Mixed 76873 77023 := mixed_join (b:=76949) h48_60 h60_72
private theorem h72_73 : Mixed 77023 77024 := r77023
private theorem h73_74 : Mixed 77024 77029 := g77023
private theorem h74_75 : Mixed 77029 77030 := r77029
private theorem h73_75 : Mixed 77024 77030 := mixed_join (b:=77029) h73_74 h74_75
private theorem h72_75 : Mixed 77023 77030 := mixed_join (b:=77024) h72_73 h73_75
private theorem h75_76 : Mixed 77030 77041 := g77029
private theorem h76_77 : Mixed 77041 77042 := r77041
private theorem h77_78 : Mixed 77042 77047 := g77041
private theorem h76_78 : Mixed 77041 77047 := mixed_join (b:=77042) h76_77 h77_78
private theorem h75_78 : Mixed 77030 77047 := mixed_join (b:=77041) h75_76 h76_78
private theorem h72_78 : Mixed 77023 77047 := mixed_join (b:=77030) h72_75 h75_78
private theorem h78_79 : Mixed 77047 77048 := r77047
private theorem h79_80 : Mixed 77048 77069 := g77047
private theorem h80_81 : Mixed 77069 77070 := r77069
private theorem h79_81 : Mixed 77048 77070 := mixed_join (b:=77069) h79_80 h80_81
private theorem h78_81 : Mixed 77047 77070 := mixed_join (b:=77048) h78_79 h79_81
private theorem h81_82 : Mixed 77070 77081 := g77069
private theorem h82_83 : Mixed 77081 77082 := r77081
private theorem h83_84 : Mixed 77082 77093 := g77081
private theorem h82_84 : Mixed 77081 77093 := mixed_join (b:=77082) h82_83 h83_84
private theorem h81_84 : Mixed 77070 77093 := mixed_join (b:=77081) h81_82 h82_84
private theorem h78_84 : Mixed 77047 77093 := mixed_join (b:=77070) h78_81 h81_84
private theorem h72_84 : Mixed 77023 77093 := mixed_join (b:=77047) h72_78 h78_84
private theorem h84_85 : Mixed 77093 77094 := r77093
private theorem h85_86 : Mixed 77094 77101 := g77093
private theorem h86_87 : Mixed 77101 77102 := r77101
private theorem h85_87 : Mixed 77094 77102 := mixed_join (b:=77101) h85_86 h86_87
private theorem h84_87 : Mixed 77093 77102 := mixed_join (b:=77094) h84_85 h85_87
private theorem h87_88 : Mixed 77102 77137 := g77101
private theorem h88_89 : Mixed 77137 77138 := r77137
private theorem h89_90 : Mixed 77138 77141 := g77137
private theorem h88_90 : Mixed 77137 77141 := mixed_join (b:=77138) h88_89 h89_90
private theorem h87_90 : Mixed 77102 77141 := mixed_join (b:=77137) h87_88 h88_90
private theorem h84_90 : Mixed 77093 77141 := mixed_join (b:=77102) h84_87 h87_90
private theorem h90_91 : Mixed 77141 77142 := r77141
private theorem h91_92 : Mixed 77142 77153 := g77141
private theorem h92_93 : Mixed 77153 77154 := r77153
private theorem h91_93 : Mixed 77142 77154 := mixed_join (b:=77153) h91_92 h92_93
private theorem h90_93 : Mixed 77141 77154 := mixed_join (b:=77142) h90_91 h91_93
private theorem h93_94 : Mixed 77154 77167 := g77153
private theorem h94_95 : Mixed 77167 77168 := r77167
private theorem h95_96 : Mixed 77168 77171 := g77167
private theorem h94_96 : Mixed 77167 77171 := mixed_join (b:=77168) h94_95 h95_96
private theorem h93_96 : Mixed 77154 77171 := mixed_join (b:=77167) h93_94 h94_96
private theorem h90_96 : Mixed 77141 77171 := mixed_join (b:=77154) h90_93 h93_96
private theorem h84_96 : Mixed 77093 77171 := mixed_join (b:=77141) h84_90 h90_96
private theorem h72_96 : Mixed 77023 77171 := mixed_join (b:=77093) h72_84 h84_96
private theorem h48_96 : Mixed 76873 77171 := mixed_join (b:=77023) h48_72 h72_96
private theorem h0_96 : Mixed 76603 77171 := mixed_join (b:=76873) h0_48 h48_96
public theorem rows : Mixed 76603 77171 := h0_96
end ButheNumeric.Rect.RectGroup159
