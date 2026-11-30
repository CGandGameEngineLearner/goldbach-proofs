module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup248
private theorem s125651x0_1 : Sum (candidate 125651) 1 116 169 := checked (by decide +kernel)
private theorem p125651x0_1 : Sum (page 125651) 0 32 7294 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125651x1_2 : Sum (page 125651) 32 32 (-5888) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125651x2_3 : Sum (page 125651) 64 3 3994 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125651x1_3 : Sum (page 125651) 32 35 (-1894) := join (a:=32) (n:=32) (m:=3) (z:=(-5888)) (w:=3994) p125651x1_2 p125651x2_3
private theorem p125651x0_3 : Sum (page 125651) 0 67 5400 := join (a:=0) (n:=32) (m:=35) (z:=7294) (w:=(-1894)) p125651x0_1 p125651x1_3
private theorem r125651 : Mixed 125651 125652 := rect_one (certify (K:=116) (blocks:=67) (s:=169) (t:=5400) (by decide +kernel) s125651x0_1 p125651x0_3 (by decide +kernel))
private theorem g125651 : Mixed 125652 125659 := from_sparse (skip_interval (n:=7) (w:=0x80e08018081604) (by decide +kernel))
private theorem s125659x0_1 : Sum (candidate 125659) 1 115 103 := checked (by decide +kernel)
private theorem p125659x0_1 : Sum (page 125659) 0 32 7297 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125659x1_2 : Sum (page 125659) 32 32 (-5867) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125659x2_3 : Sum (page 125659) 64 3 3988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125659x1_3 : Sum (page 125659) 32 35 (-1879) := join (a:=32) (n:=32) (m:=3) (z:=(-5867)) (w:=3988) p125659x1_2 p125659x2_3
private theorem p125659x0_3 : Sum (page 125659) 0 67 5418 := join (a:=0) (n:=32) (m:=35) (z:=7297) (w:=(-1879)) p125659x0_1 p125659x1_3
private theorem r125659 : Mixed 125659 125660 := rect_one (certify (K:=115) (blocks:=67) (s:=103) (t:=5418) (by decide +kernel) s125659x0_1 p125659x0_3 (by decide +kernel))
private theorem g125659 : Mixed 125660 125669 := from_sparse (skip_interval (n:=9) (w:=0x4048080a201a8080604) (by decide +kernel))
private theorem s125669x0_1 : Sum (candidate 125669) 1 115 97 := checked (by decide +kernel)
private theorem p125669x0_1 : Sum (page 125669) 0 32 7291 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125669x1_2 : Sum (page 125669) 32 32 (-5855) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125669x2_3 : Sum (page 125669) 64 3 3988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125669x1_3 : Sum (page 125669) 32 35 (-1867) := join (a:=32) (n:=32) (m:=3) (z:=(-5855)) (w:=3988) p125669x1_2 p125669x2_3
private theorem p125669x0_3 : Sum (page 125669) 0 67 5424 := join (a:=0) (n:=32) (m:=35) (z:=7291) (w:=(-1867)) p125669x0_1 p125669x1_3
private theorem r125669 : Mixed 125669 125670 := rect_one (certify (K:=115) (blocks:=67) (s:=97) (t:=5424) (by decide +kernel) s125669x0_1 p125669x0_3 (by decide +kernel))
private theorem g125669 : Mixed 125670 125683 := from_sparse (skip_interval (n:=13) (w:=0x2088400602368103202018200e02) (by decide +kernel))
private theorem s125683x0_1 : Sum (candidate 125683) 1 115 88 := checked (by decide +kernel)
private theorem p125683x0_1 : Sum (page 125683) 0 32 7281 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125683x1_2 : Sum (page 125683) 32 32 (-5835) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125683x2_3 : Sum (page 125683) 64 3 3987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125683x1_3 : Sum (page 125683) 32 35 (-1848) := join (a:=32) (n:=32) (m:=3) (z:=(-5835)) (w:=3987) p125683x1_2 p125683x2_3
private theorem p125683x0_3 : Sum (page 125683) 0 67 5433 := join (a:=0) (n:=32) (m:=35) (z:=7281) (w:=(-1848)) p125683x0_1 p125683x1_3
private theorem r125683 : Mixed 125683 125684 := rect_one (certify (K:=115) (blocks:=67) (s:=88) (t:=5433) (by decide +kernel) s125683x0_1 p125683x0_3 (by decide +kernel))
private theorem g125683 : Mixed 125684 125687 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s125687x0_1 : Sum (candidate 125687) 1 115 97 := checked (by decide +kernel)
private theorem p125687x0_1 : Sum (page 125687) 0 32 7270 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125687x1_2 : Sum (page 125687) 32 32 (-5832) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125687x2_3 : Sum (page 125687) 64 3 3986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125687x1_3 : Sum (page 125687) 32 35 (-1846) := join (a:=32) (n:=32) (m:=3) (z:=(-5832)) (w:=3986) p125687x1_2 p125687x2_3
private theorem p125687x0_3 : Sum (page 125687) 0 67 5424 := join (a:=0) (n:=32) (m:=35) (z:=7270) (w:=(-1846)) p125687x0_1 p125687x1_3
private theorem r125687 : Mixed 125687 125688 := rect_one (certify (K:=115) (blocks:=67) (s:=97) (t:=5424) (by decide +kernel) s125687x0_1 p125687x0_3 (by decide +kernel))
private theorem g125687 : Mixed 125688 125693 := from_sparse (skip_interval (n:=5) (w:=0x4018084a08) (by decide +kernel))
private theorem s125693x0_1 : Sum (candidate 125693) 1 115 91 := checked (by decide +kernel)
private theorem p125693x0_1 : Sum (page 125693) 0 32 7266 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125693x1_2 : Sum (page 125693) 32 32 (-5819) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125693x2_3 : Sum (page 125693) 64 3 3983 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125693x1_3 : Sum (page 125693) 32 35 (-1836) := join (a:=32) (n:=32) (m:=3) (z:=(-5819)) (w:=3983) p125693x1_2 p125693x2_3
private theorem p125693x0_3 : Sum (page 125693) 0 67 5430 := join (a:=0) (n:=32) (m:=35) (z:=7266) (w:=(-1836)) p125693x0_1 p125693x1_3
private theorem r125693 : Mixed 125693 125694 := rect_one (certify (K:=115) (blocks:=67) (s:=91) (t:=5430) (by decide +kernel) s125693x0_1 p125693x0_3 (by decide +kernel))
private theorem g125693 : Mixed 125694 125707 := from_sparse (skip_interval (n:=13) (w:=0x2028201202a88100e0201c000a02) (by decide +kernel))
private theorem s125707x0_1 : Sum (candidate 125707) 1 115 109 := checked (by decide +kernel)
private theorem p125707x0_1 : Sum (page 125707) 0 32 7268 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125707x1_2 : Sum (page 125707) 32 32 (-5837) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125707x2_3 : Sum (page 125707) 64 3 3981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125707x1_3 : Sum (page 125707) 32 35 (-1856) := join (a:=32) (n:=32) (m:=3) (z:=(-5837)) (w:=3981) p125707x1_2 p125707x2_3
private theorem p125707x0_3 : Sum (page 125707) 0 67 5412 := join (a:=0) (n:=32) (m:=35) (z:=7268) (w:=(-1856)) p125707x0_1 p125707x1_3
private theorem r125707 : Mixed 125707 125708 := rect_one (certify (K:=115) (blocks:=67) (s:=109) (t:=5412) (by decide +kernel) s125707x0_1 p125707x0_3 (by decide +kernel))
private theorem g125707 : Mixed 125708 125711 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s125711x0_1 : Sum (candidate 125711) 1 115 105 := checked (by decide +kernel)
private theorem p125711x0_1 : Sum (page 125711) 0 32 7282 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125711x1_2 : Sum (page 125711) 32 32 (-5849) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125711x2_3 : Sum (page 125711) 64 3 3983 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125711x1_3 : Sum (page 125711) 32 35 (-1866) := join (a:=32) (n:=32) (m:=3) (z:=(-5849)) (w:=3983) p125711x1_2 p125711x2_3
private theorem p125711x0_3 : Sum (page 125711) 0 67 5416 := join (a:=0) (n:=32) (m:=35) (z:=7282) (w:=(-1866)) p125711x0_1 p125711x1_3
private theorem r125711 : Mixed 125711 125712 := rect_one (certify (K:=115) (blocks:=67) (s:=105) (t:=5416) (by decide +kernel) s125711x0_1 p125711x0_3 (by decide +kernel))
private theorem g125711 : Mixed 125712 125717 := from_sparse (skip_interval (n:=5) (w:=0x4018080e10) (by decide +kernel))
private theorem s125717x0_1 : Sum (candidate 125717) 1 115 96 := checked (by decide +kernel)
private theorem p125717x0_1 : Sum (page 125717) 0 32 7303 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125717x1_2 : Sum (page 125717) 32 32 (-5862) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125717x2_3 : Sum (page 125717) 64 3 3984 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125717x1_3 : Sum (page 125717) 32 35 (-1878) := join (a:=32) (n:=32) (m:=3) (z:=(-5862)) (w:=3984) p125717x1_2 p125717x2_3
private theorem p125717x0_3 : Sum (page 125717) 0 67 5425 := join (a:=0) (n:=32) (m:=35) (z:=7303) (w:=(-1878)) p125717x0_1 p125717x1_3
private theorem r125717 : Mixed 125717 125718 := rect_one (certify (K:=115) (blocks:=67) (s:=96) (t:=5425) (by decide +kernel) s125717x0_1 p125717x0_3 (by decide +kernel))
private theorem g125717 : Mixed 125718 125731 := from_sparse (skip_interval (n:=13) (w:=0x21d88006020c8101a0204820f202) (by decide +kernel))
private theorem s125731x0_1 : Sum (candidate 125731) 1 115 77 := checked (by decide +kernel)
private theorem p125731x0_1 : Sum (page 125731) 0 32 7323 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125731x1_2 : Sum (page 125731) 32 32 (-5856) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125731x2_3 : Sum (page 125731) 64 3 3977 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125731x1_3 : Sum (page 125731) 32 35 (-1879) := join (a:=32) (n:=32) (m:=3) (z:=(-5856)) (w:=3977) p125731x1_2 p125731x2_3
private theorem p125731x0_3 : Sum (page 125731) 0 67 5444 := join (a:=0) (n:=32) (m:=35) (z:=7323) (w:=(-1879)) p125731x0_1 p125731x1_3
private theorem r125731 : Mixed 125731 125732 := rect_one (certify (K:=115) (blocks:=67) (s:=77) (t:=5444) (by decide +kernel) s125731x0_1 p125731x0_3 (by decide +kernel))
private theorem g125731 : Mixed 125732 125737 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s125737x0_1 : Sum (candidate 125737) 1 115 78 := checked (by decide +kernel)
private theorem p125737x0_1 : Sum (page 125737) 0 32 7327 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125737x1_2 : Sum (page 125737) 32 32 (-5866) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125737x2_3 : Sum (page 125737) 64 3 3982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125737x1_3 : Sum (page 125737) 32 35 (-1884) := join (a:=32) (n:=32) (m:=3) (z:=(-5866)) (w:=3982) p125737x1_2 p125737x2_3
private theorem p125737x0_3 : Sum (page 125737) 0 67 5443 := join (a:=0) (n:=32) (m:=35) (z:=7327) (w:=(-1884)) p125737x0_1 p125737x1_3
private theorem r125737 : Mixed 125737 125738 := rect_one (certify (K:=115) (blocks:=67) (s:=78) (t:=5443) (by decide +kernel) s125737x0_1 p125737x0_3 (by decide +kernel))
private theorem g125737 : Mixed 125738 125743 := from_sparse (skip_interval (n:=5) (w:=0x2038103602) (by decide +kernel))
private theorem s125743x0_1 : Sum (candidate 125743) 1 115 68 := checked (by decide +kernel)
private theorem p125743x0_1 : Sum (page 125743) 0 32 7331 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125743x1_2 : Sum (page 125743) 32 32 (-5859) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125743x2_3 : Sum (page 125743) 64 3 3981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125743x1_3 : Sum (page 125743) 32 35 (-1878) := join (a:=32) (n:=32) (m:=3) (z:=(-5859)) (w:=3981) p125743x1_2 p125743x2_3
private theorem p125743x0_3 : Sum (page 125743) 0 67 5453 := join (a:=0) (n:=32) (m:=35) (z:=7331) (w:=(-1878)) p125743x0_1 p125743x1_3
private theorem r125743 : Mixed 125743 125744 := rect_one (certify (K:=115) (blocks:=67) (s:=68) (t:=5453) (by decide +kernel) s125743x0_1 p125743x0_3 (by decide +kernel))
private theorem g125743 : Mixed 125744 125753 := from_sparse (skip_interval (n:=9) (w:=0x8018081a04148080610) (by decide +kernel))
private theorem s125753x0_1 : Sum (candidate 125753) 1 115 54 := checked (by decide +kernel)
private theorem p125753x0_1 : Sum (page 125753) 0 32 7336 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125753x1_2 : Sum (page 125753) 32 32 (-5852) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125753x2_3 : Sum (page 125753) 64 3 3983 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125753x1_3 : Sum (page 125753) 32 35 (-1869) := join (a:=32) (n:=32) (m:=3) (z:=(-5852)) (w:=3983) p125753x1_2 p125753x2_3
private theorem p125753x0_3 : Sum (page 125753) 0 67 5467 := join (a:=0) (n:=32) (m:=35) (z:=7336) (w:=(-1869)) p125753x0_1 p125753x1_3
private theorem r125753 : Mixed 125753 125754 := rect_one (certify (K:=115) (blocks:=67) (s:=54) (t:=5467) (by decide +kernel) s125753x0_1 p125753x0_3 (by decide +kernel))
private theorem g125753 : Mixed 125754 125777 := from_sparse (skip_interval (n:=23) (w:=0x4012020e8115a02018203e02028100602099008602048100a02) (by decide +kernel))
private theorem s125777x0_1 : Sum (candidate 125777) 1 115 52 := checked (by decide +kernel)
private theorem p125777x0_1 : Sum (page 125777) 0 32 7348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125777x1_2 : Sum (page 125777) 32 32 (-5862) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125777x2_3 : Sum (page 125777) 64 3 3983 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125777x1_3 : Sum (page 125777) 32 35 (-1879) := join (a:=32) (n:=32) (m:=3) (z:=(-5862)) (w:=3983) p125777x1_2 p125777x2_3
private theorem p125777x0_3 : Sum (page 125777) 0 67 5469 := join (a:=0) (n:=32) (m:=35) (z:=7348) (w:=(-1879)) p125777x0_1 p125777x1_3
private theorem r125777 : Mixed 125777 125778 := rect_one (certify (K:=115) (blocks:=67) (s:=52) (t:=5469) (by decide +kernel) s125777x0_1 p125777x0_3 (by decide +kernel))
private theorem g125777 : Mixed 125778 125789 := from_sparse (skip_interval (n:=11) (w:=0x100602028206202018109202) (by decide +kernel))
private theorem s125789x0_1 : Sum (candidate 125789) 1 115 78 := checked (by decide +kernel)
private theorem p125789x0_1 : Sum (page 125789) 0 32 7336 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125789x1_2 : Sum (page 125789) 32 32 (-5877) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125789x2_3 : Sum (page 125789) 64 3 3984 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125789x1_3 : Sum (page 125789) 32 35 (-1893) := join (a:=32) (n:=32) (m:=3) (z:=(-5877)) (w:=3984) p125789x1_2 p125789x2_3
private theorem p125789x0_3 : Sum (page 125789) 0 67 5443 := join (a:=0) (n:=32) (m:=35) (z:=7336) (w:=(-1893)) p125789x0_1 p125789x1_3
private theorem r125789 : Mixed 125789 125790 := rect_one (certify (K:=115) (blocks:=67) (s:=78) (t:=5443) (by decide +kernel) s125789x0_1 p125789x0_3 (by decide +kernel))
private theorem g125789 : Mixed 125790 125791 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s125791x0_1 : Sum (candidate 125791) 1 115 66 := checked (by decide +kernel)
private theorem p125791x0_1 : Sum (page 125791) 0 32 7336 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125791x1_2 : Sum (page 125791) 32 32 (-5866) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125791x2_3 : Sum (page 125791) 64 3 3985 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125791x1_3 : Sum (page 125791) 32 35 (-1881) := join (a:=32) (n:=32) (m:=3) (z:=(-5866)) (w:=3985) p125791x1_2 p125791x2_3
private theorem p125791x0_3 : Sum (page 125791) 0 67 5455 := join (a:=0) (n:=32) (m:=35) (z:=7336) (w:=(-1881)) p125791x0_1 p125791x1_3
private theorem r125791 : Mixed 125791 125792 := rect_one (certify (K:=115) (blocks:=67) (s:=66) (t:=5455) (by decide +kernel) s125791x0_1 p125791x0_3 (by decide +kernel))
private theorem g125791 : Mixed 125792 125803 := from_sparse (skip_interval (n:=11) (w:=0x81a08018080e0402808a220) (by decide +kernel))
private theorem s125803x0_1 : Sum (candidate 125803) 1 115 46 := checked (by decide +kernel)
private theorem p125803x0_1 : Sum (page 125803) 0 32 7350 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125803x1_2 : Sum (page 125803) 32 32 (-5874) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125803x2_3 : Sum (page 125803) 64 3 3999 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125803x1_3 : Sum (page 125803) 32 35 (-1875) := join (a:=32) (n:=32) (m:=3) (z:=(-5874)) (w:=3999) p125803x1_2 p125803x2_3
private theorem p125803x0_3 : Sum (page 125803) 0 67 5475 := join (a:=0) (n:=32) (m:=35) (z:=7350) (w:=(-1875)) p125803x0_1 p125803x1_3
private theorem r125803 : Mixed 125803 125804 := rect_one (certify (K:=115) (blocks:=67) (s:=46) (t:=5475) (by decide +kernel) s125803x0_1 p125803x0_3 (by decide +kernel))
private theorem g125803 : Mixed 125804 125813 := from_sparse (skip_interval (n:=9) (w:=0x404808c210058080604) (by decide +kernel))
private theorem s125813x0_1 : Sum (candidate 125813) 1 115 60 := checked (by decide +kernel)
private theorem p125813x0_1 : Sum (page 125813) 0 32 7335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125813x1_2 : Sum (page 125813) 32 32 (-5866) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125813x2_3 : Sum (page 125813) 64 3 3992 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125813x1_3 : Sum (page 125813) 32 35 (-1874) := join (a:=32) (n:=32) (m:=3) (z:=(-5866)) (w:=3992) p125813x1_2 p125813x2_3
private theorem p125813x0_3 : Sum (page 125813) 0 67 5461 := join (a:=0) (n:=32) (m:=35) (z:=7335) (w:=(-1874)) p125813x0_1 p125813x1_3
private theorem r125813 : Mixed 125813 125814 := rect_one (certify (K:=115) (blocks:=67) (s:=60) (t:=5461) (by decide +kernel) s125813x0_1 p125813x0_3 (by decide +kernel))
private theorem g125813 : Mixed 125814 125821 := from_sparse (skip_interval (n:=7) (w:=0x105e02018200a02) (by decide +kernel))
private theorem s125821x0_1 : Sum (candidate 125821) 1 115 72 := checked (by decide +kernel)
private theorem p125821x0_1 : Sum (page 125821) 0 32 7322 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125821x1_2 : Sum (page 125821) 32 32 (-5866) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125821x2_3 : Sum (page 125821) 64 3 3993 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125821x1_3 : Sum (page 125821) 32 35 (-1873) := join (a:=32) (n:=32) (m:=3) (z:=(-5866)) (w:=3993) p125821x1_2 p125821x2_3
private theorem p125821x0_3 : Sum (page 125821) 0 67 5449 := join (a:=0) (n:=32) (m:=35) (z:=7322) (w:=(-1873)) p125821x0_1 p125821x1_3
private theorem r125821 : Mixed 125821 125822 := rect_one (certify (K:=115) (blocks:=67) (s:=72) (t:=5449) (by decide +kernel) s125821x0_1 p125821x0_3 (by decide +kernel))
private theorem g125821 : Mixed 125822 125863 := from_sparse (skip_interval (n:=41) (w:=0x21581006023f8800a020181016029e8203602028107a02018400e020981006020b8203a02048101a020ca000602) (by decide +kernel))
private theorem s125863x0_1 : Sum (candidate 125863) 1 115 183 := checked (by decide +kernel)
private theorem p125863x0_1 : Sum (page 125863) 0 32 7308 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125863x1_2 : Sum (page 125863) 32 32 (-5947) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125863x2_3 : Sum (page 125863) 64 3 3977 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125863x1_3 : Sum (page 125863) 32 35 (-1970) := join (a:=32) (n:=32) (m:=3) (z:=(-5947)) (w:=3977) p125863x1_2 p125863x2_3
private theorem p125863x0_3 : Sum (page 125863) 0 67 5338 := join (a:=0) (n:=32) (m:=35) (z:=7308) (w:=(-1970)) p125863x0_1 p125863x1_3
private theorem r125863 : Mixed 125863 125864 := rect_one (certify (K:=115) (blocks:=67) (s:=183) (t:=5338) (by decide +kernel) s125863x0_1 p125863x0_3 (by decide +kernel))
private theorem g125863 : Mixed 125864 125887 := from_sparse (skip_interval (n:=23) (w:=0x80a040480aae080680806043e8081610018097e04038081208) (by decide +kernel))
private theorem s125887x0_1 : Sum (candidate 125887) 1 115 183 := checked (by decide +kernel)
private theorem p125887x0_1 : Sum (page 125887) 0 32 7308 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125887x1_2 : Sum (page 125887) 32 32 (-5960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125887x2_3 : Sum (page 125887) 64 3 3990 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125887x1_3 : Sum (page 125887) 32 35 (-1970) := join (a:=32) (n:=32) (m:=3) (z:=(-5960)) (w:=3990) p125887x1_2 p125887x2_3
private theorem p125887x0_3 : Sum (page 125887) 0 67 5338 := join (a:=0) (n:=32) (m:=35) (z:=7308) (w:=(-1970)) p125887x0_1 p125887x1_3
private theorem r125887 : Mixed 125887 125888 := rect_one (certify (K:=115) (blocks:=67) (s:=183) (t:=5338) (by decide +kernel) s125887x0_1 p125887x0_3 (by decide +kernel))
private theorem g125887 : Mixed 125888 125897 := from_sparse (skip_interval (n:=9) (w:=0x8018088604418080640) (by decide +kernel))
private theorem s125897x0_1 : Sum (candidate 125897) 1 115 195 := checked (by decide +kernel)
private theorem p125897x0_1 : Sum (page 125897) 0 32 7286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125897x1_2 : Sum (page 125897) 32 32 (-5956) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125897x2_3 : Sum (page 125897) 64 3 3996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125897x1_3 : Sum (page 125897) 32 35 (-1960) := join (a:=32) (n:=32) (m:=3) (z:=(-5956)) (w:=3996) p125897x1_2 p125897x2_3
private theorem p125897x0_3 : Sum (page 125897) 0 67 5326 := join (a:=0) (n:=32) (m:=35) (z:=7286) (w:=(-1960)) p125897x0_1 p125897x1_3
private theorem r125897 : Mixed 125897 125898 := rect_one (certify (K:=115) (blocks:=67) (s:=195) (t:=5326) (by decide +kernel) s125897x0_1 p125897x0_3 (by decide +kernel))
private theorem g125897 : Mixed 125898 125899 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s125899x0_1 : Sum (candidate 125899) 1 115 198 := checked (by decide +kernel)
private theorem p125899x0_1 : Sum (page 125899) 0 32 7287 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125899x1_2 : Sum (page 125899) 32 32 (-5960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125899x2_3 : Sum (page 125899) 64 3 3996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125899x1_3 : Sum (page 125899) 32 35 (-1964) := join (a:=32) (n:=32) (m:=3) (z:=(-5960)) (w:=3996) p125899x1_2 p125899x2_3
private theorem p125899x0_3 : Sum (page 125899) 0 67 5323 := join (a:=0) (n:=32) (m:=35) (z:=7287) (w:=(-1964)) p125899x0_1 p125899x1_3
private theorem r125899 : Mixed 125899 125900 := rect_one (certify (K:=115) (blocks:=67) (s:=198) (t:=5323) (by decide +kernel) s125899x0_1 p125899x0_3 (by decide +kernel))
private theorem g125899 : Mixed 125900 125921 := from_sparse (skip_interval (n:=21) (w:=0x20048081604028080608128080e04018080a10448083604) (by decide +kernel))
private theorem s125921x0_1 : Sum (candidate 125921) 1 115 161 := checked (by decide +kernel)
private theorem p125921x0_1 : Sum (page 125921) 0 32 7291 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125921x1_2 : Sum (page 125921) 32 32 (-5924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125921x2_3 : Sum (page 125921) 64 3 3993 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125921x1_3 : Sum (page 125921) 32 35 (-1931) := join (a:=32) (n:=32) (m:=3) (z:=(-5924)) (w:=3993) p125921x1_2 p125921x2_3
private theorem p125921x0_3 : Sum (page 125921) 0 67 5360 := join (a:=0) (n:=32) (m:=35) (z:=7291) (w:=(-1931)) p125921x0_1 p125921x1_3
private theorem r125921 : Mixed 125921 125922 := rect_one (certify (K:=115) (blocks:=67) (s:=161) (t:=5360) (by decide +kernel) s125921x0_1 p125921x0_3 (by decide +kernel))
private theorem g125921 : Mixed 125922 125927 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s125927x0_1 : Sum (candidate 125927) 1 115 151 := checked (by decide +kernel)
private theorem p125927x0_1 : Sum (page 125927) 0 32 7288 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125927x1_2 : Sum (page 125927) 32 32 (-5915) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125927x2_3 : Sum (page 125927) 64 3 3997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125927x1_3 : Sum (page 125927) 32 35 (-1918) := join (a:=32) (n:=32) (m:=3) (z:=(-5915)) (w:=3997) p125927x1_2 p125927x2_3
private theorem p125927x0_3 : Sum (page 125927) 0 67 5370 := join (a:=0) (n:=32) (m:=35) (z:=7288) (w:=(-1918)) p125927x0_1 p125927x1_3
private theorem r125927 : Mixed 125927 125928 := rect_one (certify (K:=115) (blocks:=67) (s:=151) (t:=5370) (by decide +kernel) s125927x0_1 p125927x0_3 (by decide +kernel))
private theorem g125927 : Mixed 125928 125929 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s125929x0_1 : Sum (candidate 125929) 1 115 149 := checked (by decide +kernel)
private theorem p125929x0_1 : Sum (page 125929) 0 32 7284 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125929x1_2 : Sum (page 125929) 32 32 (-5908) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125929x2_3 : Sum (page 125929) 64 3 3996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125929x1_3 : Sum (page 125929) 32 35 (-1912) := join (a:=32) (n:=32) (m:=3) (z:=(-5908)) (w:=3996) p125929x1_2 p125929x2_3
private theorem p125929x0_3 : Sum (page 125929) 0 67 5372 := join (a:=0) (n:=32) (m:=35) (z:=7284) (w:=(-1912)) p125929x0_1 p125929x1_3
private theorem r125929 : Mixed 125929 125930 := rect_one (certify (K:=115) (blocks:=67) (s:=149) (t:=5372) (by decide +kernel) s125929x0_1 p125929x0_3 (by decide +kernel))
private theorem g125929 : Mixed 125930 125933 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s125933x0_1 : Sum (candidate 125933) 1 115 152 := checked (by decide +kernel)
private theorem p125933x0_1 : Sum (page 125933) 0 32 7308 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125933x1_2 : Sum (page 125933) 32 32 (-5933) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125933x2_3 : Sum (page 125933) 64 3 3994 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125933x1_3 : Sum (page 125933) 32 35 (-1939) := join (a:=32) (n:=32) (m:=3) (z:=(-5933)) (w:=3994) p125933x1_2 p125933x2_3
private theorem p125933x0_3 : Sum (page 125933) 0 67 5369 := join (a:=0) (n:=32) (m:=35) (z:=7308) (w:=(-1939)) p125933x0_1 p125933x1_3
private theorem r125933 : Mixed 125933 125934 := rect_one (certify (K:=115) (blocks:=67) (s:=152) (t:=5369) (by decide +kernel) s125933x0_1 p125933x0_3 (by decide +kernel))
private theorem g125933 : Mixed 125934 125941 := from_sparse (skip_interval (n:=7) (w:=0x101602048400a02) (by decide +kernel))
private theorem s125941x0_1 : Sum (candidate 125941) 1 115 159 := checked (by decide +kernel)
private theorem p125941x0_1 : Sum (page 125941) 0 32 7297 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125941x1_2 : Sum (page 125941) 32 32 (-5926) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125941x2_3 : Sum (page 125941) 64 3 3991 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125941x1_3 : Sum (page 125941) 32 35 (-1935) := join (a:=32) (n:=32) (m:=3) (z:=(-5926)) (w:=3991) p125941x1_2 p125941x2_3
private theorem p125941x0_3 : Sum (page 125941) 0 67 5362 := join (a:=0) (n:=32) (m:=35) (z:=7297) (w:=(-1935)) p125941x0_1 p125941x1_3
private theorem r125941 : Mixed 125941 125942 := rect_one (certify (K:=115) (blocks:=67) (s:=159) (t:=5362) (by decide +kernel) s125941x0_1 p125941x0_3 (by decide +kernel))
private theorem g125941 : Mixed 125942 125959 := from_sparse (skip_interval (n:=17) (w:=0x206810a202089ec0e02018103a02028200602) (by decide +kernel))
private theorem s125959x0_1 : Sum (candidate 125959) 1 115 154 := checked (by decide +kernel)
private theorem p125959x0_1 : Sum (page 125959) 0 32 7308 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125959x1_2 : Sum (page 125959) 32 32 (-5931) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125959x2_3 : Sum (page 125959) 64 3 3990 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125959x1_3 : Sum (page 125959) 32 35 (-1941) := join (a:=32) (n:=32) (m:=3) (z:=(-5931)) (w:=3990) p125959x1_2 p125959x2_3
private theorem p125959x0_3 : Sum (page 125959) 0 67 5367 := join (a:=0) (n:=32) (m:=35) (z:=7308) (w:=(-1941)) p125959x0_1 p125959x1_3
private theorem r125959 : Mixed 125959 125960 := rect_one (certify (K:=115) (blocks:=67) (s:=154) (t:=5367) (by decide +kernel) s125959x0_1 p125959x0_3 (by decide +kernel))
private theorem g125959 : Mixed 125960 125963 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s125963x0_1 : Sum (candidate 125963) 1 115 166 := checked (by decide +kernel)
private theorem p125963x0_1 : Sum (page 125963) 0 32 7309 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125963x1_2 : Sum (page 125963) 32 32 (-5949) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125963x2_3 : Sum (page 125963) 64 3 3995 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125963x1_3 : Sum (page 125963) 32 35 (-1954) := join (a:=32) (n:=32) (m:=3) (z:=(-5949)) (w:=3995) p125963x1_2 p125963x2_3
private theorem p125963x0_3 : Sum (page 125963) 0 67 5355 := join (a:=0) (n:=32) (m:=35) (z:=7309) (w:=(-1954)) p125963x0_1 p125963x1_3
private theorem r125963 : Mixed 125963 125964 := rect_one (certify (K:=115) (blocks:=67) (s:=166) (t:=5355) (by decide +kernel) s125963x0_1 p125963x0_3 (by decide +kernel))
private theorem g125963 : Mixed 125964 126001 := from_sparse (skip_interval (n:=37) (w:=0x10518080604028080e080480aba04088080620058086a040180a0e080c80812040b808ce10018080a04) (by decide +kernel))
private theorem s126001x0_1 : Sum (candidate 126001) 1 115 147 := checked (by decide +kernel)
private theorem p126001x0_1 : Sum (page 126001) 0 32 7300 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126001x1_2 : Sum (page 126001) 32 32 (-5912) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126001x2_3 : Sum (page 126001) 64 3 3986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126001x1_3 : Sum (page 126001) 32 35 (-1926) := join (a:=32) (n:=32) (m:=3) (z:=(-5912)) (w:=3986) p126001x1_2 p126001x2_3
private theorem p126001x0_3 : Sum (page 126001) 0 67 5374 := join (a:=0) (n:=32) (m:=35) (z:=7300) (w:=(-1926)) p126001x0_1 p126001x1_3
private theorem r126001 : Mixed 126001 126002 := rect_one (certify (K:=115) (blocks:=67) (s:=147) (t:=5374) (by decide +kernel) s126001x0_1 p126001x0_3 (by decide +kernel))
private theorem g126001 : Mixed 126002 126011 := from_sparse (skip_interval (n:=9) (w:=0x20d8200e02028100602) (by decide +kernel))
private theorem s126011x0_1 : Sum (candidate 126011) 1 115 109 := checked (by decide +kernel)
private theorem p126011x0_1 : Sum (page 126011) 0 32 7324 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126011x1_2 : Sum (page 126011) 32 32 (-5893) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126011x2_3 : Sum (page 126011) 64 3 3981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126011x1_3 : Sum (page 126011) 32 35 (-1912) := join (a:=32) (n:=32) (m:=3) (z:=(-5893)) (w:=3981) p126011x1_2 p126011x2_3
private theorem p126011x0_3 : Sum (page 126011) 0 67 5412 := join (a:=0) (n:=32) (m:=35) (z:=7324) (w:=(-1912)) p126011x0_1 p126011x1_3
private theorem r126011 : Mixed 126011 126012 := rect_one (certify (K:=115) (blocks:=67) (s:=109) (t:=5412) (by decide +kernel) s126011x0_1 p126011x0_3 (by decide +kernel))
private theorem g126011 : Mixed 126012 126013 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s126013x0_1 : Sum (candidate 126013) 1 115 101 := checked (by decide +kernel)
private theorem p126013x0_1 : Sum (page 126013) 0 32 7310 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126013x1_2 : Sum (page 126013) 32 32 (-5871) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126013x2_3 : Sum (page 126013) 64 3 3981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126013x1_3 : Sum (page 126013) 32 35 (-1890) := join (a:=32) (n:=32) (m:=3) (z:=(-5871)) (w:=3981) p126013x1_2 p126013x2_3
private theorem p126013x0_3 : Sum (page 126013) 0 67 5420 := join (a:=0) (n:=32) (m:=35) (z:=7310) (w:=(-1890)) p126013x0_1 p126013x1_3
private theorem r126013 : Mixed 126013 126014 := rect_one (certify (K:=115) (blocks:=67) (s:=101) (t:=5420) (by decide +kernel) s126013x0_1 p126013x0_3 (by decide +kernel))
private theorem g126013 : Mixed 126014 126019 := from_sparse (skip_interval (n:=5) (w:=0x20b9000602) (by decide +kernel))
private theorem s126019x0_1 : Sum (candidate 126019) 1 117 167 := checked (by decide +kernel)
private theorem p126019x0_1 : Sum (page 126019) 0 32 7305 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126019x1_2 : Sum (page 126019) 32 32 (-5870) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126019x2_3 : Sum (page 126019) 64 2 1792 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126019x1_3 : Sum (page 126019) 32 34 (-4078) := join (a:=32) (n:=32) (m:=2) (z:=(-5870)) (w:=1792) p126019x1_2 p126019x2_3
private theorem p126019x0_3 : Sum (page 126019) 0 66 3227 := join (a:=0) (n:=32) (m:=34) (z:=7305) (w:=(-4078)) p126019x0_1 p126019x1_3
private theorem r126019 : Mixed 126019 126020 := rect_one (certify (K:=117) (blocks:=66) (s:=167) (t:=3227) (by decide +kernel) s126019x0_1 p126019x0_3 (by decide +kernel))
private theorem g126019 : Mixed 126020 126023 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s126023x0_1 : Sum (candidate 126023) 1 117 145 := checked (by decide +kernel)
private theorem p126023x0_1 : Sum (page 126023) 0 32 7303 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126023x1_2 : Sum (page 126023) 32 32 (-5846) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126023x2_3 : Sum (page 126023) 64 2 1792 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126023x1_3 : Sum (page 126023) 32 34 (-4054) := join (a:=32) (n:=32) (m:=2) (z:=(-5846)) (w:=1792) p126023x1_2 p126023x2_3
private theorem p126023x0_3 : Sum (page 126023) 0 66 3249 := join (a:=0) (n:=32) (m:=34) (z:=7303) (w:=(-4054)) p126023x0_1 p126023x1_3
private theorem r126023 : Mixed 126023 126024 := rect_one (certify (K:=117) (blocks:=66) (s:=145) (t:=3249) (by decide +kernel) s126023x0_1 p126023x0_3 (by decide +kernel))
private theorem g126023 : Mixed 126024 126031 := from_sparse (skip_interval (n:=7) (w:=0x98204048083208) (by decide +kernel))
private theorem s126031x0_1 : Sum (candidate 126031) 1 117 140 := checked (by decide +kernel)
private theorem p126031x0_1 : Sum (page 126031) 0 32 7307 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126031x1_2 : Sum (page 126031) 32 32 (-5844) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126031x2_3 : Sum (page 126031) 64 2 1791 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126031x1_3 : Sum (page 126031) 32 34 (-4053) := join (a:=32) (n:=32) (m:=2) (z:=(-5844)) (w:=1791) p126031x1_2 p126031x2_3
private theorem p126031x0_3 : Sum (page 126031) 0 66 3254 := join (a:=0) (n:=32) (m:=34) (z:=7307) (w:=(-4053)) p126031x0_1 p126031x1_3
private theorem r126031 : Mixed 126031 126032 := rect_one (certify (K:=117) (blocks:=66) (s:=140) (t:=3254) (by decide +kernel) s126031x0_1 p126031x0_3 (by decide +kernel))
private theorem g126031 : Mixed 126032 126037 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem s126037x0_1 : Sum (candidate 126037) 1 117 158 := checked (by decide +kernel)
private theorem p126037x0_1 : Sum (page 126037) 0 32 7310 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126037x1_2 : Sum (page 126037) 32 32 (-5860) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126037x2_3 : Sum (page 126037) 64 2 1786 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126037x1_3 : Sum (page 126037) 32 34 (-4074) := join (a:=32) (n:=32) (m:=2) (z:=(-5860)) (w:=1786) p126037x1_2 p126037x2_3
private theorem p126037x0_3 : Sum (page 126037) 0 66 3236 := join (a:=0) (n:=32) (m:=34) (z:=7310) (w:=(-4074)) p126037x0_1 p126037x1_3
private theorem r126037 : Mixed 126037 126038 := rect_one (certify (K:=117) (blocks:=66) (s:=158) (t:=3236) (by decide +kernel) s126037x0_1 p126037x0_3 (by decide +kernel))
private theorem g126037 : Mixed 126038 126041 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s126041x0_1 : Sum (candidate 126041) 1 117 153 := checked (by decide +kernel)
private theorem p126041x0_1 : Sum (page 126041) 0 32 7311 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126041x1_2 : Sum (page 126041) 32 32 (-5853) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126041x2_3 : Sum (page 126041) 64 2 1783 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126041x1_3 : Sum (page 126041) 32 34 (-4070) := join (a:=32) (n:=32) (m:=2) (z:=(-5853)) (w:=1783) p126041x1_2 p126041x2_3
private theorem p126041x0_3 : Sum (page 126041) 0 66 3241 := join (a:=0) (n:=32) (m:=34) (z:=7311) (w:=(-4070)) p126041x0_1 p126041x1_3
private theorem r126041 : Mixed 126041 126042 := rect_one (certify (K:=117) (blocks:=66) (s:=153) (t:=3241) (by decide +kernel) s126041x0_1 p126041x0_3 (by decide +kernel))
private theorem g126041 : Mixed 126042 126047 := from_sparse (skip_interval (n:=5) (w:=0x204811e202) (by decide +kernel))
private theorem s126047x0_1 : Sum (candidate 126047) 1 117 138 := checked (by decide +kernel)
private theorem p126047x0_1 : Sum (page 126047) 0 32 7315 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126047x1_2 : Sum (page 126047) 32 32 (-5838) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126047x2_3 : Sum (page 126047) 64 2 1779 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126047x1_3 : Sum (page 126047) 32 34 (-4059) := join (a:=32) (n:=32) (m:=2) (z:=(-5838)) (w:=1779) p126047x1_2 p126047x2_3
private theorem p126047x0_3 : Sum (page 126047) 0 66 3256 := join (a:=0) (n:=32) (m:=34) (z:=7315) (w:=(-4059)) p126047x0_1 p126047x1_3
private theorem r126047 : Mixed 126047 126048 := rect_one (certify (K:=117) (blocks:=66) (s:=138) (t:=3256) (by decide +kernel) s126047x0_1 p126047x0_3 (by decide +kernel))
private theorem g126047 : Mixed 126048 126067 := from_sparse (skip_interval (n:=19) (w:=0x80a100d8081a0412808060802809d204018080e20) (by decide +kernel))
private theorem s126067x0_1 : Sum (candidate 126067) 1 117 171 := checked (by decide +kernel)
private theorem p126067x0_1 : Sum (page 126067) 0 32 7270 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126067x1_2 : Sum (page 126067) 32 32 (-5822) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126067x2_3 : Sum (page 126067) 64 2 1775 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126067x1_3 : Sum (page 126067) 32 34 (-4047) := join (a:=32) (n:=32) (m:=2) (z:=(-5822)) (w:=1775) p126067x1_2 p126067x2_3
private theorem p126067x0_3 : Sum (page 126067) 0 66 3223 := join (a:=0) (n:=32) (m:=34) (z:=7270) (w:=(-4047)) p126067x0_1 p126067x1_3
private theorem r126067 : Mixed 126067 126068 := rect_one (certify (K:=117) (blocks:=66) (s:=171) (t:=3223) (by decide +kernel) s126067x0_1 p126067x0_3 (by decide +kernel))
private theorem g126067 : Mixed 126068 126079 := from_sparse (skip_interval (n:=11) (w:=0x86204018091608058080604) (by decide +kernel))
private theorem s126079x0_1 : Sum (candidate 126079) 1 117 186 := checked (by decide +kernel)
private theorem p126079x0_1 : Sum (page 126079) 0 32 7259 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126079x1_2 : Sum (page 126079) 32 32 (-5827) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126079x2_3 : Sum (page 126079) 64 2 1776 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126079x1_3 : Sum (page 126079) 32 34 (-4051) := join (a:=32) (n:=32) (m:=2) (z:=(-5827)) (w:=1776) p126079x1_2 p126079x2_3
private theorem p126079x0_3 : Sum (page 126079) 0 66 3208 := join (a:=0) (n:=32) (m:=34) (z:=7259) (w:=(-4051)) p126079x0_1 p126079x1_3
private theorem r126079 : Mixed 126079 126080 := rect_one (certify (K:=117) (blocks:=66) (s:=186) (t:=3208) (by decide +kernel) s126079x0_1 p126079x0_3 (by decide +kernel))
private theorem g126079 : Mixed 126080 126097 := from_sparse (skip_interval (n:=17) (w:=0x10028080604038082208018080a041d8081280) (by decide +kernel))
private theorem s126097x0_1 : Sum (candidate 126097) 1 117 197 := checked (by decide +kernel)
private theorem p126097x0_1 : Sum (page 126097) 0 32 7285 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126097x1_2 : Sum (page 126097) 32 32 (-5874) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126097x2_3 : Sum (page 126097) 64 2 1786 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126097x1_3 : Sum (page 126097) 32 34 (-4088) := join (a:=32) (n:=32) (m:=2) (z:=(-5874)) (w:=1786) p126097x1_2 p126097x2_3
private theorem p126097x0_3 : Sum (page 126097) 0 66 3197 := join (a:=0) (n:=32) (m:=34) (z:=7285) (w:=(-4088)) p126097x0_1 p126097x1_3
private theorem r126097 : Mixed 126097 126098 := rect_one (certify (K:=117) (blocks:=66) (s:=197) (t:=3197) (by decide +kernel) s126097x0_1 p126097x0_3 (by decide +kernel))
private theorem g126097 : Mixed 126098 126107 := from_sparse (skip_interval (n:=9) (w:=0x2018202602178101202) (by decide +kernel))
private theorem s126107x0_1 : Sum (candidate 126107) 1 117 205 := checked (by decide +kernel)
private theorem p126107x0_1 : Sum (page 126107) 0 32 7265 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126107x1_2 : Sum (page 126107) 32 32 (-5858) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126107x2_3 : Sum (page 126107) 64 2 1782 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126107x1_3 : Sum (page 126107) 32 34 (-4076) := join (a:=32) (n:=32) (m:=2) (z:=(-5858)) (w:=1782) p126107x1_2 p126107x2_3
private theorem p126107x0_3 : Sum (page 126107) 0 66 3189 := join (a:=0) (n:=32) (m:=34) (z:=7265) (w:=(-4076)) p126107x0_1 p126107x1_3
private theorem r126107 : Mixed 126107 126108 := rect_one (certify (K:=117) (blocks:=66) (s:=205) (t:=3189) (by decide +kernel) s126107x0_1 p126107x0_3 (by decide +kernel))
private theorem g126107 : Mixed 126108 126127 := from_sparse (skip_interval (n:=19) (w:=0x8fa04018083a08038095a04028081a20018082e04) (by decide +kernel))
private theorem s126127x0_1 : Sum (candidate 126127) 1 117 187 := checked (by decide +kernel)
private theorem p126127x0_1 : Sum (page 126127) 0 32 7283 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126127x1_2 : Sum (page 126127) 32 32 (-5854) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126127x2_3 : Sum (page 126127) 64 2 1778 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126127x1_3 : Sum (page 126127) 32 34 (-4076) := join (a:=32) (n:=32) (m:=2) (z:=(-5854)) (w:=1778) p126127x1_2 p126127x2_3
private theorem p126127x0_3 : Sum (page 126127) 0 66 3207 := join (a:=0) (n:=32) (m:=34) (z:=7283) (w:=(-4076)) p126127x0_1 p126127x1_3
private theorem r126127 : Mixed 126127 126128 := rect_one (certify (K:=117) (blocks:=66) (s:=187) (t:=3207) (by decide +kernel) s126127x0_1 p126127x0_3 (by decide +kernel))
private theorem g126127 : Mixed 126128 126131 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s126131x0_1 : Sum (candidate 126131) 1 117 191 := checked (by decide +kernel)
private theorem p126131x0_1 : Sum (page 126131) 0 32 7293 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126131x1_2 : Sum (page 126131) 32 32 (-5872) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126131x2_3 : Sum (page 126131) 64 2 1782 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126131x1_3 : Sum (page 126131) 32 34 (-4090) := join (a:=32) (n:=32) (m:=2) (z:=(-5872)) (w:=1782) p126131x1_2 p126131x2_3
private theorem p126131x0_3 : Sum (page 126131) 0 66 3203 := join (a:=0) (n:=32) (m:=34) (z:=7293) (w:=(-4090)) p126131x0_1 p126131x1_3
private theorem r126131 : Mixed 126131 126132 := rect_one (certify (K:=117) (blocks:=66) (s:=191) (t:=3203) (by decide +kernel) s126131x0_1 p126131x0_3 (by decide +kernel))
private theorem g126131 : Mixed 126132 126143 := from_sparse (skip_interval (n:=11) (w:=0x80604068081608048080e04) (by decide +kernel))
private theorem s126143x0_1 : Sum (candidate 126143) 1 117 154 := checked (by decide +kernel)
private theorem p126143x0_1 : Sum (page 126143) 0 32 7315 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126143x1_2 : Sum (page 126143) 32 32 (-5861) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126143x2_3 : Sum (page 126143) 64 2 1786 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126143x1_3 : Sum (page 126143) 32 34 (-4075) := join (a:=32) (n:=32) (m:=2) (z:=(-5861)) (w:=1786) p126143x1_2 p126143x2_3
private theorem p126143x0_3 : Sum (page 126143) 0 66 3240 := join (a:=0) (n:=32) (m:=34) (z:=7315) (w:=(-4075)) p126143x0_1 p126143x1_3
private theorem r126143 : Mixed 126143 126144 := rect_one (certify (K:=117) (blocks:=66) (s:=154) (t:=3240) (by decide +kernel) s126143x0_1 p126143x0_3 (by decide +kernel))
private theorem g126143 : Mixed 126144 126151 := from_sparse (skip_interval (n:=7) (w:=0x8ca04018080a40) (by decide +kernel))
private theorem s126151x0_1 : Sum (candidate 126151) 1 117 192 := checked (by decide +kernel)
private theorem p126151x0_1 : Sum (page 126151) 0 32 7278 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126151x1_2 : Sum (page 126151) 32 32 (-5864) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126151x2_3 : Sum (page 126151) 64 2 1788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126151x1_3 : Sum (page 126151) 32 34 (-4076) := join (a:=32) (n:=32) (m:=2) (z:=(-5864)) (w:=1788) p126151x1_2 p126151x2_3
private theorem p126151x0_3 : Sum (page 126151) 0 66 3202 := join (a:=0) (n:=32) (m:=34) (z:=7278) (w:=(-4076)) p126151x0_1 p126151x1_3
private theorem r126151 : Mixed 126151 126152 := rect_one (certify (K:=117) (blocks:=66) (s:=192) (t:=3202) (by decide +kernel) s126151x0_1 p126151x0_3 (by decide +kernel))
private theorem g126151 : Mixed 126152 126173 := from_sparse (skip_interval (n:=21) (w:=0x40d80a3208238080604278080e10018082204028081208) (by decide +kernel))
private theorem s126173x0_1 : Sum (candidate 126173) 1 117 231 := checked (by decide +kernel)
private theorem p126173x0_1 : Sum (page 126173) 0 32 7291 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126173x1_2 : Sum (page 126173) 32 32 (-5908) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126173x2_3 : Sum (page 126173) 64 2 1780 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p126173x1_3 : Sum (page 126173) 32 34 (-4128) := join (a:=32) (n:=32) (m:=2) (z:=(-5908)) (w:=1780) p126173x1_2 p126173x2_3
private theorem p126173x0_3 : Sum (page 126173) 0 66 3163 := join (a:=0) (n:=32) (m:=34) (z:=7291) (w:=(-4128)) p126173x0_1 p126173x1_3
private theorem r126173 : Mixed 126173 126174 := rect_one (certify (K:=117) (blocks:=66) (s:=231) (t:=3163) (by decide +kernel) s126173x0_1 p126173x0_3 (by decide +kernel))
private theorem g126173 : Mixed 126174 126199 := from_sparse (skip_interval (n:=25) (w:=0x23081006021a8401a02048120202028200602058102602018803202) (by decide +kernel))
private theorem h0_1 : Mixed 125651 125652 := r125651
private theorem h1_2 : Mixed 125652 125659 := g125651
private theorem h2_3 : Mixed 125659 125660 := r125659
private theorem h1_3 : Mixed 125652 125660 := mixed_join (b:=125659) h1_2 h2_3
private theorem h0_3 : Mixed 125651 125660 := mixed_join (b:=125652) h0_1 h1_3
private theorem h3_4 : Mixed 125660 125669 := g125659
private theorem h4_5 : Mixed 125669 125670 := r125669
private theorem h5_6 : Mixed 125670 125683 := g125669
private theorem h4_6 : Mixed 125669 125683 := mixed_join (b:=125670) h4_5 h5_6
private theorem h3_6 : Mixed 125660 125683 := mixed_join (b:=125669) h3_4 h4_6
private theorem h0_6 : Mixed 125651 125683 := mixed_join (b:=125660) h0_3 h3_6
private theorem h6_7 : Mixed 125683 125684 := r125683
private theorem h7_8 : Mixed 125684 125687 := g125683
private theorem h8_9 : Mixed 125687 125688 := r125687
private theorem h7_9 : Mixed 125684 125688 := mixed_join (b:=125687) h7_8 h8_9
private theorem h6_9 : Mixed 125683 125688 := mixed_join (b:=125684) h6_7 h7_9
private theorem h9_10 : Mixed 125688 125693 := g125687
private theorem h10_11 : Mixed 125693 125694 := r125693
private theorem h11_12 : Mixed 125694 125707 := g125693
private theorem h10_12 : Mixed 125693 125707 := mixed_join (b:=125694) h10_11 h11_12
private theorem h9_12 : Mixed 125688 125707 := mixed_join (b:=125693) h9_10 h10_12
private theorem h6_12 : Mixed 125683 125707 := mixed_join (b:=125688) h6_9 h9_12
private theorem h0_12 : Mixed 125651 125707 := mixed_join (b:=125683) h0_6 h6_12
private theorem h12_13 : Mixed 125707 125708 := r125707
private theorem h13_14 : Mixed 125708 125711 := g125707
private theorem h14_15 : Mixed 125711 125712 := r125711
private theorem h13_15 : Mixed 125708 125712 := mixed_join (b:=125711) h13_14 h14_15
private theorem h12_15 : Mixed 125707 125712 := mixed_join (b:=125708) h12_13 h13_15
private theorem h15_16 : Mixed 125712 125717 := g125711
private theorem h16_17 : Mixed 125717 125718 := r125717
private theorem h17_18 : Mixed 125718 125731 := g125717
private theorem h16_18 : Mixed 125717 125731 := mixed_join (b:=125718) h16_17 h17_18
private theorem h15_18 : Mixed 125712 125731 := mixed_join (b:=125717) h15_16 h16_18
private theorem h12_18 : Mixed 125707 125731 := mixed_join (b:=125712) h12_15 h15_18
private theorem h18_19 : Mixed 125731 125732 := r125731
private theorem h19_20 : Mixed 125732 125737 := g125731
private theorem h20_21 : Mixed 125737 125738 := r125737
private theorem h19_21 : Mixed 125732 125738 := mixed_join (b:=125737) h19_20 h20_21
private theorem h18_21 : Mixed 125731 125738 := mixed_join (b:=125732) h18_19 h19_21
private theorem h21_22 : Mixed 125738 125743 := g125737
private theorem h22_23 : Mixed 125743 125744 := r125743
private theorem h23_24 : Mixed 125744 125753 := g125743
private theorem h22_24 : Mixed 125743 125753 := mixed_join (b:=125744) h22_23 h23_24
private theorem h21_24 : Mixed 125738 125753 := mixed_join (b:=125743) h21_22 h22_24
private theorem h18_24 : Mixed 125731 125753 := mixed_join (b:=125738) h18_21 h21_24
private theorem h12_24 : Mixed 125707 125753 := mixed_join (b:=125731) h12_18 h18_24
private theorem h0_24 : Mixed 125651 125753 := mixed_join (b:=125707) h0_12 h12_24
private theorem h24_25 : Mixed 125753 125754 := r125753
private theorem h25_26 : Mixed 125754 125777 := g125753
private theorem h26_27 : Mixed 125777 125778 := r125777
private theorem h25_27 : Mixed 125754 125778 := mixed_join (b:=125777) h25_26 h26_27
private theorem h24_27 : Mixed 125753 125778 := mixed_join (b:=125754) h24_25 h25_27
private theorem h27_28 : Mixed 125778 125789 := g125777
private theorem h28_29 : Mixed 125789 125790 := r125789
private theorem h29_30 : Mixed 125790 125791 := g125789
private theorem h28_30 : Mixed 125789 125791 := mixed_join (b:=125790) h28_29 h29_30
private theorem h27_30 : Mixed 125778 125791 := mixed_join (b:=125789) h27_28 h28_30
private theorem h24_30 : Mixed 125753 125791 := mixed_join (b:=125778) h24_27 h27_30
private theorem h30_31 : Mixed 125791 125792 := r125791
private theorem h31_32 : Mixed 125792 125803 := g125791
private theorem h32_33 : Mixed 125803 125804 := r125803
private theorem h31_33 : Mixed 125792 125804 := mixed_join (b:=125803) h31_32 h32_33
private theorem h30_33 : Mixed 125791 125804 := mixed_join (b:=125792) h30_31 h31_33
private theorem h33_34 : Mixed 125804 125813 := g125803
private theorem h34_35 : Mixed 125813 125814 := r125813
private theorem h35_36 : Mixed 125814 125821 := g125813
private theorem h34_36 : Mixed 125813 125821 := mixed_join (b:=125814) h34_35 h35_36
private theorem h33_36 : Mixed 125804 125821 := mixed_join (b:=125813) h33_34 h34_36
private theorem h30_36 : Mixed 125791 125821 := mixed_join (b:=125804) h30_33 h33_36
private theorem h24_36 : Mixed 125753 125821 := mixed_join (b:=125791) h24_30 h30_36
private theorem h36_37 : Mixed 125821 125822 := r125821
private theorem h37_38 : Mixed 125822 125863 := g125821
private theorem h38_39 : Mixed 125863 125864 := r125863
private theorem h37_39 : Mixed 125822 125864 := mixed_join (b:=125863) h37_38 h38_39
private theorem h36_39 : Mixed 125821 125864 := mixed_join (b:=125822) h36_37 h37_39
private theorem h39_40 : Mixed 125864 125887 := g125863
private theorem h40_41 : Mixed 125887 125888 := r125887
private theorem h41_42 : Mixed 125888 125897 := g125887
private theorem h40_42 : Mixed 125887 125897 := mixed_join (b:=125888) h40_41 h41_42
private theorem h39_42 : Mixed 125864 125897 := mixed_join (b:=125887) h39_40 h40_42
private theorem h36_42 : Mixed 125821 125897 := mixed_join (b:=125864) h36_39 h39_42
private theorem h42_43 : Mixed 125897 125898 := r125897
private theorem h43_44 : Mixed 125898 125899 := g125897
private theorem h44_45 : Mixed 125899 125900 := r125899
private theorem h43_45 : Mixed 125898 125900 := mixed_join (b:=125899) h43_44 h44_45
private theorem h42_45 : Mixed 125897 125900 := mixed_join (b:=125898) h42_43 h43_45
private theorem h45_46 : Mixed 125900 125921 := g125899
private theorem h46_47 : Mixed 125921 125922 := r125921
private theorem h47_48 : Mixed 125922 125927 := g125921
private theorem h46_48 : Mixed 125921 125927 := mixed_join (b:=125922) h46_47 h47_48
private theorem h45_48 : Mixed 125900 125927 := mixed_join (b:=125921) h45_46 h46_48
private theorem h42_48 : Mixed 125897 125927 := mixed_join (b:=125900) h42_45 h45_48
private theorem h36_48 : Mixed 125821 125927 := mixed_join (b:=125897) h36_42 h42_48
private theorem h24_48 : Mixed 125753 125927 := mixed_join (b:=125821) h24_36 h36_48
private theorem h0_48 : Mixed 125651 125927 := mixed_join (b:=125753) h0_24 h24_48
private theorem h48_49 : Mixed 125927 125928 := r125927
private theorem h49_50 : Mixed 125928 125929 := g125927
private theorem h50_51 : Mixed 125929 125930 := r125929
private theorem h49_51 : Mixed 125928 125930 := mixed_join (b:=125929) h49_50 h50_51
private theorem h48_51 : Mixed 125927 125930 := mixed_join (b:=125928) h48_49 h49_51
private theorem h51_52 : Mixed 125930 125933 := g125929
private theorem h52_53 : Mixed 125933 125934 := r125933
private theorem h53_54 : Mixed 125934 125941 := g125933
private theorem h52_54 : Mixed 125933 125941 := mixed_join (b:=125934) h52_53 h53_54
private theorem h51_54 : Mixed 125930 125941 := mixed_join (b:=125933) h51_52 h52_54
private theorem h48_54 : Mixed 125927 125941 := mixed_join (b:=125930) h48_51 h51_54
private theorem h54_55 : Mixed 125941 125942 := r125941
private theorem h55_56 : Mixed 125942 125959 := g125941
private theorem h56_57 : Mixed 125959 125960 := r125959
private theorem h55_57 : Mixed 125942 125960 := mixed_join (b:=125959) h55_56 h56_57
private theorem h54_57 : Mixed 125941 125960 := mixed_join (b:=125942) h54_55 h55_57
private theorem h57_58 : Mixed 125960 125963 := g125959
private theorem h58_59 : Mixed 125963 125964 := r125963
private theorem h59_60 : Mixed 125964 126001 := g125963
private theorem h58_60 : Mixed 125963 126001 := mixed_join (b:=125964) h58_59 h59_60
private theorem h57_60 : Mixed 125960 126001 := mixed_join (b:=125963) h57_58 h58_60
private theorem h54_60 : Mixed 125941 126001 := mixed_join (b:=125960) h54_57 h57_60
private theorem h48_60 : Mixed 125927 126001 := mixed_join (b:=125941) h48_54 h54_60
private theorem h60_61 : Mixed 126001 126002 := r126001
private theorem h61_62 : Mixed 126002 126011 := g126001
private theorem h62_63 : Mixed 126011 126012 := r126011
private theorem h61_63 : Mixed 126002 126012 := mixed_join (b:=126011) h61_62 h62_63
private theorem h60_63 : Mixed 126001 126012 := mixed_join (b:=126002) h60_61 h61_63
private theorem h63_64 : Mixed 126012 126013 := g126011
private theorem h64_65 : Mixed 126013 126014 := r126013
private theorem h65_66 : Mixed 126014 126019 := g126013
private theorem h64_66 : Mixed 126013 126019 := mixed_join (b:=126014) h64_65 h65_66
private theorem h63_66 : Mixed 126012 126019 := mixed_join (b:=126013) h63_64 h64_66
private theorem h60_66 : Mixed 126001 126019 := mixed_join (b:=126012) h60_63 h63_66
private theorem h66_67 : Mixed 126019 126020 := r126019
private theorem h67_68 : Mixed 126020 126023 := g126019
private theorem h68_69 : Mixed 126023 126024 := r126023
private theorem h67_69 : Mixed 126020 126024 := mixed_join (b:=126023) h67_68 h68_69
private theorem h66_69 : Mixed 126019 126024 := mixed_join (b:=126020) h66_67 h67_69
private theorem h69_70 : Mixed 126024 126031 := g126023
private theorem h70_71 : Mixed 126031 126032 := r126031
private theorem h71_72 : Mixed 126032 126037 := g126031
private theorem h70_72 : Mixed 126031 126037 := mixed_join (b:=126032) h70_71 h71_72
private theorem h69_72 : Mixed 126024 126037 := mixed_join (b:=126031) h69_70 h70_72
private theorem h66_72 : Mixed 126019 126037 := mixed_join (b:=126024) h66_69 h69_72
private theorem h60_72 : Mixed 126001 126037 := mixed_join (b:=126019) h60_66 h66_72
private theorem h48_72 : Mixed 125927 126037 := mixed_join (b:=126001) h48_60 h60_72
private theorem h72_73 : Mixed 126037 126038 := r126037
private theorem h73_74 : Mixed 126038 126041 := g126037
private theorem h74_75 : Mixed 126041 126042 := r126041
private theorem h73_75 : Mixed 126038 126042 := mixed_join (b:=126041) h73_74 h74_75
private theorem h72_75 : Mixed 126037 126042 := mixed_join (b:=126038) h72_73 h73_75
private theorem h75_76 : Mixed 126042 126047 := g126041
private theorem h76_77 : Mixed 126047 126048 := r126047
private theorem h77_78 : Mixed 126048 126067 := g126047
private theorem h76_78 : Mixed 126047 126067 := mixed_join (b:=126048) h76_77 h77_78
private theorem h75_78 : Mixed 126042 126067 := mixed_join (b:=126047) h75_76 h76_78
private theorem h72_78 : Mixed 126037 126067 := mixed_join (b:=126042) h72_75 h75_78
private theorem h78_79 : Mixed 126067 126068 := r126067
private theorem h79_80 : Mixed 126068 126079 := g126067
private theorem h80_81 : Mixed 126079 126080 := r126079
private theorem h79_81 : Mixed 126068 126080 := mixed_join (b:=126079) h79_80 h80_81
private theorem h78_81 : Mixed 126067 126080 := mixed_join (b:=126068) h78_79 h79_81
private theorem h81_82 : Mixed 126080 126097 := g126079
private theorem h82_83 : Mixed 126097 126098 := r126097
private theorem h83_84 : Mixed 126098 126107 := g126097
private theorem h82_84 : Mixed 126097 126107 := mixed_join (b:=126098) h82_83 h83_84
private theorem h81_84 : Mixed 126080 126107 := mixed_join (b:=126097) h81_82 h82_84
private theorem h78_84 : Mixed 126067 126107 := mixed_join (b:=126080) h78_81 h81_84
private theorem h72_84 : Mixed 126037 126107 := mixed_join (b:=126067) h72_78 h78_84
private theorem h84_85 : Mixed 126107 126108 := r126107
private theorem h85_86 : Mixed 126108 126127 := g126107
private theorem h86_87 : Mixed 126127 126128 := r126127
private theorem h85_87 : Mixed 126108 126128 := mixed_join (b:=126127) h85_86 h86_87
private theorem h84_87 : Mixed 126107 126128 := mixed_join (b:=126108) h84_85 h85_87
private theorem h87_88 : Mixed 126128 126131 := g126127
private theorem h88_89 : Mixed 126131 126132 := r126131
private theorem h89_90 : Mixed 126132 126143 := g126131
private theorem h88_90 : Mixed 126131 126143 := mixed_join (b:=126132) h88_89 h89_90
private theorem h87_90 : Mixed 126128 126143 := mixed_join (b:=126131) h87_88 h88_90
private theorem h84_90 : Mixed 126107 126143 := mixed_join (b:=126128) h84_87 h87_90
private theorem h90_91 : Mixed 126143 126144 := r126143
private theorem h91_92 : Mixed 126144 126151 := g126143
private theorem h92_93 : Mixed 126151 126152 := r126151
private theorem h91_93 : Mixed 126144 126152 := mixed_join (b:=126151) h91_92 h92_93
private theorem h90_93 : Mixed 126143 126152 := mixed_join (b:=126144) h90_91 h91_93
private theorem h93_94 : Mixed 126152 126173 := g126151
private theorem h94_95 : Mixed 126173 126174 := r126173
private theorem h95_96 : Mixed 126174 126199 := g126173
private theorem h94_96 : Mixed 126173 126199 := mixed_join (b:=126174) h94_95 h95_96
private theorem h93_96 : Mixed 126152 126199 := mixed_join (b:=126173) h93_94 h94_96
private theorem h90_96 : Mixed 126143 126199 := mixed_join (b:=126152) h90_93 h93_96
private theorem h84_96 : Mixed 126107 126199 := mixed_join (b:=126143) h84_90 h90_96
private theorem h72_96 : Mixed 126037 126199 := mixed_join (b:=126107) h72_84 h84_96
private theorem h48_96 : Mixed 125927 126199 := mixed_join (b:=126037) h48_72 h72_96
private theorem h0_96 : Mixed 125651 126199 := mixed_join (b:=125927) h0_48 h48_96
public theorem rows : Mixed 125651 126199 := h0_96
end ButheNumeric.Rect.RectGroup248
