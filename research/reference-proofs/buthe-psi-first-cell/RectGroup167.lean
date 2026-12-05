module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup167
private theorem s80849x0_1 : Sum (candidate 80849) 1 145 (-526) := checked (by decide +kernel)
private theorem p80849x0_1 : Sum (page 80849) 0 32 11430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80849x1_2 : Sum (page 80849) 32 32 (-9110) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80849x2_3 : Sum (page 80849) 64 19 1832 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80849x1_3 : Sum (page 80849) 32 51 (-7278) := join (a:=32) (n:=32) (m:=19) (z:=(-9110)) (w:=1832) p80849x1_2 p80849x2_3
private theorem p80849x0_3 : Sum (page 80849) 0 83 4152 := join (a:=0) (n:=32) (m:=51) (z:=11430) (w:=(-7278)) p80849x0_1 p80849x1_3
private theorem r80849 : Mixed 80849 80850 := rect_one (certify (K:=145) (blocks:=83) (s:=(-526)) (t:=4152) (by decide +kernel) s80849x0_1 p80849x0_3 (by decide +kernel))
private theorem g80849 : Mixed 80850 80863 := from_sparse (skip_interval (n:=13) (w:=0x2058100602038200a0201811d202) (by decide +kernel))
private theorem s80863x0_1 : Sum (candidate 80863) 1 145 (-544) := checked (by decide +kernel)
private theorem p80863x0_1 : Sum (page 80863) 0 32 11411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80863x1_2 : Sum (page 80863) 32 32 (-9080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80863x2_3 : Sum (page 80863) 64 19 1839 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80863x1_3 : Sum (page 80863) 32 51 (-7241) := join (a:=32) (n:=32) (m:=19) (z:=(-9080)) (w:=1839) p80863x1_2 p80863x2_3
private theorem p80863x0_3 : Sum (page 80863) 0 83 4170 := join (a:=0) (n:=32) (m:=51) (z:=11411) (w:=(-7241)) p80863x0_1 p80863x1_3
private theorem r80863 : Mixed 80863 80864 := rect_one (certify (K:=145) (blocks:=83) (s:=(-544)) (t:=4170) (by decide +kernel) s80863x0_1 p80863x0_3 (by decide +kernel))
private theorem g80863 : Mixed 80864 80897 := from_sparse (skip_interval (n:=33) (w:=0x4f0180852040b8080608178080a04048083a100f80806043e8081a08018082204608083620) (by decide +kernel))
private theorem s80897x0_1 : Sum (candidate 80897) 1 145 (-359) := checked (by decide +kernel)
private theorem p80897x0_1 : Sum (page 80897) 0 32 11330 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80897x1_2 : Sum (page 80897) 32 32 (-9127) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80897x2_3 : Sum (page 80897) 64 19 1782 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80897x1_3 : Sum (page 80897) 32 51 (-7345) := join (a:=32) (n:=32) (m:=19) (z:=(-9127)) (w:=1782) p80897x1_2 p80897x2_3
private theorem p80897x0_3 : Sum (page 80897) 0 83 3985 := join (a:=0) (n:=32) (m:=51) (z:=11330) (w:=(-7345)) p80897x0_1 p80897x1_3
private theorem r80897 : Mixed 80897 80898 := rect_one (certify (K:=145) (blocks:=83) (s:=(-359)) (t:=3985) (by decide +kernel) s80897x0_1 p80897x0_3 (by decide +kernel))
private theorem g80897 : Mixed 80898 80909 := from_sparse (skip_interval (n:=11) (w:=0x100602028202202048106202) (by decide +kernel))
private theorem s80909x0_1 : Sum (candidate 80909) 1 145 (-336) := checked (by decide +kernel)
private theorem p80909x0_1 : Sum (page 80909) 0 32 11353 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80909x1_2 : Sum (page 80909) 32 32 (-9158) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80909x2_3 : Sum (page 80909) 64 19 1767 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80909x1_3 : Sum (page 80909) 32 51 (-7391) := join (a:=32) (n:=32) (m:=19) (z:=(-9158)) (w:=1767) p80909x1_2 p80909x2_3
private theorem p80909x0_3 : Sum (page 80909) 0 83 3962 := join (a:=0) (n:=32) (m:=51) (z:=11353) (w:=(-7391)) p80909x0_1 p80909x1_3
private theorem r80909 : Mixed 80909 80910 := rect_one (certify (K:=145) (blocks:=83) (s:=(-336)) (t:=3962) (by decide +kernel) s80909x0_1 p80909x0_3 (by decide +kernel))
private theorem g80909 : Mixed 80910 80911 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s80911x0_1 : Sum (candidate 80911) 1 145 (-336) := checked (by decide +kernel)
private theorem p80911x0_1 : Sum (page 80911) 0 32 11376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80911x1_2 : Sum (page 80911) 32 32 (-9178) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80911x2_3 : Sum (page 80911) 64 19 1764 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80911x1_3 : Sum (page 80911) 32 51 (-7414) := join (a:=32) (n:=32) (m:=19) (z:=(-9178)) (w:=1764) p80911x1_2 p80911x2_3
private theorem p80911x0_3 : Sum (page 80911) 0 83 3962 := join (a:=0) (n:=32) (m:=51) (z:=11376) (w:=(-7414)) p80911x0_1 p80911x1_3
private theorem r80911 : Mixed 80911 80912 := rect_one (certify (K:=145) (blocks:=83) (s:=(-336)) (t:=3962) (by decide +kernel) s80911x0_1 p80911x0_3 (by decide +kernel))
private theorem g80911 : Mixed 80912 80917 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem s80917x0_1 : Sum (candidate 80917) 1 145 (-351) := checked (by decide +kernel)
private theorem p80917x0_1 : Sum (page 80917) 0 32 11366 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80917x1_2 : Sum (page 80917) 32 32 (-9177) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80917x2_3 : Sum (page 80917) 64 19 1788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80917x1_3 : Sum (page 80917) 32 51 (-7389) := join (a:=32) (n:=32) (m:=19) (z:=(-9177)) (w:=1788) p80917x1_2 p80917x2_3
private theorem p80917x0_3 : Sum (page 80917) 0 83 3977 := join (a:=0) (n:=32) (m:=51) (z:=11366) (w:=(-7389)) p80917x0_1 p80917x1_3
private theorem r80917 : Mixed 80917 80918 := rect_one (certify (K:=145) (blocks:=83) (s:=(-351)) (t:=3977) (by decide +kernel) s80917x0_1 p80917x0_3 (by decide +kernel))
private theorem g80917 : Mixed 80918 80923 := from_sparse (skip_interval (n:=5) (w:=0x2098204a02) (by decide +kernel))
private theorem s80923x0_1 : Sum (candidate 80923) 1 145 (-348) := checked (by decide +kernel)
private theorem p80923x0_1 : Sum (page 80923) 0 32 11360 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80923x1_2 : Sum (page 80923) 32 32 (-9182) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80923x2_3 : Sum (page 80923) 64 19 1796 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80923x1_3 : Sum (page 80923) 32 51 (-7386) := join (a:=32) (n:=32) (m:=19) (z:=(-9182)) (w:=1796) p80923x1_2 p80923x2_3
private theorem p80923x0_3 : Sum (page 80923) 0 83 3974 := join (a:=0) (n:=32) (m:=51) (z:=11360) (w:=(-7386)) p80923x0_1 p80923x1_3
private theorem r80923 : Mixed 80923 80924 := rect_one (certify (K:=145) (blocks:=83) (s:=(-348)) (t:=3974) (by decide +kernel) s80923x0_1 p80923x0_3 (by decide +kernel))
private theorem g80923 : Mixed 80924 80929 := from_sparse (skip_interval (n:=5) (w:=0x20038080604) (by decide +kernel))
private theorem s80929x0_1 : Sum (candidate 80929) 1 145 (-345) := checked (by decide +kernel)
private theorem p80929x0_1 : Sum (page 80929) 0 32 11365 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80929x1_2 : Sum (page 80929) 32 32 (-9190) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80929x2_3 : Sum (page 80929) 64 19 1796 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80929x1_3 : Sum (page 80929) 32 51 (-7394) := join (a:=32) (n:=32) (m:=19) (z:=(-9190)) (w:=1796) p80929x1_2 p80929x2_3
private theorem p80929x0_3 : Sum (page 80929) 0 83 3971 := join (a:=0) (n:=32) (m:=51) (z:=11365) (w:=(-7394)) p80929x0_1 p80929x1_3
private theorem r80929 : Mixed 80929 80930 := rect_one (certify (K:=145) (blocks:=83) (s:=(-345)) (t:=3971) (by decide +kernel) s80929x0_1 p80929x0_3 (by decide +kernel))
private theorem g80929 : Mixed 80930 80933 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s80933x0_1 : Sum (candidate 80933) 1 145 (-353) := checked (by decide +kernel)
private theorem p80933x0_1 : Sum (page 80933) 0 32 11367 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80933x1_2 : Sum (page 80933) 32 32 (-9181) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80933x2_3 : Sum (page 80933) 64 19 1793 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80933x1_3 : Sum (page 80933) 32 51 (-7388) := join (a:=32) (n:=32) (m:=19) (z:=(-9181)) (w:=1793) p80933x1_2 p80933x2_3
private theorem p80933x0_3 : Sum (page 80933) 0 83 3979 := join (a:=0) (n:=32) (m:=51) (z:=11367) (w:=(-7388)) p80933x0_1 p80933x1_3
private theorem r80933 : Mixed 80933 80934 := rect_one (certify (K:=145) (blocks:=83) (s:=(-353)) (t:=3979) (by decide +kernel) s80933x0_1 p80933x0_3 (by decide +kernel))
private theorem g80933 : Mixed 80934 80953 := from_sparse (skip_interval (n:=19) (w:=0x215202018107a02028400602038103a02048200a02) (by decide +kernel))
private theorem s80953x0_1 : Sum (candidate 80953) 1 145 (-347) := checked (by decide +kernel)
private theorem p80953x0_1 : Sum (page 80953) 0 32 11410 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80953x1_2 : Sum (page 80953) 32 32 (-9211) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80953x2_3 : Sum (page 80953) 64 19 1774 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80953x1_3 : Sum (page 80953) 32 51 (-7437) := join (a:=32) (n:=32) (m:=19) (z:=(-9211)) (w:=1774) p80953x1_2 p80953x2_3
private theorem p80953x0_3 : Sum (page 80953) 0 83 3973 := join (a:=0) (n:=32) (m:=51) (z:=11410) (w:=(-7437)) p80953x0_1 p80953x1_3
private theorem r80953 : Mixed 80953 80954 := rect_one (certify (K:=145) (blocks:=83) (s:=(-347)) (t:=3973) (by decide +kernel) s80953x0_1 p80953x0_3 (by decide +kernel))
private theorem g80953 : Mixed 80954 80963 := from_sparse (skip_interval (n:=9) (w:=0x2019002602248101202) (by decide +kernel))
private theorem s80963x0_1 : Sum (candidate 80963) 1 145 (-351) := checked (by decide +kernel)
private theorem p80963x0_1 : Sum (page 80963) 0 32 11377 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80963x1_2 : Sum (page 80963) 32 32 (-9188) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80963x2_3 : Sum (page 80963) 64 19 1788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80963x1_3 : Sum (page 80963) 32 51 (-7400) := join (a:=32) (n:=32) (m:=19) (z:=(-9188)) (w:=1788) p80963x1_2 p80963x2_3
private theorem p80963x0_3 : Sum (page 80963) 0 83 3977 := join (a:=0) (n:=32) (m:=51) (z:=11377) (w:=(-7400)) p80963x0_1 p80963x1_3
private theorem r80963 : Mixed 80963 80964 := rect_one (certify (K:=145) (blocks:=83) (s:=(-351)) (t:=3977) (by decide +kernel) s80963x0_1 p80963x0_3 (by decide +kernel))
private theorem g80963 : Mixed 80964 80989 := from_sparse (skip_interval (n:=25) (w:=0x4368080608038085e04018081a100c8083604058080e08018080a04) (by decide +kernel))
private theorem s80989x0_1 : Sum (candidate 80989) 1 145 (-386) := checked (by decide +kernel)
private theorem p80989x0_1 : Sum (page 80989) 0 32 11353 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80989x1_2 : Sum (page 80989) 32 32 (-9147) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80989x2_3 : Sum (page 80989) 64 19 1806 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80989x1_3 : Sum (page 80989) 32 51 (-7341) := join (a:=32) (n:=32) (m:=19) (z:=(-9147)) (w:=1806) p80989x1_2 p80989x2_3
private theorem p80989x0_3 : Sum (page 80989) 0 83 4012 := join (a:=0) (n:=32) (m:=51) (z:=11353) (w:=(-7341)) p80989x0_1 p80989x1_3
private theorem r80989 : Mixed 80989 80990 := rect_one (certify (K:=145) (blocks:=83) (s:=(-386)) (t:=4012) (by decide +kernel) s80989x0_1 p80989x0_3 (by decide +kernel))
private theorem g80989 : Mixed 80990 81001 := from_sparse (skip_interval (n:=11) (w:=0x20d602018100a02058801202) (by decide +kernel))
private theorem s81001x0_1 : Sum (candidate 81001) 1 145 (-388) := checked (by decide +kernel)
private theorem p81001x0_1 : Sum (page 81001) 0 32 11348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81001x1_2 : Sum (page 81001) 32 32 (-9171) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81001x2_3 : Sum (page 81001) 64 19 1837 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81001x1_3 : Sum (page 81001) 32 51 (-7334) := join (a:=32) (n:=32) (m:=19) (z:=(-9171)) (w:=1837) p81001x1_2 p81001x2_3
private theorem p81001x0_3 : Sum (page 81001) 0 83 4014 := join (a:=0) (n:=32) (m:=51) (z:=11348) (w:=(-7334)) p81001x0_1 p81001x1_3
private theorem r81001 : Mixed 81001 81002 := rect_one (certify (K:=145) (blocks:=83) (s:=(-388)) (t:=4014) (by decide +kernel) s81001x0_1 p81001x0_3 (by decide +kernel))
private theorem g81001 : Mixed 81002 81013 := from_sparse (skip_interval (n:=11) (w:=0x100e02048407602028100602) (by decide +kernel))
private theorem s81013x0_1 : Sum (candidate 81013) 1 145 (-334) := checked (by decide +kernel)
private theorem p81013x0_1 : Sum (page 81013) 0 32 11299 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81013x1_2 : Sum (page 81013) 32 32 (-9186) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81013x2_3 : Sum (page 81013) 64 19 1847 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81013x1_3 : Sum (page 81013) 32 51 (-7339) := join (a:=32) (n:=32) (m:=19) (z:=(-9186)) (w:=1847) p81013x1_2 p81013x2_3
private theorem p81013x0_3 : Sum (page 81013) 0 83 3960 := join (a:=0) (n:=32) (m:=51) (z:=11299) (w:=(-7339)) p81013x0_1 p81013x1_3
private theorem r81013 : Mixed 81013 81014 := rect_one (certify (K:=145) (blocks:=83) (s:=(-334)) (t:=3960) (by decide +kernel) s81013x0_1 p81013x0_3 (by decide +kernel))
private theorem g81013 : Mixed 81014 81017 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s81017x0_1 : Sum (candidate 81017) 1 145 (-346) := checked (by decide +kernel)
private theorem p81017x0_1 : Sum (page 81017) 0 32 11317 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81017x1_2 : Sum (page 81017) 32 32 (-9192) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81017x2_3 : Sum (page 81017) 64 19 1847 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81017x1_3 : Sum (page 81017) 32 51 (-7345) := join (a:=32) (n:=32) (m:=19) (z:=(-9192)) (w:=1847) p81017x1_2 p81017x2_3
private theorem p81017x0_3 : Sum (page 81017) 0 83 3972 := join (a:=0) (n:=32) (m:=51) (z:=11317) (w:=(-7345)) p81017x0_1 p81017x1_3
private theorem r81017 : Mixed 81017 81018 := rect_one (certify (K:=145) (blocks:=83) (s:=(-346)) (t:=3972) (by decide +kernel) s81017x0_1 p81017x0_3 (by decide +kernel))
private theorem g81017 : Mixed 81018 81019 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s81019x0_1 : Sum (candidate 81019) 1 145 (-343) := checked (by decide +kernel)
private theorem p81019x0_1 : Sum (page 81019) 0 32 11298 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81019x1_2 : Sum (page 81019) 32 32 (-9192) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81019x2_3 : Sum (page 81019) 64 19 1863 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81019x1_3 : Sum (page 81019) 32 51 (-7329) := join (a:=32) (n:=32) (m:=19) (z:=(-9192)) (w:=1863) p81019x1_2 p81019x2_3
private theorem p81019x0_3 : Sum (page 81019) 0 83 3969 := join (a:=0) (n:=32) (m:=51) (z:=11298) (w:=(-7329)) p81019x0_1 p81019x1_3
private theorem r81019 : Mixed 81019 81020 := rect_one (certify (K:=145) (blocks:=83) (s:=(-343)) (t:=3969) (by decide +kernel) s81019x0_1 p81019x0_3 (by decide +kernel))
private theorem g81019 : Mixed 81020 81023 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s81023x0_1 : Sum (candidate 81023) 1 145 (-348) := checked (by decide +kernel)
private theorem p81023x0_1 : Sum (page 81023) 0 32 11312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81023x1_2 : Sum (page 81023) 32 32 (-9209) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81023x2_3 : Sum (page 81023) 64 19 1871 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81023x1_3 : Sum (page 81023) 32 51 (-7338) := join (a:=32) (n:=32) (m:=19) (z:=(-9209)) (w:=1871) p81023x1_2 p81023x2_3
private theorem p81023x0_3 : Sum (page 81023) 0 83 3974 := join (a:=0) (n:=32) (m:=51) (z:=11312) (w:=(-7338)) p81023x0_1 p81023x1_3
private theorem r81023 : Mixed 81023 81024 := rect_one (certify (K:=145) (blocks:=83) (s:=(-348)) (t:=3974) (by decide +kernel) s81023x0_1 p81023x0_3 (by decide +kernel))
private theorem g81023 : Mixed 81024 81031 := from_sparse (skip_interval (n:=7) (w:=0x81a040d8083280) (by decide +kernel))
private theorem s81031x0_1 : Sum (candidate 81031) 1 145 (-391) := checked (by decide +kernel)
private theorem p81031x0_1 : Sum (page 81031) 0 32 11330 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81031x1_2 : Sum (page 81031) 32 32 (-9180) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81031x2_3 : Sum (page 81031) 64 19 1867 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81031x1_3 : Sum (page 81031) 32 51 (-7313) := join (a:=32) (n:=32) (m:=19) (z:=(-9180)) (w:=1867) p81031x1_2 p81031x2_3
private theorem p81031x0_3 : Sum (page 81031) 0 83 4017 := join (a:=0) (n:=32) (m:=51) (z:=11330) (w:=(-7313)) p81031x0_1 p81031x1_3
private theorem r81031 : Mixed 81031 81032 := rect_one (certify (K:=145) (blocks:=83) (s:=(-391)) (t:=4017) (by decide +kernel) s81031x0_1 p81031x0_3 (by decide +kernel))
private theorem g81031 : Mixed 81032 81041 := from_sparse (skip_interval (n:=9) (w:=0x10018081604028080608) (by decide +kernel))
private theorem s81041x0_1 : Sum (candidate 81041) 1 145 (-384) := checked (by decide +kernel)
private theorem p81041x0_1 : Sum (page 81041) 0 32 11343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81041x1_2 : Sum (page 81041) 32 32 (-9193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81041x2_3 : Sum (page 81041) 64 19 1860 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81041x1_3 : Sum (page 81041) 32 51 (-7333) := join (a:=32) (n:=32) (m:=19) (z:=(-9193)) (w:=1860) p81041x1_2 p81041x2_3
private theorem p81041x0_3 : Sum (page 81041) 0 83 4010 := join (a:=0) (n:=32) (m:=51) (z:=11343) (w:=(-7333)) p81041x0_1 p81041x1_3
private theorem r81041 : Mixed 81041 81042 := rect_one (certify (K:=145) (blocks:=83) (s:=(-384)) (t:=4010) (by decide +kernel) s81041x0_1 p81041x0_3 (by decide +kernel))
private theorem g81041 : Mixed 81042 81043 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s81043x0_1 : Sum (candidate 81043) 1 145 (-387) := checked (by decide +kernel)
private theorem p81043x0_1 : Sum (page 81043) 0 32 11351 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81043x1_2 : Sum (page 81043) 32 32 (-9204) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81043x2_3 : Sum (page 81043) 64 19 1866 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81043x1_3 : Sum (page 81043) 32 51 (-7338) := join (a:=32) (n:=32) (m:=19) (z:=(-9204)) (w:=1866) p81043x1_2 p81043x2_3
private theorem p81043x0_3 : Sum (page 81043) 0 83 4013 := join (a:=0) (n:=32) (m:=51) (z:=11351) (w:=(-7338)) p81043x0_1 p81043x1_3
private theorem r81043 : Mixed 81043 81044 := rect_one (certify (K:=145) (blocks:=83) (s:=(-387)) (t:=4013) (by decide +kernel) s81043x0_1 p81043x0_3 (by decide +kernel))
private theorem g81043 : Mixed 81044 81047 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s81047x0_1 : Sum (candidate 81047) 1 145 (-391) := checked (by decide +kernel)
private theorem p81047x0_1 : Sum (page 81047) 0 32 11362 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81047x1_2 : Sum (page 81047) 32 32 (-9208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81047x2_3 : Sum (page 81047) 64 19 1863 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81047x1_3 : Sum (page 81047) 32 51 (-7345) := join (a:=32) (n:=32) (m:=19) (z:=(-9208)) (w:=1863) p81047x1_2 p81047x2_3
private theorem p81047x0_3 : Sum (page 81047) 0 83 4017 := join (a:=0) (n:=32) (m:=51) (z:=11362) (w:=(-7345)) p81047x0_1 p81047x1_3
private theorem r81047 : Mixed 81047 81048 := rect_one (certify (K:=145) (blocks:=83) (s:=(-391)) (t:=4017) (by decide +kernel) s81047x0_1 p81047x0_3 (by decide +kernel))
private theorem g81047 : Mixed 81048 81049 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s81049x0_1 : Sum (candidate 81049) 1 145 (-380) := checked (by decide +kernel)
private theorem p81049x0_1 : Sum (page 81049) 0 32 11373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81049x1_2 : Sum (page 81049) 32 32 (-9227) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81049x2_3 : Sum (page 81049) 64 19 1860 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81049x1_3 : Sum (page 81049) 32 51 (-7367) := join (a:=32) (n:=32) (m:=19) (z:=(-9227)) (w:=1860) p81049x1_2 p81049x2_3
private theorem p81049x0_3 : Sum (page 81049) 0 83 4006 := join (a:=0) (n:=32) (m:=51) (z:=11373) (w:=(-7367)) p81049x0_1 p81049x1_3
private theorem r81049 : Mixed 81049 81050 := rect_one (certify (K:=145) (blocks:=83) (s:=(-380)) (t:=4006) (by decide +kernel) s81049x0_1 p81049x0_3 (by decide +kernel))
private theorem g81049 : Mixed 81050 81071 := from_sparse (skip_interval (n:=21) (w:=0x2018100e02028201202338101602018800a02038100602) (by decide +kernel))
private theorem s81071x0_1 : Sum (candidate 81071) 1 145 (-456) := checked (by decide +kernel)
private theorem p81071x0_1 : Sum (page 81071) 0 32 11392 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81071x1_2 : Sum (page 81071) 32 32 (-9172) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81071x2_3 : Sum (page 81071) 64 19 1862 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81071x1_3 : Sum (page 81071) 32 51 (-7310) := join (a:=32) (n:=32) (m:=19) (z:=(-9172)) (w:=1862) p81071x1_2 p81071x2_3
private theorem p81071x0_3 : Sum (page 81071) 0 83 4082 := join (a:=0) (n:=32) (m:=51) (z:=11392) (w:=(-7310)) p81071x0_1 p81071x1_3
private theorem r81071 : Mixed 81071 81072 := rect_one (certify (K:=145) (blocks:=83) (s:=(-456)) (t:=4082) (by decide +kernel) s81071x0_1 p81071x0_3 (by decide +kernel))
private theorem g81071 : Mixed 81072 81077 := from_sparse (skip_interval (n:=5) (w:=0x4018082210) (by decide +kernel))
private theorem s81077x0_1 : Sum (candidate 81077) 1 145 (-475) := checked (by decide +kernel)
private theorem p81077x0_1 : Sum (page 81077) 0 32 11391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81077x1_2 : Sum (page 81077) 32 32 (-9161) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81077x2_3 : Sum (page 81077) 64 19 1871 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81077x1_3 : Sum (page 81077) 32 51 (-7290) := join (a:=32) (n:=32) (m:=19) (z:=(-9161)) (w:=1871) p81077x1_2 p81077x2_3
private theorem p81077x0_3 : Sum (page 81077) 0 83 4101 := join (a:=0) (n:=32) (m:=51) (z:=11391) (w:=(-7290)) p81077x0_1 p81077x1_3
private theorem r81077 : Mixed 81077 81078 := rect_one (certify (K:=145) (blocks:=83) (s:=(-475)) (t:=4101) (by decide +kernel) s81077x0_1 p81077x0_3 (by decide +kernel))
private theorem g81077 : Mixed 81078 81083 := from_sparse (skip_interval (n:=5) (w:=0x228820b202) (by decide +kernel))
private theorem s81083x0_1 : Sum (candidate 81083) 1 145 (-459) := checked (by decide +kernel)
private theorem p81083x0_1 : Sum (page 81083) 0 32 11376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81083x1_2 : Sum (page 81083) 32 32 (-9147) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81083x2_3 : Sum (page 81083) 64 19 1856 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81083x1_3 : Sum (page 81083) 32 51 (-7291) := join (a:=32) (n:=32) (m:=19) (z:=(-9147)) (w:=1856) p81083x1_2 p81083x2_3
private theorem p81083x0_3 : Sum (page 81083) 0 83 4085 := join (a:=0) (n:=32) (m:=51) (z:=11376) (w:=(-7291)) p81083x0_1 p81083x1_3
private theorem r81083 : Mixed 81083 81084 := rect_one (certify (K:=145) (blocks:=83) (s:=(-459)) (t:=4085) (by decide +kernel) s81083x0_1 p81083x0_3 (by decide +kernel))
private theorem g81083 : Mixed 81084 81097 := from_sparse (skip_interval (n:=13) (w:=0x8028080604298090640018080a04) (by decide +kernel))
private theorem s81097x0_1 : Sum (candidate 81097) 1 145 (-441) := checked (by decide +kernel)
private theorem p81097x0_1 : Sum (page 81097) 0 32 11357 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81097x1_2 : Sum (page 81097) 32 32 (-9161) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81097x2_3 : Sum (page 81097) 64 19 1871 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81097x1_3 : Sum (page 81097) 32 51 (-7290) := join (a:=32) (n:=32) (m:=19) (z:=(-9161)) (w:=1871) p81097x1_2 p81097x2_3
private theorem p81097x0_3 : Sum (page 81097) 0 83 4067 := join (a:=0) (n:=32) (m:=51) (z:=11357) (w:=(-7290)) p81097x0_1 p81097x1_3
private theorem r81097 : Mixed 81097 81098 := rect_one (certify (K:=145) (blocks:=83) (s:=(-441)) (t:=4067) (by decide +kernel) s81097x0_1 p81097x0_3 (by decide +kernel))
private theorem g81097 : Mixed 81098 81101 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s81101x0_1 : Sum (candidate 81101) 1 145 (-452) := checked (by decide +kernel)
private theorem p81101x0_1 : Sum (page 81101) 0 32 11348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81101x1_2 : Sum (page 81101) 32 32 (-9163) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81101x2_3 : Sum (page 81101) 64 19 1893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81101x1_3 : Sum (page 81101) 32 51 (-7270) := join (a:=32) (n:=32) (m:=19) (z:=(-9163)) (w:=1893) p81101x1_2 p81101x2_3
private theorem p81101x0_3 : Sum (page 81101) 0 83 4078 := join (a:=0) (n:=32) (m:=51) (z:=11348) (w:=(-7270)) p81101x0_1 p81101x1_3
private theorem r81101 : Mixed 81101 81102 := rect_one (certify (K:=145) (blocks:=83) (s:=(-452)) (t:=4078) (by decide +kernel) s81101x0_1 p81101x0_3 (by decide +kernel))
private theorem g81101 : Mixed 81102 81119 := from_sparse (skip_interval (n:=17) (w:=0x2048100a020e8200602038101a02018401602) (by decide +kernel))
private theorem s81119x0_1 : Sum (candidate 81119) 1 145 (-489) := checked (by decide +kernel)
private theorem p81119x0_1 : Sum (page 81119) 0 32 11295 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81119x1_2 : Sum (page 81119) 32 32 (-9092) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81119x2_3 : Sum (page 81119) 64 19 1912 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81119x1_3 : Sum (page 81119) 32 51 (-7180) := join (a:=32) (n:=32) (m:=19) (z:=(-9092)) (w:=1912) p81119x1_2 p81119x2_3
private theorem p81119x0_3 : Sum (page 81119) 0 83 4115 := join (a:=0) (n:=32) (m:=51) (z:=11295) (w:=(-7180)) p81119x0_1 p81119x1_3
private theorem r81119 : Mixed 81119 81120 := rect_one (certify (K:=145) (blocks:=83) (s:=(-489)) (t:=4115) (by decide +kernel) s81119x0_1 p81119x0_3 (by decide +kernel))
private theorem g81119 : Mixed 81120 81131 := from_sparse (skip_interval (n:=11) (w:=0x806080f808fa04018082e20) (by decide +kernel))
private theorem s81131x0_1 : Sum (candidate 81131) 1 145 (-547) := checked (by decide +kernel)
private theorem p81131x0_1 : Sum (page 81131) 0 32 11334 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81131x1_2 : Sum (page 81131) 32 32 (-9099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81131x2_3 : Sum (page 81131) 64 19 1938 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81131x1_3 : Sum (page 81131) 32 51 (-7161) := join (a:=32) (n:=32) (m:=19) (z:=(-9099)) (w:=1938) p81131x1_2 p81131x2_3
private theorem p81131x0_3 : Sum (page 81131) 0 83 4173 := join (a:=0) (n:=32) (m:=51) (z:=11334) (w:=(-7161)) p81131x0_1 p81131x1_3
private theorem r81131 : Mixed 81131 81132 := rect_one (certify (K:=145) (blocks:=83) (s:=(-547)) (t:=4173) (by decide +kernel) s81131x0_1 p81131x0_3 (by decide +kernel))
private theorem g81131 : Mixed 81132 81157 := from_sparse (skip_interval (n:=25) (w:=0x4028081300038082604018080a081a8080604148080e100d8081a04) (by decide +kernel))
private theorem s81157x0_1 : Sum (candidate 81157) 1 144 (-553) := checked (by decide +kernel)
private theorem p81157x0_1 : Sum (page 81157) 0 32 11327 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81157x1_2 : Sum (page 81157) 32 32 (-9117) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81157x2_3 : Sum (page 81157) 64 19 1944 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81157x1_3 : Sum (page 81157) 32 51 (-7173) := join (a:=32) (n:=32) (m:=19) (z:=(-9117)) (w:=1944) p81157x1_2 p81157x2_3
private theorem p81157x0_3 : Sum (page 81157) 0 83 4154 := join (a:=0) (n:=32) (m:=51) (z:=11327) (w:=(-7173)) p81157x0_1 p81157x1_3
private theorem r81157 : Mixed 81157 81158 := rect_one (certify (K:=144) (blocks:=83) (s:=(-553)) (t:=4154) (by decide +kernel) s81157x0_1 p81157x0_3 (by decide +kernel))
private theorem g81157 : Mixed 81158 81163 := from_sparse (skip_interval (n:=5) (w:=0x28a8200602) (by decide +kernel))
private theorem s81163x0_1 : Sum (candidate 81163) 1 144 (-503) := checked (by decide +kernel)
private theorem p81163x0_1 : Sum (page 81163) 0 32 11326 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81163x1_2 : Sum (page 81163) 32 32 (-9136) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81163x2_3 : Sum (page 81163) 64 19 1914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81163x1_3 : Sum (page 81163) 32 51 (-7222) := join (a:=32) (n:=32) (m:=19) (z:=(-9136)) (w:=1914) p81163x1_2 p81163x2_3
private theorem p81163x0_3 : Sum (page 81163) 0 83 4104 := join (a:=0) (n:=32) (m:=51) (z:=11326) (w:=(-7222)) p81163x0_1 p81163x1_3
private theorem r81163 : Mixed 81163 81164 := rect_one (certify (K:=144) (blocks:=83) (s:=(-503)) (t:=4104) (by decide +kernel) s81163x0_1 p81163x0_3 (by decide +kernel))
private theorem g81163 : Mixed 81164 81173 := from_sparse (skip_interval (n:=9) (w:=0x40480816100b8080604) (by decide +kernel))
private theorem s81173x0_1 : Sum (candidate 81173) 1 144 (-481) := checked (by decide +kernel)
private theorem p81173x0_1 : Sum (page 81173) 0 32 11324 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81173x1_2 : Sum (page 81173) 32 32 (-9138) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81173x2_3 : Sum (page 81173) 64 19 1896 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81173x1_3 : Sum (page 81173) 32 51 (-7242) := join (a:=32) (n:=32) (m:=19) (z:=(-9138)) (w:=1896) p81173x1_2 p81173x2_3
private theorem p81173x0_3 : Sum (page 81173) 0 83 4082 := join (a:=0) (n:=32) (m:=51) (z:=11324) (w:=(-7242)) p81173x0_1 p81173x1_3
private theorem r81173 : Mixed 81173 81174 := rect_one (certify (K:=144) (blocks:=83) (s:=(-481)) (t:=4082) (by decide +kernel) s81173x0_1 p81173x0_3 (by decide +kernel))
private theorem g81173 : Mixed 81174 81181 := from_sparse (skip_interval (n:=7) (w:=0x100e02018203202) (by decide +kernel))
private theorem s81181x0_1 : Sum (candidate 81181) 1 144 (-504) := checked (by decide +kernel)
private theorem p81181x0_1 : Sum (page 81181) 0 32 11330 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81181x1_2 : Sum (page 81181) 32 32 (-9133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81181x2_3 : Sum (page 81181) 64 19 1908 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81181x1_3 : Sum (page 81181) 32 51 (-7225) := join (a:=32) (n:=32) (m:=19) (z:=(-9133)) (w:=1908) p81181x1_2 p81181x2_3
private theorem p81181x0_3 : Sum (page 81181) 0 83 4105 := join (a:=0) (n:=32) (m:=51) (z:=11330) (w:=(-7225)) p81181x0_1 p81181x1_3
private theorem r81181 : Mixed 81181 81182 := rect_one (certify (K:=144) (blocks:=83) (s:=(-504)) (t:=4105) (by decide +kernel) s81181x0_1 p81181x0_3 (by decide +kernel))
private theorem g81181 : Mixed 81182 81197 := from_sparse (skip_interval (n:=15) (w:=0x100602188207a020d8102602028800602) (by decide +kernel))
private theorem s81197x0_1 : Sum (candidate 81197) 1 144 (-502) := checked (by decide +kernel)
private theorem p81197x0_1 : Sum (page 81197) 0 32 11336 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81197x1_2 : Sum (page 81197) 32 32 (-9118) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81197x2_3 : Sum (page 81197) 64 19 1885 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81197x1_3 : Sum (page 81197) 32 51 (-7233) := join (a:=32) (n:=32) (m:=19) (z:=(-9118)) (w:=1885) p81197x1_2 p81197x2_3
private theorem p81197x0_3 : Sum (page 81197) 0 83 4103 := join (a:=0) (n:=32) (m:=51) (z:=11336) (w:=(-7233)) p81197x0_1 p81197x1_3
private theorem r81197 : Mixed 81197 81198 := rect_one (certify (K:=144) (blocks:=83) (s:=(-502)) (t:=4103) (by decide +kernel) s81197x0_1 p81197x0_3 (by decide +kernel))
private theorem g81197 : Mixed 81198 81199 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s81199x0_1 : Sum (candidate 81199) 1 144 (-488) := checked (by decide +kernel)
private theorem p81199x0_1 : Sum (page 81199) 0 32 11327 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81199x1_2 : Sum (page 81199) 32 32 (-9120) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81199x2_3 : Sum (page 81199) 64 19 1882 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81199x1_3 : Sum (page 81199) 32 51 (-7238) := join (a:=32) (n:=32) (m:=19) (z:=(-9120)) (w:=1882) p81199x1_2 p81199x2_3
private theorem p81199x0_3 : Sum (page 81199) 0 83 4089 := join (a:=0) (n:=32) (m:=51) (z:=11327) (w:=(-7238)) p81199x0_1 p81199x1_3
private theorem r81199 : Mixed 81199 81200 := rect_one (certify (K:=144) (blocks:=83) (s:=(-488)) (t:=4089) (by decide +kernel) s81199x0_1 p81199x0_3 (by decide +kernel))
private theorem g81199 : Mixed 81200 81203 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s81203x0_1 : Sum (candidate 81203) 1 144 (-479) := checked (by decide +kernel)
private theorem p81203x0_1 : Sum (page 81203) 0 32 11312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81203x1_2 : Sum (page 81203) 32 32 (-9120) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81203x2_3 : Sum (page 81203) 64 19 1888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81203x1_3 : Sum (page 81203) 32 51 (-7232) := join (a:=32) (n:=32) (m:=19) (z:=(-9120)) (w:=1888) p81203x1_2 p81203x2_3
private theorem p81203x0_3 : Sum (page 81203) 0 83 4080 := join (a:=0) (n:=32) (m:=51) (z:=11312) (w:=(-7232)) p81203x0_1 p81203x1_3
private theorem r81203 : Mixed 81203 81204 := rect_one (certify (K:=144) (blocks:=83) (s:=(-479)) (t:=4080) (by decide +kernel) s81203x0_1 p81203x0_3 (by decide +kernel))
private theorem g81203 : Mixed 81204 81223 := from_sparse (skip_interval (n:=19) (w:=0x80e0401809e2400280806040680a3208048080a04) (by decide +kernel))
private theorem s81223x0_1 : Sum (candidate 81223) 1 144 (-495) := checked (by decide +kernel)
private theorem p81223x0_1 : Sum (page 81223) 0 32 11335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81223x1_2 : Sum (page 81223) 32 32 (-9129) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81223x2_3 : Sum (page 81223) 64 19 1890 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81223x1_3 : Sum (page 81223) 32 51 (-7239) := join (a:=32) (n:=32) (m:=19) (z:=(-9129)) (w:=1890) p81223x1_2 p81223x2_3
private theorem p81223x0_3 : Sum (page 81223) 0 83 4096 := join (a:=0) (n:=32) (m:=51) (z:=11335) (w:=(-7239)) p81223x0_1 p81223x1_3
private theorem r81223 : Mixed 81223 81224 := rect_one (certify (K:=144) (blocks:=83) (s:=(-495)) (t:=4096) (by decide +kernel) s81223x0_1 p81223x0_3 (by decide +kernel))
private theorem g81223 : Mixed 81224 81233 := from_sparse (skip_interval (n:=9) (w:=0x10018083a04158081208) (by decide +kernel))
private theorem s81233x0_1 : Sum (candidate 81233) 1 144 (-486) := checked (by decide +kernel)
private theorem p81233x0_1 : Sum (page 81233) 0 32 11328 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81233x1_2 : Sum (page 81233) 32 32 (-9146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81233x2_3 : Sum (page 81233) 64 19 1905 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81233x1_3 : Sum (page 81233) 32 51 (-7241) := join (a:=32) (n:=32) (m:=19) (z:=(-9146)) (w:=1905) p81233x1_2 p81233x2_3
private theorem p81233x0_3 : Sum (page 81233) 0 83 4087 := join (a:=0) (n:=32) (m:=51) (z:=11328) (w:=(-7241)) p81233x0_1 p81233x1_3
private theorem r81233 : Mixed 81233 81234 := rect_one (certify (K:=144) (blocks:=83) (s:=(-486)) (t:=4087) (by decide +kernel) s81233x0_1 p81233x0_3 (by decide +kernel))
private theorem g81233 : Mixed 81234 81239 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s81239x0_1 : Sum (candidate 81239) 1 144 (-492) := checked (by decide +kernel)
private theorem p81239x0_1 : Sum (page 81239) 0 32 11334 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81239x1_2 : Sum (page 81239) 32 32 (-9130) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81239x2_3 : Sum (page 81239) 64 19 1889 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81239x1_3 : Sum (page 81239) 32 51 (-7241) := join (a:=32) (n:=32) (m:=19) (z:=(-9130)) (w:=1889) p81239x1_2 p81239x2_3
private theorem p81239x0_3 : Sum (page 81239) 0 83 4093 := join (a:=0) (n:=32) (m:=51) (z:=11334) (w:=(-7241)) p81239x0_1 p81239x1_3
private theorem r81239 : Mixed 81239 81240 := rect_one (certify (K:=144) (blocks:=83) (s:=(-492)) (t:=4093) (by decide +kernel) s81239x0_1 p81239x0_3 (by decide +kernel))
private theorem g81239 : Mixed 81240 81281 := from_sparse (skip_interval (n:=41) (w:=0x80048080e040c8080608218096a04018080a100380812040b80816080180982040f8080620388080a04288091208) (by decide +kernel))
private theorem s81281x0_1 : Sum (candidate 81281) 1 144 (-438) := checked (by decide +kernel)
private theorem p81281x0_1 : Sum (page 81281) 0 32 11323 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81281x1_2 : Sum (page 81281) 32 32 (-9133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81281x2_3 : Sum (page 81281) 64 19 1849 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81281x1_3 : Sum (page 81281) 32 51 (-7284) := join (a:=32) (n:=32) (m:=19) (z:=(-9133)) (w:=1849) p81281x1_2 p81281x2_3
private theorem p81281x0_3 : Sum (page 81281) 0 83 4039 := join (a:=0) (n:=32) (m:=51) (z:=11323) (w:=(-7284)) p81281x0_1 p81281x1_3
private theorem r81281 : Mixed 81281 81282 := rect_one (certify (K:=144) (blocks:=83) (s:=(-438)) (t:=4039) (by decide +kernel) s81281x0_1 p81281x0_3 (by decide +kernel))
private theorem g81281 : Mixed 81282 81283 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s81283x0_1 : Sum (candidate 81283) 1 144 (-441) := checked (by decide +kernel)
private theorem p81283x0_1 : Sum (page 81283) 0 32 11333 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81283x1_2 : Sum (page 81283) 32 32 (-9138) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81283x2_3 : Sum (page 81283) 64 19 1847 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81283x1_3 : Sum (page 81283) 32 51 (-7291) := join (a:=32) (n:=32) (m:=19) (z:=(-9138)) (w:=1847) p81283x1_2 p81283x2_3
private theorem p81283x0_3 : Sum (page 81283) 0 83 4042 := join (a:=0) (n:=32) (m:=51) (z:=11333) (w:=(-7291)) p81283x0_1 p81283x1_3
private theorem r81283 : Mixed 81283 81284 := rect_one (certify (K:=144) (blocks:=83) (s:=(-441)) (t:=4042) (by decide +kernel) s81283x0_1 p81283x0_3 (by decide +kernel))
private theorem g81283 : Mixed 81284 81293 := from_sparse (skip_interval (n:=9) (w:=0x4018084a080e8080604) (by decide +kernel))
private theorem s81293x0_1 : Sum (candidate 81293) 1 144 (-482) := checked (by decide +kernel)
private theorem p81293x0_1 : Sum (page 81293) 0 32 11359 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81293x1_2 : Sum (page 81293) 32 32 (-9127) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81293x2_3 : Sum (page 81293) 64 19 1851 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81293x1_3 : Sum (page 81293) 32 51 (-7276) := join (a:=32) (n:=32) (m:=19) (z:=(-9127)) (w:=1851) p81293x1_2 p81293x2_3
private theorem p81293x0_3 : Sum (page 81293) 0 83 4083 := join (a:=0) (n:=32) (m:=51) (z:=11359) (w:=(-7276)) p81293x0_1 p81293x1_3
private theorem r81293 : Mixed 81293 81294 := rect_one (certify (K:=144) (blocks:=83) (s:=(-482)) (t:=4083) (by decide +kernel) s81293x0_1 p81293x0_3 (by decide +kernel))
private theorem g81293 : Mixed 81294 81299 := from_sparse (skip_interval (n:=5) (w:=0x20d8400a02) (by decide +kernel))
private theorem s81299x0_1 : Sum (candidate 81299) 1 144 (-494) := checked (by decide +kernel)
private theorem p81299x0_1 : Sum (page 81299) 0 32 11355 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81299x1_2 : Sum (page 81299) 32 32 (-9116) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81299x2_3 : Sum (page 81299) 64 19 1856 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81299x1_3 : Sum (page 81299) 32 51 (-7260) := join (a:=32) (n:=32) (m:=19) (z:=(-9116)) (w:=1856) p81299x1_2 p81299x2_3
private theorem p81299x0_3 : Sum (page 81299) 0 83 4095 := join (a:=0) (n:=32) (m:=51) (z:=11355) (w:=(-7260)) p81299x0_1 p81299x1_3
private theorem r81299 : Mixed 81299 81300 := rect_one (certify (K:=144) (blocks:=83) (s:=(-494)) (t:=4095) (by decide +kernel) s81299x0_1 p81299x0_3 (by decide +kernel))
private theorem g81299 : Mixed 81300 81307 := from_sparse (skip_interval (n:=7) (w:=0x80a08018081604) (by decide +kernel))
private theorem s81307x0_1 : Sum (candidate 81307) 1 144 (-465) := checked (by decide +kernel)
private theorem p81307x0_1 : Sum (page 81307) 0 32 11304 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81307x1_2 : Sum (page 81307) 32 32 (-9077) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81307x2_3 : Sum (page 81307) 64 19 1839 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81307x1_3 : Sum (page 81307) 32 51 (-7238) := join (a:=32) (n:=32) (m:=19) (z:=(-9077)) (w:=1839) p81307x1_2 p81307x2_3
private theorem p81307x0_3 : Sum (page 81307) 0 83 4066 := join (a:=0) (n:=32) (m:=51) (z:=11304) (w:=(-7238)) p81307x0_1 p81307x1_3
private theorem r81307 : Mixed 81307 81308 := rect_one (certify (K:=144) (blocks:=83) (s:=(-465)) (t:=4066) (by decide +kernel) s81307x0_1 p81307x0_3 (by decide +kernel))
private theorem g81307 : Mixed 81308 81331 := from_sparse (skip_interval (n:=23) (w:=0x94e1001808320405808060803809d204048083e20088080604) (by decide +kernel))
private theorem s81331x0_1 : Sum (candidate 81331) 1 144 (-425) := checked (by decide +kernel)
private theorem p81331x0_1 : Sum (page 81331) 0 32 11284 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81331x1_2 : Sum (page 81331) 32 32 (-9072) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81331x2_3 : Sum (page 81331) 64 19 1814 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81331x1_3 : Sum (page 81331) 32 51 (-7258) := join (a:=32) (n:=32) (m:=19) (z:=(-9072)) (w:=1814) p81331x1_2 p81331x2_3
private theorem p81331x0_3 : Sum (page 81331) 0 83 4026 := join (a:=0) (n:=32) (m:=51) (z:=11284) (w:=(-7258)) p81331x0_1 p81331x1_3
private theorem r81331 : Mixed 81331 81332 := rect_one (certify (K:=144) (blocks:=83) (s:=(-425)) (t:=4026) (by decide +kernel) s81331x0_1 p81331x0_3 (by decide +kernel))
private theorem g81331 : Mixed 81332 81343 := from_sparse (skip_interval (n:=11) (w:=0x81a04018094608028081204) (by decide +kernel))
private theorem s81343x0_1 : Sum (candidate 81343) 1 144 (-421) := checked (by decide +kernel)
private theorem p81343x0_1 : Sum (page 81343) 0 32 11320 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81343x1_2 : Sum (page 81343) 32 32 (-9117) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81343x2_3 : Sum (page 81343) 64 19 1819 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81343x1_3 : Sum (page 81343) 32 51 (-7298) := join (a:=32) (n:=32) (m:=19) (z:=(-9117)) (w:=1819) p81343x1_2 p81343x2_3
private theorem p81343x0_3 : Sum (page 81343) 0 83 4022 := join (a:=0) (n:=32) (m:=51) (z:=11320) (w:=(-7298)) p81343x0_1 p81343x1_3
private theorem r81343 : Mixed 81343 81344 := rect_one (certify (K:=144) (blocks:=83) (s:=(-421)) (t:=4022) (by decide +kernel) s81343x0_1 p81343x0_3 (by decide +kernel))
private theorem g81343 : Mixed 81344 81349 := from_sparse (skip_interval (n:=5) (w:=0x4038080640) (by decide +kernel))
private theorem s81349x0_1 : Sum (candidate 81349) 1 144 (-426) := checked (by decide +kernel)
private theorem p81349x0_1 : Sum (page 81349) 0 32 11291 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81349x1_2 : Sum (page 81349) 32 32 (-9091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81349x2_3 : Sum (page 81349) 64 19 1827 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81349x1_3 : Sum (page 81349) 32 51 (-7264) := join (a:=32) (n:=32) (m:=19) (z:=(-9091)) (w:=1827) p81349x1_2 p81349x2_3
private theorem p81349x0_3 : Sum (page 81349) 0 83 4027 := join (a:=0) (n:=32) (m:=51) (z:=11291) (w:=(-7264)) p81349x0_1 p81349x1_3
private theorem r81349 : Mixed 81349 81350 := rect_one (certify (K:=144) (blocks:=83) (s:=(-426)) (t:=4027) (by decide +kernel) s81349x0_1 p81349x0_3 (by decide +kernel))
private theorem g81349 : Mixed 81350 81353 := from_sparse (skip_interval (n:=3) (w:=0x203602) (by decide +kernel))
private theorem s81353x0_1 : Sum (candidate 81353) 1 144 (-416) := checked (by decide +kernel)
private theorem p81353x0_1 : Sum (page 81353) 0 32 11309 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81353x1_2 : Sum (page 81353) 32 32 (-9114) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81353x2_3 : Sum (page 81353) 64 19 1822 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p81353x1_3 : Sum (page 81353) 32 51 (-7292) := join (a:=32) (n:=32) (m:=19) (z:=(-9114)) (w:=1822) p81353x1_2 p81353x2_3
private theorem p81353x0_3 : Sum (page 81353) 0 83 4017 := join (a:=0) (n:=32) (m:=51) (z:=11309) (w:=(-7292)) p81353x0_1 p81353x1_3
private theorem r81353 : Mixed 81353 81354 := rect_one (certify (K:=144) (blocks:=83) (s:=(-416)) (t:=4017) (by decide +kernel) s81353x0_1 p81353x0_3 (by decide +kernel))
private theorem g81353 : Mixed 81354 81359 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem h0_1 : Mixed 80849 80850 := r80849
private theorem h1_2 : Mixed 80850 80863 := g80849
private theorem h2_3 : Mixed 80863 80864 := r80863
private theorem h1_3 : Mixed 80850 80864 := mixed_join (b:=80863) h1_2 h2_3
private theorem h0_3 : Mixed 80849 80864 := mixed_join (b:=80850) h0_1 h1_3
private theorem h3_4 : Mixed 80864 80897 := g80863
private theorem h4_5 : Mixed 80897 80898 := r80897
private theorem h5_6 : Mixed 80898 80909 := g80897
private theorem h4_6 : Mixed 80897 80909 := mixed_join (b:=80898) h4_5 h5_6
private theorem h3_6 : Mixed 80864 80909 := mixed_join (b:=80897) h3_4 h4_6
private theorem h0_6 : Mixed 80849 80909 := mixed_join (b:=80864) h0_3 h3_6
private theorem h6_7 : Mixed 80909 80910 := r80909
private theorem h7_8 : Mixed 80910 80911 := g80909
private theorem h8_9 : Mixed 80911 80912 := r80911
private theorem h7_9 : Mixed 80910 80912 := mixed_join (b:=80911) h7_8 h8_9
private theorem h6_9 : Mixed 80909 80912 := mixed_join (b:=80910) h6_7 h7_9
private theorem h9_10 : Mixed 80912 80917 := g80911
private theorem h10_11 : Mixed 80917 80918 := r80917
private theorem h11_12 : Mixed 80918 80923 := g80917
private theorem h10_12 : Mixed 80917 80923 := mixed_join (b:=80918) h10_11 h11_12
private theorem h9_12 : Mixed 80912 80923 := mixed_join (b:=80917) h9_10 h10_12
private theorem h6_12 : Mixed 80909 80923 := mixed_join (b:=80912) h6_9 h9_12
private theorem h0_12 : Mixed 80849 80923 := mixed_join (b:=80909) h0_6 h6_12
private theorem h12_13 : Mixed 80923 80924 := r80923
private theorem h13_14 : Mixed 80924 80929 := g80923
private theorem h14_15 : Mixed 80929 80930 := r80929
private theorem h13_15 : Mixed 80924 80930 := mixed_join (b:=80929) h13_14 h14_15
private theorem h12_15 : Mixed 80923 80930 := mixed_join (b:=80924) h12_13 h13_15
private theorem h15_16 : Mixed 80930 80933 := g80929
private theorem h16_17 : Mixed 80933 80934 := r80933
private theorem h17_18 : Mixed 80934 80953 := g80933
private theorem h16_18 : Mixed 80933 80953 := mixed_join (b:=80934) h16_17 h17_18
private theorem h15_18 : Mixed 80930 80953 := mixed_join (b:=80933) h15_16 h16_18
private theorem h12_18 : Mixed 80923 80953 := mixed_join (b:=80930) h12_15 h15_18
private theorem h18_19 : Mixed 80953 80954 := r80953
private theorem h19_20 : Mixed 80954 80963 := g80953
private theorem h20_21 : Mixed 80963 80964 := r80963
private theorem h19_21 : Mixed 80954 80964 := mixed_join (b:=80963) h19_20 h20_21
private theorem h18_21 : Mixed 80953 80964 := mixed_join (b:=80954) h18_19 h19_21
private theorem h21_22 : Mixed 80964 80989 := g80963
private theorem h22_23 : Mixed 80989 80990 := r80989
private theorem h23_24 : Mixed 80990 81001 := g80989
private theorem h22_24 : Mixed 80989 81001 := mixed_join (b:=80990) h22_23 h23_24
private theorem h21_24 : Mixed 80964 81001 := mixed_join (b:=80989) h21_22 h22_24
private theorem h18_24 : Mixed 80953 81001 := mixed_join (b:=80964) h18_21 h21_24
private theorem h12_24 : Mixed 80923 81001 := mixed_join (b:=80953) h12_18 h18_24
private theorem h0_24 : Mixed 80849 81001 := mixed_join (b:=80923) h0_12 h12_24
private theorem h24_25 : Mixed 81001 81002 := r81001
private theorem h25_26 : Mixed 81002 81013 := g81001
private theorem h26_27 : Mixed 81013 81014 := r81013
private theorem h25_27 : Mixed 81002 81014 := mixed_join (b:=81013) h25_26 h26_27
private theorem h24_27 : Mixed 81001 81014 := mixed_join (b:=81002) h24_25 h25_27
private theorem h27_28 : Mixed 81014 81017 := g81013
private theorem h28_29 : Mixed 81017 81018 := r81017
private theorem h29_30 : Mixed 81018 81019 := g81017
private theorem h28_30 : Mixed 81017 81019 := mixed_join (b:=81018) h28_29 h29_30
private theorem h27_30 : Mixed 81014 81019 := mixed_join (b:=81017) h27_28 h28_30
private theorem h24_30 : Mixed 81001 81019 := mixed_join (b:=81014) h24_27 h27_30
private theorem h30_31 : Mixed 81019 81020 := r81019
private theorem h31_32 : Mixed 81020 81023 := g81019
private theorem h32_33 : Mixed 81023 81024 := r81023
private theorem h31_33 : Mixed 81020 81024 := mixed_join (b:=81023) h31_32 h32_33
private theorem h30_33 : Mixed 81019 81024 := mixed_join (b:=81020) h30_31 h31_33
private theorem h33_34 : Mixed 81024 81031 := g81023
private theorem h34_35 : Mixed 81031 81032 := r81031
private theorem h35_36 : Mixed 81032 81041 := g81031
private theorem h34_36 : Mixed 81031 81041 := mixed_join (b:=81032) h34_35 h35_36
private theorem h33_36 : Mixed 81024 81041 := mixed_join (b:=81031) h33_34 h34_36
private theorem h30_36 : Mixed 81019 81041 := mixed_join (b:=81024) h30_33 h33_36
private theorem h24_36 : Mixed 81001 81041 := mixed_join (b:=81019) h24_30 h30_36
private theorem h36_37 : Mixed 81041 81042 := r81041
private theorem h37_38 : Mixed 81042 81043 := g81041
private theorem h38_39 : Mixed 81043 81044 := r81043
private theorem h37_39 : Mixed 81042 81044 := mixed_join (b:=81043) h37_38 h38_39
private theorem h36_39 : Mixed 81041 81044 := mixed_join (b:=81042) h36_37 h37_39
private theorem h39_40 : Mixed 81044 81047 := g81043
private theorem h40_41 : Mixed 81047 81048 := r81047
private theorem h41_42 : Mixed 81048 81049 := g81047
private theorem h40_42 : Mixed 81047 81049 := mixed_join (b:=81048) h40_41 h41_42
private theorem h39_42 : Mixed 81044 81049 := mixed_join (b:=81047) h39_40 h40_42
private theorem h36_42 : Mixed 81041 81049 := mixed_join (b:=81044) h36_39 h39_42
private theorem h42_43 : Mixed 81049 81050 := r81049
private theorem h43_44 : Mixed 81050 81071 := g81049
private theorem h44_45 : Mixed 81071 81072 := r81071
private theorem h43_45 : Mixed 81050 81072 := mixed_join (b:=81071) h43_44 h44_45
private theorem h42_45 : Mixed 81049 81072 := mixed_join (b:=81050) h42_43 h43_45
private theorem h45_46 : Mixed 81072 81077 := g81071
private theorem h46_47 : Mixed 81077 81078 := r81077
private theorem h47_48 : Mixed 81078 81083 := g81077
private theorem h46_48 : Mixed 81077 81083 := mixed_join (b:=81078) h46_47 h47_48
private theorem h45_48 : Mixed 81072 81083 := mixed_join (b:=81077) h45_46 h46_48
private theorem h42_48 : Mixed 81049 81083 := mixed_join (b:=81072) h42_45 h45_48
private theorem h36_48 : Mixed 81041 81083 := mixed_join (b:=81049) h36_42 h42_48
private theorem h24_48 : Mixed 81001 81083 := mixed_join (b:=81041) h24_36 h36_48
private theorem h0_48 : Mixed 80849 81083 := mixed_join (b:=81001) h0_24 h24_48
private theorem h48_49 : Mixed 81083 81084 := r81083
private theorem h49_50 : Mixed 81084 81097 := g81083
private theorem h50_51 : Mixed 81097 81098 := r81097
private theorem h49_51 : Mixed 81084 81098 := mixed_join (b:=81097) h49_50 h50_51
private theorem h48_51 : Mixed 81083 81098 := mixed_join (b:=81084) h48_49 h49_51
private theorem h51_52 : Mixed 81098 81101 := g81097
private theorem h52_53 : Mixed 81101 81102 := r81101
private theorem h53_54 : Mixed 81102 81119 := g81101
private theorem h52_54 : Mixed 81101 81119 := mixed_join (b:=81102) h52_53 h53_54
private theorem h51_54 : Mixed 81098 81119 := mixed_join (b:=81101) h51_52 h52_54
private theorem h48_54 : Mixed 81083 81119 := mixed_join (b:=81098) h48_51 h51_54
private theorem h54_55 : Mixed 81119 81120 := r81119
private theorem h55_56 : Mixed 81120 81131 := g81119
private theorem h56_57 : Mixed 81131 81132 := r81131
private theorem h55_57 : Mixed 81120 81132 := mixed_join (b:=81131) h55_56 h56_57
private theorem h54_57 : Mixed 81119 81132 := mixed_join (b:=81120) h54_55 h55_57
private theorem h57_58 : Mixed 81132 81157 := g81131
private theorem h58_59 : Mixed 81157 81158 := r81157
private theorem h59_60 : Mixed 81158 81163 := g81157
private theorem h58_60 : Mixed 81157 81163 := mixed_join (b:=81158) h58_59 h59_60
private theorem h57_60 : Mixed 81132 81163 := mixed_join (b:=81157) h57_58 h58_60
private theorem h54_60 : Mixed 81119 81163 := mixed_join (b:=81132) h54_57 h57_60
private theorem h48_60 : Mixed 81083 81163 := mixed_join (b:=81119) h48_54 h54_60
private theorem h60_61 : Mixed 81163 81164 := r81163
private theorem h61_62 : Mixed 81164 81173 := g81163
private theorem h62_63 : Mixed 81173 81174 := r81173
private theorem h61_63 : Mixed 81164 81174 := mixed_join (b:=81173) h61_62 h62_63
private theorem h60_63 : Mixed 81163 81174 := mixed_join (b:=81164) h60_61 h61_63
private theorem h63_64 : Mixed 81174 81181 := g81173
private theorem h64_65 : Mixed 81181 81182 := r81181
private theorem h65_66 : Mixed 81182 81197 := g81181
private theorem h64_66 : Mixed 81181 81197 := mixed_join (b:=81182) h64_65 h65_66
private theorem h63_66 : Mixed 81174 81197 := mixed_join (b:=81181) h63_64 h64_66
private theorem h60_66 : Mixed 81163 81197 := mixed_join (b:=81174) h60_63 h63_66
private theorem h66_67 : Mixed 81197 81198 := r81197
private theorem h67_68 : Mixed 81198 81199 := g81197
private theorem h68_69 : Mixed 81199 81200 := r81199
private theorem h67_69 : Mixed 81198 81200 := mixed_join (b:=81199) h67_68 h68_69
private theorem h66_69 : Mixed 81197 81200 := mixed_join (b:=81198) h66_67 h67_69
private theorem h69_70 : Mixed 81200 81203 := g81199
private theorem h70_71 : Mixed 81203 81204 := r81203
private theorem h71_72 : Mixed 81204 81223 := g81203
private theorem h70_72 : Mixed 81203 81223 := mixed_join (b:=81204) h70_71 h71_72
private theorem h69_72 : Mixed 81200 81223 := mixed_join (b:=81203) h69_70 h70_72
private theorem h66_72 : Mixed 81197 81223 := mixed_join (b:=81200) h66_69 h69_72
private theorem h60_72 : Mixed 81163 81223 := mixed_join (b:=81197) h60_66 h66_72
private theorem h48_72 : Mixed 81083 81223 := mixed_join (b:=81163) h48_60 h60_72
private theorem h72_73 : Mixed 81223 81224 := r81223
private theorem h73_74 : Mixed 81224 81233 := g81223
private theorem h74_75 : Mixed 81233 81234 := r81233
private theorem h73_75 : Mixed 81224 81234 := mixed_join (b:=81233) h73_74 h74_75
private theorem h72_75 : Mixed 81223 81234 := mixed_join (b:=81224) h72_73 h73_75
private theorem h75_76 : Mixed 81234 81239 := g81233
private theorem h76_77 : Mixed 81239 81240 := r81239
private theorem h77_78 : Mixed 81240 81281 := g81239
private theorem h76_78 : Mixed 81239 81281 := mixed_join (b:=81240) h76_77 h77_78
private theorem h75_78 : Mixed 81234 81281 := mixed_join (b:=81239) h75_76 h76_78
private theorem h72_78 : Mixed 81223 81281 := mixed_join (b:=81234) h72_75 h75_78
private theorem h78_79 : Mixed 81281 81282 := r81281
private theorem h79_80 : Mixed 81282 81283 := g81281
private theorem h80_81 : Mixed 81283 81284 := r81283
private theorem h79_81 : Mixed 81282 81284 := mixed_join (b:=81283) h79_80 h80_81
private theorem h78_81 : Mixed 81281 81284 := mixed_join (b:=81282) h78_79 h79_81
private theorem h81_82 : Mixed 81284 81293 := g81283
private theorem h82_83 : Mixed 81293 81294 := r81293
private theorem h83_84 : Mixed 81294 81299 := g81293
private theorem h82_84 : Mixed 81293 81299 := mixed_join (b:=81294) h82_83 h83_84
private theorem h81_84 : Mixed 81284 81299 := mixed_join (b:=81293) h81_82 h82_84
private theorem h78_84 : Mixed 81281 81299 := mixed_join (b:=81284) h78_81 h81_84
private theorem h72_84 : Mixed 81223 81299 := mixed_join (b:=81281) h72_78 h78_84
private theorem h84_85 : Mixed 81299 81300 := r81299
private theorem h85_86 : Mixed 81300 81307 := g81299
private theorem h86_87 : Mixed 81307 81308 := r81307
private theorem h85_87 : Mixed 81300 81308 := mixed_join (b:=81307) h85_86 h86_87
private theorem h84_87 : Mixed 81299 81308 := mixed_join (b:=81300) h84_85 h85_87
private theorem h87_88 : Mixed 81308 81331 := g81307
private theorem h88_89 : Mixed 81331 81332 := r81331
private theorem h89_90 : Mixed 81332 81343 := g81331
private theorem h88_90 : Mixed 81331 81343 := mixed_join (b:=81332) h88_89 h89_90
private theorem h87_90 : Mixed 81308 81343 := mixed_join (b:=81331) h87_88 h88_90
private theorem h84_90 : Mixed 81299 81343 := mixed_join (b:=81308) h84_87 h87_90
private theorem h90_91 : Mixed 81343 81344 := r81343
private theorem h91_92 : Mixed 81344 81349 := g81343
private theorem h92_93 : Mixed 81349 81350 := r81349
private theorem h91_93 : Mixed 81344 81350 := mixed_join (b:=81349) h91_92 h92_93
private theorem h90_93 : Mixed 81343 81350 := mixed_join (b:=81344) h90_91 h91_93
private theorem h93_94 : Mixed 81350 81353 := g81349
private theorem h94_95 : Mixed 81353 81354 := r81353
private theorem h95_96 : Mixed 81354 81359 := g81353
private theorem h94_96 : Mixed 81353 81359 := mixed_join (b:=81354) h94_95 h95_96
private theorem h93_96 : Mixed 81350 81359 := mixed_join (b:=81353) h93_94 h94_96
private theorem h90_96 : Mixed 81343 81359 := mixed_join (b:=81350) h90_93 h93_96
private theorem h84_96 : Mixed 81299 81359 := mixed_join (b:=81343) h84_90 h90_96
private theorem h72_96 : Mixed 81223 81359 := mixed_join (b:=81299) h72_84 h84_96
private theorem h48_96 : Mixed 81083 81359 := mixed_join (b:=81223) h48_72 h72_96
private theorem h0_96 : Mixed 80849 81359 := mixed_join (b:=81083) h0_48 h48_96
public theorem rows : Mixed 80849 81359 := h0_96
end ButheNumeric.Rect.RectGroup167
