module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup232
private theorem s116791x0_1 : Sum (candidate 116791) 1 121 (-25) := checked (by decide +kernel)
private theorem p116791x0_1 : Sum (page 116791) 0 32 7904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116791x1_2 : Sum (page 116791) 32 32 (-6426) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116791x2_3 : Sum (page 116791) 64 5 4356 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116791x1_3 : Sum (page 116791) 32 37 (-2070) := join (a:=32) (n:=32) (m:=5) (z:=(-6426)) (w:=4356) p116791x1_2 p116791x2_3
private theorem p116791x0_3 : Sum (page 116791) 0 69 5834 := join (a:=0) (n:=32) (m:=37) (z:=7904) (w:=(-2070)) p116791x0_1 p116791x1_3
private theorem r116791 : Mixed 116791 116792 := rect_one (certify (K:=121) (blocks:=69) (s:=(-25)) (t:=5834) (by decide +kernel) s116791x0_1 p116791x0_3 (by decide +kernel))
private theorem g116791 : Mixed 116792 116797 := from_sparse (skip_interval (n:=5) (w:=0x4028081208) (by decide +kernel))
private theorem s116797x0_1 : Sum (candidate 116797) 1 121 (-30) := checked (by decide +kernel)
private theorem p116797x0_1 : Sum (page 116797) 0 32 7923 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116797x1_2 : Sum (page 116797) 32 32 (-6441) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116797x2_3 : Sum (page 116797) 64 5 4357 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116797x1_3 : Sum (page 116797) 32 37 (-2084) := join (a:=32) (n:=32) (m:=5) (z:=(-6441)) (w:=4357) p116797x1_2 p116797x2_3
private theorem p116797x0_3 : Sum (page 116797) 0 69 5839 := join (a:=0) (n:=32) (m:=37) (z:=7923) (w:=(-2084)) p116797x0_1 p116797x1_3
private theorem r116797 : Mixed 116797 116798 := rect_one (certify (K:=121) (blocks:=69) (s:=(-30)) (t:=5839) (by decide +kernel) s116797x0_1 p116797x0_3 (by decide +kernel))
private theorem g116797 : Mixed 116798 116803 := from_sparse (skip_interval (n:=5) (w:=0x2879000602) (by decide +kernel))
private theorem s116803x0_1 : Sum (candidate 116803) 1 121 (-27) := checked (by decide +kernel)
private theorem p116803x0_1 : Sum (page 116803) 0 32 7916 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116803x1_2 : Sum (page 116803) 32 32 (-6439) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116803x2_3 : Sum (page 116803) 64 5 4359 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116803x1_3 : Sum (page 116803) 32 37 (-2080) := join (a:=32) (n:=32) (m:=5) (z:=(-6439)) (w:=4359) p116803x1_2 p116803x2_3
private theorem p116803x0_3 : Sum (page 116803) 0 69 5836 := join (a:=0) (n:=32) (m:=37) (z:=7916) (w:=(-2080)) p116803x0_1 p116803x1_3
private theorem r116803 : Mixed 116803 116804 := rect_one (certify (K:=121) (blocks:=69) (s:=(-27)) (t:=5836) (by decide +kernel) s116803x0_1 p116803x0_3 (by decide +kernel))
private theorem g116803 : Mixed 116804 116819 := from_sparse (skip_interval (n:=15) (w:=0x80610028098e04048080e08088080604) (by decide +kernel))
private theorem s116819x0_1 : Sum (candidate 116819) 1 121 (-46) := checked (by decide +kernel)
private theorem p116819x0_1 : Sum (page 116819) 0 32 7897 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116819x1_2 : Sum (page 116819) 32 32 (-6405) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116819x2_3 : Sum (page 116819) 64 5 4363 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116819x1_3 : Sum (page 116819) 32 37 (-2042) := join (a:=32) (n:=32) (m:=5) (z:=(-6405)) (w:=4363) p116819x1_2 p116819x2_3
private theorem p116819x0_3 : Sum (page 116819) 0 69 5855 := join (a:=0) (n:=32) (m:=37) (z:=7897) (w:=(-2042)) p116819x0_1 p116819x1_3
private theorem r116819 : Mixed 116819 116820 := rect_one (certify (K:=121) (blocks:=69) (s:=(-46)) (t:=5855) (by decide +kernel) s116819x0_1 p116819x0_3 (by decide +kernel))
private theorem g116819 : Mixed 116820 116827 := from_sparse (skip_interval (n:=7) (w:=0x83208018098a04) (by decide +kernel))
private theorem s116827x0_1 : Sum (candidate 116827) 1 121 (-66) := checked (by decide +kernel)
private theorem p116827x0_1 : Sum (page 116827) 0 32 7909 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116827x1_2 : Sum (page 116827) 32 32 (-6397) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116827x2_3 : Sum (page 116827) 64 5 4363 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116827x1_3 : Sum (page 116827) 32 37 (-2034) := join (a:=32) (n:=32) (m:=5) (z:=(-6397)) (w:=4363) p116827x1_2 p116827x2_3
private theorem p116827x0_3 : Sum (page 116827) 0 69 5875 := join (a:=0) (n:=32) (m:=37) (z:=7909) (w:=(-2034)) p116827x0_1 p116827x1_3
private theorem r116827 : Mixed 116827 116828 := rect_one (certify (K:=121) (blocks:=69) (s:=(-66)) (t:=5875) (by decide +kernel) s116827x0_1 p116827x0_3 (by decide +kernel))
private theorem g116827 : Mixed 116828 116833 := from_sparse (skip_interval (n:=5) (w:=0x20058083604) (by decide +kernel))
private theorem s116833x0_1 : Sum (candidate 116833) 1 121 (-75) := checked (by decide +kernel)
private theorem p116833x0_1 : Sum (page 116833) 0 32 7908 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116833x1_2 : Sum (page 116833) 32 32 (-6390) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116833x2_3 : Sum (page 116833) 64 5 4366 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116833x1_3 : Sum (page 116833) 32 37 (-2024) := join (a:=32) (n:=32) (m:=5) (z:=(-6390)) (w:=4366) p116833x1_2 p116833x2_3
private theorem p116833x0_3 : Sum (page 116833) 0 69 5884 := join (a:=0) (n:=32) (m:=37) (z:=7908) (w:=(-2024)) p116833x0_1 p116833x1_3
private theorem r116833 : Mixed 116833 116834 := rect_one (certify (K:=121) (blocks:=69) (s:=(-75)) (t:=5884) (by decide +kernel) s116833x0_1 p116833x0_3 (by decide +kernel))
private theorem g116833 : Mixed 116834 116849 := from_sparse (skip_interval (n:=15) (w:=0x401202028129602018203e02038100602) (by decide +kernel))
private theorem s116849x0_1 : Sum (candidate 116849) 1 121 (-74) := checked (by decide +kernel)
private theorem p116849x0_1 : Sum (page 116849) 0 32 7894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116849x1_2 : Sum (page 116849) 32 32 (-6392) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116849x2_3 : Sum (page 116849) 64 5 4381 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116849x1_3 : Sum (page 116849) 32 37 (-2011) := join (a:=32) (n:=32) (m:=5) (z:=(-6392)) (w:=4381) p116849x1_2 p116849x2_3
private theorem p116849x0_3 : Sum (page 116849) 0 69 5883 := join (a:=0) (n:=32) (m:=37) (z:=7894) (w:=(-2011)) p116849x0_1 p116849x1_3
private theorem r116849 : Mixed 116849 116850 := rect_one (certify (K:=121) (blocks:=69) (s:=(-74)) (t:=5883) (by decide +kernel) s116849x0_1 p116849x0_3 (by decide +kernel))
private theorem g116849 : Mixed 116850 116867 := from_sparse (skip_interval (n:=17) (w:=0x204a002e02448100602068200a02018100e02) (by decide +kernel))
private theorem s116867x0_1 : Sum (candidate 116867) 1 121 (-68) := checked (by decide +kernel)
private theorem p116867x0_1 : Sum (page 116867) 0 32 7891 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116867x1_2 : Sum (page 116867) 32 32 (-6394) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116867x2_3 : Sum (page 116867) 64 5 4380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116867x1_3 : Sum (page 116867) 32 37 (-2014) := join (a:=32) (n:=32) (m:=5) (z:=(-6394)) (w:=4380) p116867x1_2 p116867x2_3
private theorem p116867x0_3 : Sum (page 116867) 0 69 5877 := join (a:=0) (n:=32) (m:=37) (z:=7891) (w:=(-2014)) p116867x0_1 p116867x1_3
private theorem r116867 : Mixed 116867 116868 := rect_one (certify (K:=121) (blocks:=69) (s:=(-68)) (t:=5877) (by decide +kernel) s116867x0_1 p116867x0_3 (by decide +kernel))
private theorem g116867 : Mixed 116868 116881 := from_sparse (skip_interval (n:=13) (w:=0x100380806045d8089208018082604) (by decide +kernel))
private theorem s116881x0_1 : Sum (candidate 116881) 1 121 (-93) := checked (by decide +kernel)
private theorem p116881x0_1 : Sum (page 116881) 0 32 7878 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116881x1_2 : Sum (page 116881) 32 32 (-6358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116881x2_3 : Sum (page 116881) 64 5 4382 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116881x1_3 : Sum (page 116881) 32 37 (-1976) := join (a:=32) (n:=32) (m:=5) (z:=(-6358)) (w:=4382) p116881x1_2 p116881x2_3
private theorem p116881x0_3 : Sum (page 116881) 0 69 5902 := join (a:=0) (n:=32) (m:=37) (z:=7878) (w:=(-1976)) p116881x0_1 p116881x1_3
private theorem r116881 : Mixed 116881 116882 := rect_one (certify (K:=121) (blocks:=69) (s:=(-93)) (t:=5902) (by decide +kernel) s116881x0_1 p116881x0_3 (by decide +kernel))
private theorem g116881 : Mixed 116882 116903 := from_sparse (skip_interval (n:=21) (w:=0x204811160205880060203810520201821660202811e602) (by decide +kernel))
private theorem s116903x0_1 : Sum (candidate 116903) 1 121 (-55) := checked (by decide +kernel)
private theorem p116903x0_1 : Sum (page 116903) 0 32 7826 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116903x1_2 : Sum (page 116903) 32 32 (-6346) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116903x2_3 : Sum (page 116903) 64 5 4384 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116903x1_3 : Sum (page 116903) 32 37 (-1962) := join (a:=32) (n:=32) (m:=5) (z:=(-6346)) (w:=4384) p116903x1_2 p116903x2_3
private theorem p116903x0_3 : Sum (page 116903) 0 69 5864 := join (a:=0) (n:=32) (m:=37) (z:=7826) (w:=(-1962)) p116903x0_1 p116903x1_3
private theorem r116903 : Mixed 116903 116904 := rect_one (certify (K:=121) (blocks:=69) (s:=(-55)) (t:=5864) (by decide +kernel) s116903x0_1 p116903x0_3 (by decide +kernel))
private theorem g116903 : Mixed 116904 116911 := from_sparse (skip_interval (n:=7) (w:=0x81a04018080a08) (by decide +kernel))
private theorem s116911x0_1 : Sum (candidate 116911) 1 121 (-48) := checked (by decide +kernel)
private theorem p116911x0_1 : Sum (page 116911) 0 32 7817 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116911x1_2 : Sum (page 116911) 32 32 (-6333) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116911x2_3 : Sum (page 116911) 64 5 4373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116911x1_3 : Sum (page 116911) 32 37 (-1960) := join (a:=32) (n:=32) (m:=5) (z:=(-6333)) (w:=4373) p116911x1_2 p116911x2_3
private theorem p116911x0_3 : Sum (page 116911) 0 69 5857 := join (a:=0) (n:=32) (m:=37) (z:=7817) (w:=(-1960)) p116911x0_1 p116911x1_3
private theorem r116911 : Mixed 116911 116912 := rect_one (certify (K:=121) (blocks:=69) (s:=(-48)) (t:=5857) (by decide +kernel) s116911x0_1 p116911x0_3 (by decide +kernel))
private theorem g116911 : Mixed 116912 116923 := from_sparse (skip_interval (n:=11) (w:=0x80e08048085604028080610) (by decide +kernel))
private theorem s116923x0_1 : Sum (candidate 116923) 1 121 (-38) := checked (by decide +kernel)
private theorem p116923x0_1 : Sum (page 116923) 0 32 7808 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116923x1_2 : Sum (page 116923) 32 32 (-6324) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116923x2_3 : Sum (page 116923) 64 5 4363 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116923x1_3 : Sum (page 116923) 32 37 (-1961) := join (a:=32) (n:=32) (m:=5) (z:=(-6324)) (w:=4363) p116923x1_2 p116923x2_3
private theorem p116923x0_3 : Sum (page 116923) 0 69 5847 := join (a:=0) (n:=32) (m:=37) (z:=7808) (w:=(-1961)) p116923x0_1 p116923x1_3
private theorem r116923 : Mixed 116923 116924 := rect_one (certify (K:=121) (blocks:=69) (s:=(-38)) (t:=5847) (by decide +kernel) s116923x0_1 p116923x0_3 (by decide +kernel))
private theorem g116923 : Mixed 116924 116927 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s116927x0_1 : Sum (candidate 116927) 1 121 (-41) := checked (by decide +kernel)
private theorem p116927x0_1 : Sum (page 116927) 0 32 7800 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116927x1_2 : Sum (page 116927) 32 32 (-6310) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116927x2_3 : Sum (page 116927) 64 5 4360 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116927x1_3 : Sum (page 116927) 32 37 (-1950) := join (a:=32) (n:=32) (m:=5) (z:=(-6310)) (w:=4360) p116927x1_2 p116927x2_3
private theorem p116927x0_3 : Sum (page 116927) 0 69 5850 := join (a:=0) (n:=32) (m:=37) (z:=7800) (w:=(-1950)) p116927x0_1 p116927x1_3
private theorem r116927 : Mixed 116927 116928 := rect_one (certify (K:=121) (blocks:=69) (s:=(-41)) (t:=5850) (by decide +kernel) s116927x0_1 p116927x0_3 (by decide +kernel))
private theorem g116927 : Mixed 116928 116929 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s116929x0_1 : Sum (candidate 116929) 1 121 (-40) := checked (by decide +kernel)
private theorem p116929x0_1 : Sum (page 116929) 0 32 7799 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116929x1_2 : Sum (page 116929) 32 32 (-6307) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116929x2_3 : Sum (page 116929) 64 5 4357 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116929x1_3 : Sum (page 116929) 32 37 (-1950) := join (a:=32) (n:=32) (m:=5) (z:=(-6307)) (w:=4357) p116929x1_2 p116929x2_3
private theorem p116929x0_3 : Sum (page 116929) 0 69 5849 := join (a:=0) (n:=32) (m:=37) (z:=7799) (w:=(-1950)) p116929x0_1 p116929x1_3
private theorem r116929 : Mixed 116929 116930 := rect_one (certify (K:=121) (blocks:=69) (s:=(-40)) (t:=5849) (by decide +kernel) s116929x0_1 p116929x0_3 (by decide +kernel))
private theorem g116929 : Mixed 116930 116933 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s116933x0_1 : Sum (candidate 116933) 1 121 (-54) := checked (by decide +kernel)
private theorem p116933x0_1 : Sum (page 116933) 0 32 7807 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116933x1_2 : Sum (page 116933) 32 32 (-6297) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116933x2_3 : Sum (page 116933) 64 5 4353 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116933x1_3 : Sum (page 116933) 32 37 (-1944) := join (a:=32) (n:=32) (m:=5) (z:=(-6297)) (w:=4353) p116933x1_2 p116933x2_3
private theorem p116933x0_3 : Sum (page 116933) 0 69 5863 := join (a:=0) (n:=32) (m:=37) (z:=7807) (w:=(-1944)) p116933x0_1 p116933x1_3
private theorem r116933 : Mixed 116933 116934 := rect_one (certify (K:=121) (blocks:=69) (s:=(-54)) (t:=5863) (by decide +kernel) s116933x0_1 p116933x0_3 (by decide +kernel))
private theorem g116933 : Mixed 116934 116953 := from_sparse (skip_interval (n:=19) (w:=0x20d60201810a60202840060205812a2020d8200a02) (by decide +kernel))
private theorem s116953x0_1 : Sum (candidate 116953) 1 121 (-33) := checked (by decide +kernel)
private theorem p116953x0_1 : Sum (page 116953) 0 32 7808 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116953x1_2 : Sum (page 116953) 32 32 (-6309) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116953x2_3 : Sum (page 116953) 64 5 4343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116953x1_3 : Sum (page 116953) 32 37 (-1966) := join (a:=32) (n:=32) (m:=5) (z:=(-6309)) (w:=4343) p116953x1_2 p116953x2_3
private theorem p116953x0_3 : Sum (page 116953) 0 69 5842 := join (a:=0) (n:=32) (m:=37) (z:=7808) (w:=(-1966)) p116953x0_1 p116953x1_3
private theorem r116953 : Mixed 116953 116954 := rect_one (certify (K:=121) (blocks:=69) (s:=(-33)) (t:=5842) (by decide +kernel) s116953x0_1 p116953x0_3 (by decide +kernel))
private theorem g116953 : Mixed 116954 116959 := from_sparse (skip_interval (n:=5) (w:=0x20e8101202) (by decide +kernel))
private theorem s116959x0_1 : Sum (candidate 116959) 1 121 (-61) := checked (by decide +kernel)
private theorem p116959x0_1 : Sum (page 116959) 0 32 7827 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116959x1_2 : Sum (page 116959) 32 32 (-6298) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116959x2_3 : Sum (page 116959) 64 5 4341 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116959x1_3 : Sum (page 116959) 32 37 (-1957) := join (a:=32) (n:=32) (m:=5) (z:=(-6298)) (w:=4341) p116959x1_2 p116959x2_3
private theorem p116959x0_3 : Sum (page 116959) 0 69 5870 := join (a:=0) (n:=32) (m:=37) (z:=7827) (w:=(-1957)) p116959x0_1 p116959x1_3
private theorem r116959 : Mixed 116959 116960 := rect_one (certify (K:=121) (blocks:=69) (s:=(-61)) (t:=5870) (by decide +kernel) s116959x0_1 p116959x0_3 (by decide +kernel))
private theorem g116959 : Mixed 116960 116969 := from_sparse (skip_interval (n:=9) (w:=0x8018080a04aa8080620) (by decide +kernel))
private theorem s116969x0_1 : Sum (candidate 116969) 1 120 (-126) := checked (by decide +kernel)
private theorem p116969x0_1 : Sum (page 116969) 0 32 7854 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116969x1_2 : Sum (page 116969) 32 32 (-6315) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116969x2_3 : Sum (page 116969) 64 5 4348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116969x1_3 : Sum (page 116969) 32 37 (-1967) := join (a:=32) (n:=32) (m:=5) (z:=(-6315)) (w:=4348) p116969x1_2 p116969x2_3
private theorem p116969x0_3 : Sum (page 116969) 0 69 5887 := join (a:=0) (n:=32) (m:=37) (z:=7854) (w:=(-1967)) p116969x0_1 p116969x1_3
private theorem r116969 : Mixed 116969 116970 := rect_one (certify (K:=120) (blocks:=69) (s:=(-126)) (t:=5887) (by decide +kernel) s116969x0_1 p116969x0_3 (by decide +kernel))
private theorem g116969 : Mixed 116970 116981 := from_sparse (skip_interval (n:=11) (w:=0x100602038403202048106a02) (by decide +kernel))
private theorem s116981x0_1 : Sum (candidate 116981) 1 120 (-110) := checked (by decide +kernel)
private theorem p116981x0_1 : Sum (page 116981) 0 32 7841 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116981x1_2 : Sum (page 116981) 32 32 (-6311) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116981x2_3 : Sum (page 116981) 64 5 4341 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116981x1_3 : Sum (page 116981) 32 37 (-1970) := join (a:=32) (n:=32) (m:=5) (z:=(-6311)) (w:=4341) p116981x1_2 p116981x2_3
private theorem p116981x0_3 : Sum (page 116981) 0 69 5871 := join (a:=0) (n:=32) (m:=37) (z:=7841) (w:=(-1970)) p116981x0_1 p116981x1_3
private theorem r116981 : Mixed 116981 116982 := rect_one (certify (K:=120) (blocks:=69) (s:=(-110)) (t:=5871) (by decide +kernel) s116981x0_1 p116981x0_3 (by decide +kernel))
private theorem g116981 : Mixed 116982 116989 := from_sparse (skip_interval (n:=7) (w:=0x101a02018202602) (by decide +kernel))
private theorem s116989x0_1 : Sum (candidate 116989) 1 120 (-107) := checked (by decide +kernel)
private theorem p116989x0_1 : Sum (page 116989) 0 32 7837 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116989x1_2 : Sum (page 116989) 32 32 (-6316) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116989x2_3 : Sum (page 116989) 64 5 4347 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116989x1_3 : Sum (page 116989) 32 37 (-1969) := join (a:=32) (n:=32) (m:=5) (z:=(-6316)) (w:=4347) p116989x1_2 p116989x2_3
private theorem p116989x0_3 : Sum (page 116989) 0 69 5868 := join (a:=0) (n:=32) (m:=37) (z:=7837) (w:=(-1969)) p116989x0_1 p116989x1_3
private theorem r116989 : Mixed 116989 116990 := rect_one (certify (K:=120) (blocks:=69) (s:=(-107)) (t:=5868) (by decide +kernel) s116989x0_1 p116989x0_3 (by decide +kernel))
private theorem g116989 : Mixed 116990 116993 := from_sparse (skip_interval (n:=3) (w:=0x4003602) (by decide +kernel))
private theorem s116993x0_1 : Sum (candidate 116993) 1 120 (-118) := checked (by decide +kernel)
private theorem p116993x0_1 : Sum (page 116993) 0 32 7857 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116993x1_2 : Sum (page 116993) 32 32 (-6324) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116993x2_3 : Sum (page 116993) 64 5 4346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116993x1_3 : Sum (page 116993) 32 37 (-1978) := join (a:=32) (n:=32) (m:=5) (z:=(-6324)) (w:=4346) p116993x1_2 p116993x2_3
private theorem p116993x0_3 : Sum (page 116993) 0 69 5879 := join (a:=0) (n:=32) (m:=37) (z:=7857) (w:=(-1978)) p116993x0_1 p116993x1_3
private theorem r116993 : Mixed 116993 116994 := rect_one (certify (K:=120) (blocks:=69) (s:=(-118)) (t:=5879) (by decide +kernel) s116993x0_1 p116993x0_3 (by decide +kernel))
private theorem g116993 : Mixed 116994 117017 := from_sparse (skip_interval (n:=23) (w:=0x20060206810220204840f2020281006020b8209e02018100a02) (by decide +kernel))
private theorem s117017x0_1 : Sum (candidate 117017) 1 120 (-107) := checked (by decide +kernel)
private theorem p117017x0_1 : Sum (page 117017) 0 32 7864 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117017x1_2 : Sum (page 117017) 32 32 (-6338) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117017x2_3 : Sum (page 117017) 64 5 4342 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117017x1_3 : Sum (page 117017) 32 37 (-1996) := join (a:=32) (n:=32) (m:=5) (z:=(-6338)) (w:=4342) p117017x1_2 p117017x2_3
private theorem p117017x0_3 : Sum (page 117017) 0 69 5868 := join (a:=0) (n:=32) (m:=37) (z:=7864) (w:=(-1996)) p117017x0_1 p117017x1_3
private theorem r117017 : Mixed 117017 117018 := rect_one (certify (K:=120) (blocks:=69) (s:=(-107)) (t:=5868) (by decide +kernel) s117017x0_1 p117017x0_3 (by decide +kernel))
private theorem g117017 : Mixed 117018 117023 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s117023x0_1 : Sum (candidate 117023) 1 120 (-114) := checked (by decide +kernel)
private theorem p117023x0_1 : Sum (page 117023) 0 32 7870 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117023x1_2 : Sum (page 117023) 32 32 (-6328) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117023x2_3 : Sum (page 117023) 64 5 4333 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117023x1_3 : Sum (page 117023) 32 37 (-1995) := join (a:=32) (n:=32) (m:=5) (z:=(-6328)) (w:=4333) p117023x1_2 p117023x2_3
private theorem p117023x0_3 : Sum (page 117023) 0 69 5875 := join (a:=0) (n:=32) (m:=37) (z:=7870) (w:=(-1995)) p117023x0_1 p117023x1_3
private theorem r117023 : Mixed 117023 117024 := rect_one (certify (K:=120) (blocks:=69) (s:=(-114)) (t:=5875) (by decide +kernel) s117023x0_1 p117023x0_3 (by decide +kernel))
private theorem g117023 : Mixed 117024 117037 := from_sparse (skip_interval (n:=13) (w:=0x4028080608128081604048083220) (by decide +kernel))
private theorem s117037x0_1 : Sum (candidate 117037) 1 120 (-105) := checked (by decide +kernel)
private theorem p117037x0_1 : Sum (page 117037) 0 32 7892 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117037x1_2 : Sum (page 117037) 32 32 (-6361) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117037x2_3 : Sum (page 117037) 64 5 4335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117037x1_3 : Sum (page 117037) 32 37 (-2026) := join (a:=32) (n:=32) (m:=5) (z:=(-6361)) (w:=4335) p117037x1_2 p117037x2_3
private theorem p117037x0_3 : Sum (page 117037) 0 69 5866 := join (a:=0) (n:=32) (m:=37) (z:=7892) (w:=(-2026)) p117037x0_1 p117037x1_3
private theorem r117037 : Mixed 117037 117038 := rect_one (certify (K:=120) (blocks:=69) (s:=(-105)) (t:=5866) (by decide +kernel) s117037x0_1 p117037x0_3 (by decide +kernel))
private theorem g117037 : Mixed 117038 117041 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s117041x0_1 : Sum (candidate 117041) 1 120 (-93) := checked (by decide +kernel)
private theorem p117041x0_1 : Sum (page 117041) 0 32 7886 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117041x1_2 : Sum (page 117041) 32 32 (-6366) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117041x2_3 : Sum (page 117041) 64 5 4334 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117041x1_3 : Sum (page 117041) 32 37 (-2032) := join (a:=32) (n:=32) (m:=5) (z:=(-6366)) (w:=4334) p117041x1_2 p117041x2_3
private theorem p117041x0_3 : Sum (page 117041) 0 69 5854 := join (a:=0) (n:=32) (m:=37) (z:=7886) (w:=(-2032)) p117041x0_1 p117041x1_3
private theorem r117041 : Mixed 117041 117042 := rect_one (certify (K:=120) (blocks:=69) (s:=(-93)) (t:=5854) (by decide +kernel) s117041x0_1 p117041x0_3 (by decide +kernel))
private theorem g117041 : Mixed 117042 117043 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s117043x0_1 : Sum (candidate 117043) 1 120 (-109) := checked (by decide +kernel)
private theorem p117043x0_1 : Sum (page 117043) 0 32 7881 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117043x1_2 : Sum (page 117043) 32 32 (-6350) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117043x2_3 : Sum (page 117043) 64 5 4339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117043x1_3 : Sum (page 117043) 32 37 (-2011) := join (a:=32) (n:=32) (m:=5) (z:=(-6350)) (w:=4339) p117043x1_2 p117043x2_3
private theorem p117043x0_3 : Sum (page 117043) 0 69 5870 := join (a:=0) (n:=32) (m:=37) (z:=7881) (w:=(-2011)) p117043x0_1 p117043x1_3
private theorem r117043 : Mixed 117043 117044 := rect_one (certify (K:=120) (blocks:=69) (s:=(-109)) (t:=5870) (by decide +kernel) s117043x0_1 p117043x0_3 (by decide +kernel))
private theorem g117043 : Mixed 117044 117053 := from_sparse (skip_interval (n:=9) (w:=0x401808860803808a204) (by decide +kernel))
private theorem s117053x0_1 : Sum (candidate 117053) 1 120 (-114) := checked (by decide +kernel)
private theorem p117053x0_1 : Sum (page 117053) 0 32 7902 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117053x1_2 : Sum (page 117053) 32 32 (-6371) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117053x2_3 : Sum (page 117053) 64 5 4344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117053x1_3 : Sum (page 117053) 32 37 (-2027) := join (a:=32) (n:=32) (m:=5) (z:=(-6371)) (w:=4344) p117053x1_2 p117053x2_3
private theorem p117053x0_3 : Sum (page 117053) 0 69 5875 := join (a:=0) (n:=32) (m:=37) (z:=7902) (w:=(-2027)) p117053x0_1 p117053x1_3
private theorem r117053 : Mixed 117053 117054 := rect_one (certify (K:=120) (blocks:=69) (s:=(-114)) (t:=5875) (by decide +kernel) s117053x0_1 p117053x0_3 (by decide +kernel))
private theorem g117053 : Mixed 117054 117071 := from_sparse (skip_interval (n:=17) (w:=0x2018114e02028201202188102602019000a02) (by decide +kernel))
private theorem s117071x0_1 : Sum (candidate 117071) 1 120 (-133) := checked (by decide +kernel)
private theorem p117071x0_1 : Sum (page 117071) 0 32 7910 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117071x1_2 : Sum (page 117071) 32 32 (-6360) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117071x2_3 : Sum (page 117071) 64 5 4344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117071x1_3 : Sum (page 117071) 32 37 (-2016) := join (a:=32) (n:=32) (m:=5) (z:=(-6360)) (w:=4344) p117071x1_2 p117071x2_3
private theorem p117071x0_3 : Sum (page 117071) 0 69 5894 := join (a:=0) (n:=32) (m:=37) (z:=7910) (w:=(-2016)) p117071x0_1 p117071x1_3
private theorem r117071 : Mixed 117071 117072 := rect_one (certify (K:=120) (blocks:=69) (s:=(-133)) (t:=5894) (by decide +kernel) s117071x0_1 p117071x0_3 (by decide +kernel))
private theorem g117071 : Mixed 117072 117101 := from_sparse (skip_interval (n:=29) (w:=0x40d8082608028080604068080e20018080a045f8081208088086a04018081610) (by decide +kernel))
private theorem s117101x0_1 : Sum (candidate 117101) 1 120 (-123) := checked (by decide +kernel)
private theorem p117101x0_1 : Sum (page 117101) 0 32 7866 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117101x1_2 : Sum (page 117101) 32 32 (-6328) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117101x2_3 : Sum (page 117101) 64 5 4346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117101x1_3 : Sum (page 117101) 32 37 (-1982) := join (a:=32) (n:=32) (m:=5) (z:=(-6328)) (w:=4346) p117101x1_2 p117101x2_3
private theorem p117101x0_3 : Sum (page 117101) 0 69 5884 := join (a:=0) (n:=32) (m:=37) (z:=7866) (w:=(-1982)) p117101x0_1 p117101x1_3
private theorem r117101 : Mixed 117101 117102 := rect_one (certify (K:=120) (blocks:=69) (s:=(-123)) (t:=5884) (by decide +kernel) s117101x0_1 p117101x0_3 (by decide +kernel))
private theorem g117101 : Mixed 117102 117109 := from_sparse (skip_interval (n:=7) (w:=0x116a02018400e02) (by decide +kernel))
private theorem s117109x0_1 : Sum (candidate 117109) 1 120 (-146) := checked (by decide +kernel)
private theorem p117109x0_1 : Sum (page 117109) 0 32 7849 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117109x1_2 : Sum (page 117109) 32 32 (-6293) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117109x2_3 : Sum (page 117109) 64 5 4351 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117109x1_3 : Sum (page 117109) 32 37 (-1942) := join (a:=32) (n:=32) (m:=5) (z:=(-6293)) (w:=4351) p117109x1_2 p117109x2_3
private theorem p117109x0_3 : Sum (page 117109) 0 69 5907 := join (a:=0) (n:=32) (m:=37) (z:=7849) (w:=(-1942)) p117109x0_1 p117109x1_3
private theorem r117109 : Mixed 117109 117110 := rect_one (certify (K:=120) (blocks:=69) (s:=(-146)) (t:=5907) (by decide +kernel) s117109x0_1 p117109x0_3 (by decide +kernel))
private theorem g117109 : Mixed 117110 117119 := from_sparse (skip_interval (n:=9) (w:=0x2048100a02088200602) (by decide +kernel))
private theorem s117119x0_1 : Sum (candidate 117119) 1 120 (-123) := checked (by decide +kernel)
private theorem p117119x0_1 : Sum (page 117119) 0 32 7848 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117119x1_2 : Sum (page 117119) 32 32 (-6316) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117119x2_3 : Sum (page 117119) 64 5 4352 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117119x1_3 : Sum (page 117119) 32 37 (-1964) := join (a:=32) (n:=32) (m:=5) (z:=(-6316)) (w:=4352) p117119x1_2 p117119x2_3
private theorem p117119x0_3 : Sum (page 117119) 0 69 5884 := join (a:=0) (n:=32) (m:=37) (z:=7848) (w:=(-1964)) p117119x0_1 p117119x1_3
private theorem r117119 : Mixed 117119 117120 := rect_one (certify (K:=120) (blocks:=69) (s:=(-123)) (t:=5884) (by decide +kernel) s117119x0_1 p117119x0_3 (by decide +kernel))
private theorem g117119 : Mixed 117120 117127 := from_sparse (skip_interval (n:=7) (w:=0x8fa04018095a80) (by decide +kernel))
private theorem s117127x0_1 : Sum (candidate 117127) 1 120 (-130) := checked (by decide +kernel)
private theorem p117127x0_1 : Sum (page 117127) 0 32 7862 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117127x1_2 : Sum (page 117127) 32 32 (-6323) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117127x2_3 : Sum (page 117127) 64 5 4352 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117127x1_3 : Sum (page 117127) 32 37 (-1971) := join (a:=32) (n:=32) (m:=5) (z:=(-6323)) (w:=4352) p117127x1_2 p117127x2_3
private theorem p117127x0_3 : Sum (page 117127) 0 69 5891 := join (a:=0) (n:=32) (m:=37) (z:=7862) (w:=(-1971)) p117127x0_1 p117127x1_3
private theorem r117127 : Mixed 117127 117128 := rect_one (certify (K:=120) (blocks:=69) (s:=(-130)) (t:=5891) (by decide +kernel) s117127x0_1 p117127x0_3 (by decide +kernel))
private theorem g117127 : Mixed 117128 117133 := from_sparse (skip_interval (n:=5) (w:=0x4038080608) (by decide +kernel))
private theorem s117133x0_1 : Sum (candidate 117133) 1 120 (-126) := checked (by decide +kernel)
private theorem p117133x0_1 : Sum (page 117133) 0 32 7862 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117133x1_2 : Sum (page 117133) 32 32 (-6324) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117133x2_3 : Sum (page 117133) 64 5 4349 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117133x1_3 : Sum (page 117133) 32 37 (-1975) := join (a:=32) (n:=32) (m:=5) (z:=(-6324)) (w:=4349) p117133x1_2 p117133x2_3
private theorem p117133x0_3 : Sum (page 117133) 0 69 5887 := join (a:=0) (n:=32) (m:=37) (z:=7862) (w:=(-1975)) p117133x0_1 p117133x1_3
private theorem r117133 : Mixed 117133 117134 := rect_one (certify (K:=120) (blocks:=69) (s:=(-126)) (t:=5887) (by decide +kernel) s117133x0_1 p117133x0_3 (by decide +kernel))
private theorem g117133 : Mixed 117134 117163 := from_sparse (skip_interval (n:=29) (w:=0x2058200602278100a020d88182020f8100602028201a02018101602148401202) (by decide +kernel))
private theorem s117163x0_1 : Sum (candidate 117163) 1 120 (-147) := checked (by decide +kernel)
private theorem p117163x0_1 : Sum (page 117163) 0 32 7855 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117163x1_2 : Sum (page 117163) 32 32 (-6286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117163x2_3 : Sum (page 117163) 64 5 4339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117163x1_3 : Sum (page 117163) 32 37 (-1947) := join (a:=32) (n:=32) (m:=5) (z:=(-6286)) (w:=4339) p117163x1_2 p117163x2_3
private theorem p117163x0_3 : Sum (page 117163) 0 69 5908 := join (a:=0) (n:=32) (m:=37) (z:=7855) (w:=(-1947)) p117163x0_1 p117163x1_3
private theorem r117163 : Mixed 117163 117164 := rect_one (certify (K:=120) (blocks:=69) (s:=(-147)) (t:=5908) (by decide +kernel) s117163x0_1 p117163x0_3 (by decide +kernel))
private theorem g117163 : Mixed 117164 117167 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s117167x0_1 : Sum (candidate 117167) 1 120 (-147) := checked (by decide +kernel)
private theorem p117167x0_1 : Sum (page 117167) 0 32 7839 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117167x1_2 : Sum (page 117167) 32 32 (-6276) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117167x2_3 : Sum (page 117167) 64 5 4345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117167x1_3 : Sum (page 117167) 32 37 (-1931) := join (a:=32) (n:=32) (m:=5) (z:=(-6276)) (w:=4345) p117167x1_2 p117167x2_3
private theorem p117167x0_3 : Sum (page 117167) 0 69 5908 := join (a:=0) (n:=32) (m:=37) (z:=7839) (w:=(-1931)) p117167x0_1 p117167x1_3
private theorem r117167 : Mixed 117167 117168 := rect_one (certify (K:=120) (blocks:=69) (s:=(-147)) (t:=5908) (by decide +kernel) s117167x0_1 p117167x0_3 (by decide +kernel))
private theorem g117167 : Mixed 117168 117191 := from_sparse (skip_interval (n:=23) (w:=0x81204038080a400180822041280806080c8080e04048081a10) (by decide +kernel))
private theorem s117191x0_1 : Sum (candidate 117191) 1 120 (-146) := checked (by decide +kernel)
private theorem p117191x0_1 : Sum (page 117191) 0 32 7805 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117191x1_2 : Sum (page 117191) 32 32 (-6247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117191x2_3 : Sum (page 117191) 64 5 4349 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117191x1_3 : Sum (page 117191) 32 37 (-1898) := join (a:=32) (n:=32) (m:=5) (z:=(-6247)) (w:=4349) p117191x1_2 p117191x2_3
private theorem p117191x0_3 : Sum (page 117191) 0 69 5907 := join (a:=0) (n:=32) (m:=37) (z:=7805) (w:=(-1898)) p117191x0_1 p117191x1_3
private theorem r117191 : Mixed 117191 117192 := rect_one (certify (K:=120) (blocks:=69) (s:=(-146)) (t:=5907) (by decide +kernel) s117191x0_1 p117191x0_3 (by decide +kernel))
private theorem g117191 : Mixed 117192 117193 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s117193x0_1 : Sum (candidate 117193) 1 120 (-139) := checked (by decide +kernel)
private theorem p117193x0_1 : Sum (page 117193) 0 32 7808 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117193x1_2 : Sum (page 117193) 32 32 (-6258) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117193x2_3 : Sum (page 117193) 64 5 4350 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117193x1_3 : Sum (page 117193) 32 37 (-1908) := join (a:=32) (n:=32) (m:=5) (z:=(-6258)) (w:=4350) p117193x1_2 p117193x2_3
private theorem p117193x0_3 : Sum (page 117193) 0 69 5900 := join (a:=0) (n:=32) (m:=37) (z:=7808) (w:=(-1908)) p117193x0_1 p117193x1_3
private theorem r117193 : Mixed 117193 117194 := rect_one (certify (K:=120) (blocks:=69) (s:=(-139)) (t:=5900) (by decide +kernel) s117193x0_1 p117193x0_3 (by decide +kernel))
private theorem g117193 : Mixed 117194 117203 := from_sparse (skip_interval (n:=9) (w:=0x201841d202518100602) (by decide +kernel))
private theorem s117203x0_1 : Sum (candidate 117203) 1 120 (-125) := checked (by decide +kernel)
private theorem p117203x0_1 : Sum (page 117203) 0 32 7792 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117203x1_2 : Sum (page 117203) 32 32 (-6255) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117203x2_3 : Sum (page 117203) 64 5 4349 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117203x1_3 : Sum (page 117203) 32 37 (-1906) := join (a:=32) (n:=32) (m:=5) (z:=(-6255)) (w:=4349) p117203x1_2 p117203x2_3
private theorem p117203x0_3 : Sum (page 117203) 0 69 5886 := join (a:=0) (n:=32) (m:=37) (z:=7792) (w:=(-1906)) p117203x0_1 p117203x1_3
private theorem r117203 : Mixed 117203 117204 := rect_one (certify (K:=120) (blocks:=69) (s:=(-125)) (t:=5886) (by decide +kernel) s117203x0_1 p117203x0_3 (by decide +kernel))
private theorem g117203 : Mixed 117204 117209 := from_sparse (skip_interval (n:=5) (w:=0x8288080a04) (by decide +kernel))
private theorem s117209x0_1 : Sum (candidate 117209) 1 120 (-138) := checked (by decide +kernel)
private theorem p117209x0_1 : Sum (page 117209) 0 32 7818 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117209x1_2 : Sum (page 117209) 32 32 (-6264) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117209x2_3 : Sum (page 117209) 64 5 4345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117209x1_3 : Sum (page 117209) 32 37 (-1919) := join (a:=32) (n:=32) (m:=5) (z:=(-6264)) (w:=4345) p117209x1_2 p117209x2_3
private theorem p117209x0_3 : Sum (page 117209) 0 69 5899 := join (a:=0) (n:=32) (m:=37) (z:=7818) (w:=(-1919)) p117209x0_1 p117209x1_3
private theorem r117209 : Mixed 117209 117210 := rect_one (certify (K:=120) (blocks:=69) (s:=(-138)) (t:=5899) (by decide +kernel) s117209x0_1 p117209x0_3 (by decide +kernel))
private theorem g117209 : Mixed 117210 117223 := from_sparse (skip_interval (n:=13) (w:=0x20681006027d8800a02018102602) (by decide +kernel))
private theorem s117223x0_1 : Sum (candidate 117223) 1 120 (-127) := checked (by decide +kernel)
private theorem p117223x0_1 : Sum (page 117223) 0 32 7790 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117223x1_2 : Sum (page 117223) 32 32 (-6247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117223x2_3 : Sum (page 117223) 64 5 4345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117223x1_3 : Sum (page 117223) 32 37 (-1902) := join (a:=32) (n:=32) (m:=5) (z:=(-6247)) (w:=4345) p117223x1_2 p117223x2_3
private theorem p117223x0_3 : Sum (page 117223) 0 69 5888 := join (a:=0) (n:=32) (m:=37) (z:=7790) (w:=(-1902)) p117223x0_1 p117223x1_3
private theorem r117223 : Mixed 117223 117224 := rect_one (certify (K:=120) (blocks:=69) (s:=(-127)) (t:=5888) (by decide +kernel) s117223x0_1 p117223x0_3 (by decide +kernel))
private theorem g117223 : Mixed 117224 117239 := from_sparse (skip_interval (n:=15) (w:=0x80604028087610018080e04058081208) (by decide +kernel))
private theorem s117239x0_1 : Sum (candidate 117239) 1 120 (-141) := checked (by decide +kernel)
private theorem p117239x0_1 : Sum (page 117239) 0 32 7830 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117239x1_2 : Sum (page 117239) 32 32 (-6255) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117239x2_3 : Sum (page 117239) 64 5 4327 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117239x1_3 : Sum (page 117239) 32 37 (-1928) := join (a:=32) (n:=32) (m:=5) (z:=(-6255)) (w:=4327) p117239x1_2 p117239x2_3
private theorem p117239x0_3 : Sum (page 117239) 0 69 5902 := join (a:=0) (n:=32) (m:=37) (z:=7830) (w:=(-1928)) p117239x0_1 p117239x1_3
private theorem r117239 : Mixed 117239 117240 := rect_one (certify (K:=120) (blocks:=69) (s:=(-141)) (t:=5902) (by decide +kernel) s117239x0_1 p117239x0_3 (by decide +kernel))
private theorem g117239 : Mixed 117240 117241 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s117241x0_1 : Sum (candidate 117241) 1 120 (-151) := checked (by decide +kernel)
private theorem p117241x0_1 : Sum (page 117241) 0 32 7844 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117241x1_2 : Sum (page 117241) 32 32 (-6259) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117241x2_3 : Sum (page 117241) 64 5 4327 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117241x1_3 : Sum (page 117241) 32 37 (-1932) := join (a:=32) (n:=32) (m:=5) (z:=(-6259)) (w:=4327) p117241x1_2 p117241x2_3
private theorem p117241x0_3 : Sum (page 117241) 0 69 5912 := join (a:=0) (n:=32) (m:=37) (z:=7844) (w:=(-1932)) p117241x0_1 p117241x1_3
private theorem r117241 : Mixed 117241 117242 := rect_one (certify (K:=120) (blocks:=69) (s:=(-151)) (t:=5912) (by decide +kernel) s117241x0_1 p117241x0_3 (by decide +kernel))
private theorem g117241 : Mixed 117242 117251 := from_sparse (skip_interval (n:=9) (w:=0x201b941a02028101202) (by decide +kernel))
private theorem s117251x0_1 : Sum (candidate 117251) 1 120 (-179) := checked (by decide +kernel)
private theorem p117251x0_1 : Sum (page 117251) 0 32 7863 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117251x1_2 : Sum (page 117251) 32 32 (-6254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117251x2_3 : Sum (page 117251) 64 5 4331 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117251x1_3 : Sum (page 117251) 32 37 (-1923) := join (a:=32) (n:=32) (m:=5) (z:=(-6254)) (w:=4331) p117251x1_2 p117251x2_3
private theorem p117251x0_3 : Sum (page 117251) 0 69 5940 := join (a:=0) (n:=32) (m:=37) (z:=7863) (w:=(-1923)) p117251x0_1 p117251x1_3
private theorem r117251 : Mixed 117251 117252 := rect_one (certify (K:=120) (blocks:=69) (s:=(-179)) (t:=5940) (by decide +kernel) s117251x0_1 p117251x0_3 (by decide +kernel))
private theorem g117251 : Mixed 117252 117259 := from_sparse (skip_interval (n:=7) (w:=0x86208018084a04) (by decide +kernel))
private theorem s117259x0_1 : Sum (candidate 117259) 1 120 (-190) := checked (by decide +kernel)
private theorem p117259x0_1 : Sum (page 117259) 0 32 7871 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117259x1_2 : Sum (page 117259) 32 32 (-6242) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117259x2_3 : Sum (page 117259) 64 5 4322 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117259x1_3 : Sum (page 117259) 32 37 (-1920) := join (a:=32) (n:=32) (m:=5) (z:=(-6242)) (w:=4322) p117259x1_2 p117259x2_3
private theorem p117259x0_3 : Sum (page 117259) 0 69 5951 := join (a:=0) (n:=32) (m:=37) (z:=7871) (w:=(-1920)) p117259x0_1 p117259x1_3
private theorem r117259 : Mixed 117259 117260 := rect_one (certify (K:=120) (blocks:=69) (s:=(-190)) (t:=5951) (by decide +kernel) s117259x0_1 p117259x0_3 (by decide +kernel))
private theorem g117259 : Mixed 117260 117269 := from_sparse (skip_interval (n:=9) (w:=0x4018080a104a8083604) (by decide +kernel))
private theorem s117269x0_1 : Sum (candidate 117269) 1 120 (-155) := checked (by decide +kernel)
private theorem p117269x0_1 : Sum (page 117269) 0 32 7882 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117269x1_2 : Sum (page 117269) 32 32 (-6289) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117269x2_3 : Sum (page 117269) 64 5 4323 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117269x1_3 : Sum (page 117269) 32 37 (-1966) := join (a:=32) (n:=32) (m:=5) (z:=(-6289)) (w:=4323) p117269x1_2 p117269x2_3
private theorem p117269x0_3 : Sum (page 117269) 0 69 5916 := join (a:=0) (n:=32) (m:=37) (z:=7882) (w:=(-1966)) p117269x0_1 p117269x1_3
private theorem r117269 : Mixed 117269 117270 := rect_one (certify (K:=120) (blocks:=69) (s:=(-155)) (t:=5916) (by decide +kernel) s117269x0_1 p117269x0_3 (by decide +kernel))
private theorem g117269 : Mixed 117270 117281 := from_sparse (skip_interval (n:=11) (w:=0x8012020b8103202018200e02) (by decide +kernel))
private theorem s117281x0_1 : Sum (candidate 117281) 1 120 (-153) := checked (by decide +kernel)
private theorem p117281x0_1 : Sum (page 117281) 0 32 7878 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117281x1_2 : Sum (page 117281) 32 32 (-6294) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117281x2_3 : Sum (page 117281) 64 5 4330 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117281x1_3 : Sum (page 117281) 32 37 (-1964) := join (a:=32) (n:=32) (m:=5) (z:=(-6294)) (w:=4330) p117281x1_2 p117281x2_3
private theorem p117281x0_3 : Sum (page 117281) 0 69 5914 := join (a:=0) (n:=32) (m:=37) (z:=7878) (w:=(-1964)) p117281x0_1 p117281x1_3
private theorem r117281 : Mixed 117281 117282 := rect_one (certify (K:=120) (blocks:=69) (s:=(-153)) (t:=5914) (by decide +kernel) s117281x0_1 p117281x0_3 (by decide +kernel))
private theorem g117281 : Mixed 117282 117307 := from_sparse (skip_interval (n:=25) (w:=0x2028200602148100e02048400a020581006021a8202602018102202) (by decide +kernel))
private theorem s117307x0_1 : Sum (candidate 117307) 1 120 (-115) := checked (by decide +kernel)
private theorem p117307x0_1 : Sum (page 117307) 0 32 7896 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117307x1_2 : Sum (page 117307) 32 32 (-6339) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117307x2_3 : Sum (page 117307) 64 5 4319 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117307x1_3 : Sum (page 117307) 32 37 (-2020) := join (a:=32) (n:=32) (m:=5) (z:=(-6339)) (w:=4319) p117307x1_2 p117307x2_3
private theorem p117307x0_3 : Sum (page 117307) 0 69 5876 := join (a:=0) (n:=32) (m:=37) (z:=7896) (w:=(-2020)) p117307x0_1 p117307x1_3
private theorem r117307 : Mixed 117307 117308 := rect_one (certify (K:=120) (blocks:=69) (s:=(-115)) (t:=5876) (by decide +kernel) s117307x0_1 p117307x0_3 (by decide +kernel))
private theorem g117307 : Mixed 117308 117319 := from_sparse (skip_interval (n:=11) (w:=0x822040d8080e40248080604) (by decide +kernel))
private theorem s117319x0_1 : Sum (candidate 117319) 1 120 (-105) := checked (by decide +kernel)
private theorem p117319x0_1 : Sum (page 117319) 0 32 7856 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117319x1_2 : Sum (page 117319) 32 32 (-6312) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117319x2_3 : Sum (page 117319) 64 5 4322 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p117319x1_3 : Sum (page 117319) 32 37 (-1990) := join (a:=32) (n:=32) (m:=5) (z:=(-6312)) (w:=4322) p117319x1_2 p117319x2_3
private theorem p117319x0_3 : Sum (page 117319) 0 69 5866 := join (a:=0) (n:=32) (m:=37) (z:=7856) (w:=(-1990)) p117319x0_1 p117319x1_3
private theorem r117319 : Mixed 117319 117320 := rect_one (certify (K:=120) (blocks:=69) (s:=(-105)) (t:=5866) (by decide +kernel) s117319x0_1 p117319x0_3 (by decide +kernel))
private theorem g117319 : Mixed 117320 117329 := from_sparse (skip_interval (n:=9) (w:=0x100180832040b8080608) (by decide +kernel))
private theorem h0_1 : Mixed 116791 116792 := r116791
private theorem h1_2 : Mixed 116792 116797 := g116791
private theorem h2_3 : Mixed 116797 116798 := r116797
private theorem h1_3 : Mixed 116792 116798 := mixed_join (b:=116797) h1_2 h2_3
private theorem h0_3 : Mixed 116791 116798 := mixed_join (b:=116792) h0_1 h1_3
private theorem h3_4 : Mixed 116798 116803 := g116797
private theorem h4_5 : Mixed 116803 116804 := r116803
private theorem h5_6 : Mixed 116804 116819 := g116803
private theorem h4_6 : Mixed 116803 116819 := mixed_join (b:=116804) h4_5 h5_6
private theorem h3_6 : Mixed 116798 116819 := mixed_join (b:=116803) h3_4 h4_6
private theorem h0_6 : Mixed 116791 116819 := mixed_join (b:=116798) h0_3 h3_6
private theorem h6_7 : Mixed 116819 116820 := r116819
private theorem h7_8 : Mixed 116820 116827 := g116819
private theorem h8_9 : Mixed 116827 116828 := r116827
private theorem h7_9 : Mixed 116820 116828 := mixed_join (b:=116827) h7_8 h8_9
private theorem h6_9 : Mixed 116819 116828 := mixed_join (b:=116820) h6_7 h7_9
private theorem h9_10 : Mixed 116828 116833 := g116827
private theorem h10_11 : Mixed 116833 116834 := r116833
private theorem h11_12 : Mixed 116834 116849 := g116833
private theorem h10_12 : Mixed 116833 116849 := mixed_join (b:=116834) h10_11 h11_12
private theorem h9_12 : Mixed 116828 116849 := mixed_join (b:=116833) h9_10 h10_12
private theorem h6_12 : Mixed 116819 116849 := mixed_join (b:=116828) h6_9 h9_12
private theorem h0_12 : Mixed 116791 116849 := mixed_join (b:=116819) h0_6 h6_12
private theorem h12_13 : Mixed 116849 116850 := r116849
private theorem h13_14 : Mixed 116850 116867 := g116849
private theorem h14_15 : Mixed 116867 116868 := r116867
private theorem h13_15 : Mixed 116850 116868 := mixed_join (b:=116867) h13_14 h14_15
private theorem h12_15 : Mixed 116849 116868 := mixed_join (b:=116850) h12_13 h13_15
private theorem h15_16 : Mixed 116868 116881 := g116867
private theorem h16_17 : Mixed 116881 116882 := r116881
private theorem h17_18 : Mixed 116882 116903 := g116881
private theorem h16_18 : Mixed 116881 116903 := mixed_join (b:=116882) h16_17 h17_18
private theorem h15_18 : Mixed 116868 116903 := mixed_join (b:=116881) h15_16 h16_18
private theorem h12_18 : Mixed 116849 116903 := mixed_join (b:=116868) h12_15 h15_18
private theorem h18_19 : Mixed 116903 116904 := r116903
private theorem h19_20 : Mixed 116904 116911 := g116903
private theorem h20_21 : Mixed 116911 116912 := r116911
private theorem h19_21 : Mixed 116904 116912 := mixed_join (b:=116911) h19_20 h20_21
private theorem h18_21 : Mixed 116903 116912 := mixed_join (b:=116904) h18_19 h19_21
private theorem h21_22 : Mixed 116912 116923 := g116911
private theorem h22_23 : Mixed 116923 116924 := r116923
private theorem h23_24 : Mixed 116924 116927 := g116923
private theorem h22_24 : Mixed 116923 116927 := mixed_join (b:=116924) h22_23 h23_24
private theorem h21_24 : Mixed 116912 116927 := mixed_join (b:=116923) h21_22 h22_24
private theorem h18_24 : Mixed 116903 116927 := mixed_join (b:=116912) h18_21 h21_24
private theorem h12_24 : Mixed 116849 116927 := mixed_join (b:=116903) h12_18 h18_24
private theorem h0_24 : Mixed 116791 116927 := mixed_join (b:=116849) h0_12 h12_24
private theorem h24_25 : Mixed 116927 116928 := r116927
private theorem h25_26 : Mixed 116928 116929 := g116927
private theorem h26_27 : Mixed 116929 116930 := r116929
private theorem h25_27 : Mixed 116928 116930 := mixed_join (b:=116929) h25_26 h26_27
private theorem h24_27 : Mixed 116927 116930 := mixed_join (b:=116928) h24_25 h25_27
private theorem h27_28 : Mixed 116930 116933 := g116929
private theorem h28_29 : Mixed 116933 116934 := r116933
private theorem h29_30 : Mixed 116934 116953 := g116933
private theorem h28_30 : Mixed 116933 116953 := mixed_join (b:=116934) h28_29 h29_30
private theorem h27_30 : Mixed 116930 116953 := mixed_join (b:=116933) h27_28 h28_30
private theorem h24_30 : Mixed 116927 116953 := mixed_join (b:=116930) h24_27 h27_30
private theorem h30_31 : Mixed 116953 116954 := r116953
private theorem h31_32 : Mixed 116954 116959 := g116953
private theorem h32_33 : Mixed 116959 116960 := r116959
private theorem h31_33 : Mixed 116954 116960 := mixed_join (b:=116959) h31_32 h32_33
private theorem h30_33 : Mixed 116953 116960 := mixed_join (b:=116954) h30_31 h31_33
private theorem h33_34 : Mixed 116960 116969 := g116959
private theorem h34_35 : Mixed 116969 116970 := r116969
private theorem h35_36 : Mixed 116970 116981 := g116969
private theorem h34_36 : Mixed 116969 116981 := mixed_join (b:=116970) h34_35 h35_36
private theorem h33_36 : Mixed 116960 116981 := mixed_join (b:=116969) h33_34 h34_36
private theorem h30_36 : Mixed 116953 116981 := mixed_join (b:=116960) h30_33 h33_36
private theorem h24_36 : Mixed 116927 116981 := mixed_join (b:=116953) h24_30 h30_36
private theorem h36_37 : Mixed 116981 116982 := r116981
private theorem h37_38 : Mixed 116982 116989 := g116981
private theorem h38_39 : Mixed 116989 116990 := r116989
private theorem h37_39 : Mixed 116982 116990 := mixed_join (b:=116989) h37_38 h38_39
private theorem h36_39 : Mixed 116981 116990 := mixed_join (b:=116982) h36_37 h37_39
private theorem h39_40 : Mixed 116990 116993 := g116989
private theorem h40_41 : Mixed 116993 116994 := r116993
private theorem h41_42 : Mixed 116994 117017 := g116993
private theorem h40_42 : Mixed 116993 117017 := mixed_join (b:=116994) h40_41 h41_42
private theorem h39_42 : Mixed 116990 117017 := mixed_join (b:=116993) h39_40 h40_42
private theorem h36_42 : Mixed 116981 117017 := mixed_join (b:=116990) h36_39 h39_42
private theorem h42_43 : Mixed 117017 117018 := r117017
private theorem h43_44 : Mixed 117018 117023 := g117017
private theorem h44_45 : Mixed 117023 117024 := r117023
private theorem h43_45 : Mixed 117018 117024 := mixed_join (b:=117023) h43_44 h44_45
private theorem h42_45 : Mixed 117017 117024 := mixed_join (b:=117018) h42_43 h43_45
private theorem h45_46 : Mixed 117024 117037 := g117023
private theorem h46_47 : Mixed 117037 117038 := r117037
private theorem h47_48 : Mixed 117038 117041 := g117037
private theorem h46_48 : Mixed 117037 117041 := mixed_join (b:=117038) h46_47 h47_48
private theorem h45_48 : Mixed 117024 117041 := mixed_join (b:=117037) h45_46 h46_48
private theorem h42_48 : Mixed 117017 117041 := mixed_join (b:=117024) h42_45 h45_48
private theorem h36_48 : Mixed 116981 117041 := mixed_join (b:=117017) h36_42 h42_48
private theorem h24_48 : Mixed 116927 117041 := mixed_join (b:=116981) h24_36 h36_48
private theorem h0_48 : Mixed 116791 117041 := mixed_join (b:=116927) h0_24 h24_48
private theorem h48_49 : Mixed 117041 117042 := r117041
private theorem h49_50 : Mixed 117042 117043 := g117041
private theorem h50_51 : Mixed 117043 117044 := r117043
private theorem h49_51 : Mixed 117042 117044 := mixed_join (b:=117043) h49_50 h50_51
private theorem h48_51 : Mixed 117041 117044 := mixed_join (b:=117042) h48_49 h49_51
private theorem h51_52 : Mixed 117044 117053 := g117043
private theorem h52_53 : Mixed 117053 117054 := r117053
private theorem h53_54 : Mixed 117054 117071 := g117053
private theorem h52_54 : Mixed 117053 117071 := mixed_join (b:=117054) h52_53 h53_54
private theorem h51_54 : Mixed 117044 117071 := mixed_join (b:=117053) h51_52 h52_54
private theorem h48_54 : Mixed 117041 117071 := mixed_join (b:=117044) h48_51 h51_54
private theorem h54_55 : Mixed 117071 117072 := r117071
private theorem h55_56 : Mixed 117072 117101 := g117071
private theorem h56_57 : Mixed 117101 117102 := r117101
private theorem h55_57 : Mixed 117072 117102 := mixed_join (b:=117101) h55_56 h56_57
private theorem h54_57 : Mixed 117071 117102 := mixed_join (b:=117072) h54_55 h55_57
private theorem h57_58 : Mixed 117102 117109 := g117101
private theorem h58_59 : Mixed 117109 117110 := r117109
private theorem h59_60 : Mixed 117110 117119 := g117109
private theorem h58_60 : Mixed 117109 117119 := mixed_join (b:=117110) h58_59 h59_60
private theorem h57_60 : Mixed 117102 117119 := mixed_join (b:=117109) h57_58 h58_60
private theorem h54_60 : Mixed 117071 117119 := mixed_join (b:=117102) h54_57 h57_60
private theorem h48_60 : Mixed 117041 117119 := mixed_join (b:=117071) h48_54 h54_60
private theorem h60_61 : Mixed 117119 117120 := r117119
private theorem h61_62 : Mixed 117120 117127 := g117119
private theorem h62_63 : Mixed 117127 117128 := r117127
private theorem h61_63 : Mixed 117120 117128 := mixed_join (b:=117127) h61_62 h62_63
private theorem h60_63 : Mixed 117119 117128 := mixed_join (b:=117120) h60_61 h61_63
private theorem h63_64 : Mixed 117128 117133 := g117127
private theorem h64_65 : Mixed 117133 117134 := r117133
private theorem h65_66 : Mixed 117134 117163 := g117133
private theorem h64_66 : Mixed 117133 117163 := mixed_join (b:=117134) h64_65 h65_66
private theorem h63_66 : Mixed 117128 117163 := mixed_join (b:=117133) h63_64 h64_66
private theorem h60_66 : Mixed 117119 117163 := mixed_join (b:=117128) h60_63 h63_66
private theorem h66_67 : Mixed 117163 117164 := r117163
private theorem h67_68 : Mixed 117164 117167 := g117163
private theorem h68_69 : Mixed 117167 117168 := r117167
private theorem h67_69 : Mixed 117164 117168 := mixed_join (b:=117167) h67_68 h68_69
private theorem h66_69 : Mixed 117163 117168 := mixed_join (b:=117164) h66_67 h67_69
private theorem h69_70 : Mixed 117168 117191 := g117167
private theorem h70_71 : Mixed 117191 117192 := r117191
private theorem h71_72 : Mixed 117192 117193 := g117191
private theorem h70_72 : Mixed 117191 117193 := mixed_join (b:=117192) h70_71 h71_72
private theorem h69_72 : Mixed 117168 117193 := mixed_join (b:=117191) h69_70 h70_72
private theorem h66_72 : Mixed 117163 117193 := mixed_join (b:=117168) h66_69 h69_72
private theorem h60_72 : Mixed 117119 117193 := mixed_join (b:=117163) h60_66 h66_72
private theorem h48_72 : Mixed 117041 117193 := mixed_join (b:=117119) h48_60 h60_72
private theorem h72_73 : Mixed 117193 117194 := r117193
private theorem h73_74 : Mixed 117194 117203 := g117193
private theorem h74_75 : Mixed 117203 117204 := r117203
private theorem h73_75 : Mixed 117194 117204 := mixed_join (b:=117203) h73_74 h74_75
private theorem h72_75 : Mixed 117193 117204 := mixed_join (b:=117194) h72_73 h73_75
private theorem h75_76 : Mixed 117204 117209 := g117203
private theorem h76_77 : Mixed 117209 117210 := r117209
private theorem h77_78 : Mixed 117210 117223 := g117209
private theorem h76_78 : Mixed 117209 117223 := mixed_join (b:=117210) h76_77 h77_78
private theorem h75_78 : Mixed 117204 117223 := mixed_join (b:=117209) h75_76 h76_78
private theorem h72_78 : Mixed 117193 117223 := mixed_join (b:=117204) h72_75 h75_78
private theorem h78_79 : Mixed 117223 117224 := r117223
private theorem h79_80 : Mixed 117224 117239 := g117223
private theorem h80_81 : Mixed 117239 117240 := r117239
private theorem h79_81 : Mixed 117224 117240 := mixed_join (b:=117239) h79_80 h80_81
private theorem h78_81 : Mixed 117223 117240 := mixed_join (b:=117224) h78_79 h79_81
private theorem h81_82 : Mixed 117240 117241 := g117239
private theorem h82_83 : Mixed 117241 117242 := r117241
private theorem h83_84 : Mixed 117242 117251 := g117241
private theorem h82_84 : Mixed 117241 117251 := mixed_join (b:=117242) h82_83 h83_84
private theorem h81_84 : Mixed 117240 117251 := mixed_join (b:=117241) h81_82 h82_84
private theorem h78_84 : Mixed 117223 117251 := mixed_join (b:=117240) h78_81 h81_84
private theorem h72_84 : Mixed 117193 117251 := mixed_join (b:=117223) h72_78 h78_84
private theorem h84_85 : Mixed 117251 117252 := r117251
private theorem h85_86 : Mixed 117252 117259 := g117251
private theorem h86_87 : Mixed 117259 117260 := r117259
private theorem h85_87 : Mixed 117252 117260 := mixed_join (b:=117259) h85_86 h86_87
private theorem h84_87 : Mixed 117251 117260 := mixed_join (b:=117252) h84_85 h85_87
private theorem h87_88 : Mixed 117260 117269 := g117259
private theorem h88_89 : Mixed 117269 117270 := r117269
private theorem h89_90 : Mixed 117270 117281 := g117269
private theorem h88_90 : Mixed 117269 117281 := mixed_join (b:=117270) h88_89 h89_90
private theorem h87_90 : Mixed 117260 117281 := mixed_join (b:=117269) h87_88 h88_90
private theorem h84_90 : Mixed 117251 117281 := mixed_join (b:=117260) h84_87 h87_90
private theorem h90_91 : Mixed 117281 117282 := r117281
private theorem h91_92 : Mixed 117282 117307 := g117281
private theorem h92_93 : Mixed 117307 117308 := r117307
private theorem h91_93 : Mixed 117282 117308 := mixed_join (b:=117307) h91_92 h92_93
private theorem h90_93 : Mixed 117281 117308 := mixed_join (b:=117282) h90_91 h91_93
private theorem h93_94 : Mixed 117308 117319 := g117307
private theorem h94_95 : Mixed 117319 117320 := r117319
private theorem h95_96 : Mixed 117320 117329 := g117319
private theorem h94_96 : Mixed 117319 117329 := mixed_join (b:=117320) h94_95 h95_96
private theorem h93_96 : Mixed 117308 117329 := mixed_join (b:=117319) h93_94 h94_96
private theorem h90_96 : Mixed 117281 117329 := mixed_join (b:=117308) h90_93 h93_96
private theorem h84_96 : Mixed 117251 117329 := mixed_join (b:=117281) h84_90 h90_96
private theorem h72_96 : Mixed 117193 117329 := mixed_join (b:=117251) h72_84 h84_96
private theorem h48_96 : Mixed 117041 117329 := mixed_join (b:=117193) h48_72 h72_96
private theorem h0_96 : Mixed 116791 117329 := mixed_join (b:=117041) h0_48 h48_96
public theorem rows : Mixed 116791 117329 := h0_96
end ButheNumeric.Rect.RectGroup232
