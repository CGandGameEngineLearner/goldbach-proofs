module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup214
private theorem s106657x0_1 : Sum (candidate 106657) 1 127 (-232) := checked (by decide +kernel)
private theorem p106657x0_1 : Sum (page 106657) 0 32 8598 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106657x1_2 : Sum (page 106657) 32 32 (-6968) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106657x2_3 : Sum (page 106657) 64 8 3175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106657x1_3 : Sum (page 106657) 32 40 (-3793) := join (a:=32) (n:=32) (m:=8) (z:=(-6968)) (w:=3175) p106657x1_2 p106657x2_3
private theorem p106657x0_3 : Sum (page 106657) 0 72 4805 := join (a:=0) (n:=32) (m:=40) (z:=8598) (w:=(-3793)) p106657x0_1 p106657x1_3
private theorem r106657 : Mixed 106657 106658 := rect_one (certify (K:=127) (blocks:=72) (s:=(-232)) (t:=4805) (by decide +kernel) s106657x0_1 p106657x0_3 (by decide +kernel))
private theorem g106657 : Mixed 106658 106661 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s106661x0_1 : Sum (candidate 106661) 1 127 (-246) := checked (by decide +kernel)
private theorem p106661x0_1 : Sum (page 106661) 0 32 8587 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106661x1_2 : Sum (page 106661) 32 32 (-6940) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106661x2_3 : Sum (page 106661) 64 8 3172 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106661x1_3 : Sum (page 106661) 32 40 (-3768) := join (a:=32) (n:=32) (m:=8) (z:=(-6940)) (w:=3172) p106661x1_2 p106661x2_3
private theorem p106661x0_3 : Sum (page 106661) 0 72 4819 := join (a:=0) (n:=32) (m:=40) (z:=8587) (w:=(-3768)) p106661x0_1 p106661x1_3
private theorem r106661 : Mixed 106661 106662 := rect_one (certify (K:=127) (blocks:=72) (s:=(-246)) (t:=4819) (by decide +kernel) s106661x0_1 p106661x0_3 (by decide +kernel))
private theorem g106661 : Mixed 106662 106663 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s106663x0_1 : Sum (candidate 106663) 1 127 (-247) := checked (by decide +kernel)
private theorem p106663x0_1 : Sum (page 106663) 0 32 8586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106663x1_2 : Sum (page 106663) 32 32 (-6938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106663x2_3 : Sum (page 106663) 64 8 3172 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106663x1_3 : Sum (page 106663) 32 40 (-3766) := join (a:=32) (n:=32) (m:=8) (z:=(-6938)) (w:=3172) p106663x1_2 p106663x2_3
private theorem p106663x0_3 : Sum (page 106663) 0 72 4820 := join (a:=0) (n:=32) (m:=40) (z:=8586) (w:=(-3766)) p106663x0_1 p106663x1_3
private theorem r106663 : Mixed 106663 106664 := rect_one (certify (K:=127) (blocks:=72) (s:=(-247)) (t:=4820) (by decide +kernel) s106663x0_1 p106663x0_3 (by decide +kernel))
private theorem g106663 : Mixed 106664 106669 := from_sparse (skip_interval (n:=5) (w:=0x4058080608) (by decide +kernel))
private theorem s106669x0_1 : Sum (candidate 106669) 1 127 (-237) := checked (by decide +kernel)
private theorem p106669x0_1 : Sum (page 106669) 0 32 8599 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106669x1_2 : Sum (page 106669) 32 32 (-6960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106669x2_3 : Sum (page 106669) 64 8 3171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106669x1_3 : Sum (page 106669) 32 40 (-3789) := join (a:=32) (n:=32) (m:=8) (z:=(-6960)) (w:=3171) p106669x1_2 p106669x2_3
private theorem p106669x0_3 : Sum (page 106669) 0 72 4810 := join (a:=0) (n:=32) (m:=40) (z:=8599) (w:=(-3789)) p106669x0_1 p106669x1_3
private theorem r106669 : Mixed 106669 106670 := rect_one (certify (K:=127) (blocks:=72) (s:=(-237)) (t:=4810) (by decide +kernel) s106669x0_1 p106669x0_3 (by decide +kernel))
private theorem g106669 : Mixed 106670 106681 := from_sparse (skip_interval (n:=11) (w:=0x20d6027981032029b8400602) (by decide +kernel))
private theorem s106681x0_1 : Sum (candidate 106681) 1 127 (-277) := checked (by decide +kernel)
private theorem p106681x0_1 : Sum (page 106681) 0 32 8606 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106681x1_2 : Sum (page 106681) 32 32 (-6924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106681x2_3 : Sum (page 106681) 64 8 3168 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106681x1_3 : Sum (page 106681) 32 40 (-3756) := join (a:=32) (n:=32) (m:=8) (z:=(-6924)) (w:=3168) p106681x1_2 p106681x2_3
private theorem p106681x0_3 : Sum (page 106681) 0 72 4850 := join (a:=0) (n:=32) (m:=40) (z:=8606) (w:=(-3756)) p106681x0_1 p106681x1_3
private theorem r106681 : Mixed 106681 106682 := rect_one (certify (K:=127) (blocks:=72) (s:=(-277)) (t:=4850) (by decide +kernel) s106681x0_1 p106681x0_3 (by decide +kernel))
private theorem g106681 : Mixed 106682 106693 := from_sparse (skip_interval (n:=11) (w:=0x101a02019000e02028100602) (by decide +kernel))
private theorem s106693x0_1 : Sum (candidate 106693) 1 127 (-301) := checked (by decide +kernel)
private theorem p106693x0_1 : Sum (page 106693) 0 32 8626 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106693x1_2 : Sum (page 106693) 32 32 (-6927) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106693x2_3 : Sum (page 106693) 64 8 3175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106693x1_3 : Sum (page 106693) 32 40 (-3752) := join (a:=32) (n:=32) (m:=8) (z:=(-6927)) (w:=3175) p106693x1_2 p106693x2_3
private theorem p106693x0_3 : Sum (page 106693) 0 72 4874 := join (a:=0) (n:=32) (m:=40) (z:=8626) (w:=(-3752)) p106693x0_1 p106693x1_3
private theorem r106693 : Mixed 106693 106694 := rect_one (certify (K:=127) (blocks:=72) (s:=(-301)) (t:=4874) (by decide +kernel) s106693x0_1 p106693x0_3 (by decide +kernel))
private theorem g106693 : Mixed 106694 106699 := from_sparse (skip_interval (n:=5) (w:=0x20b8201202) (by decide +kernel))
private theorem s106699x0_1 : Sum (candidate 106699) 1 127 (-300) := checked (by decide +kernel)
private theorem p106699x0_1 : Sum (page 106699) 0 32 8619 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106699x1_2 : Sum (page 106699) 32 32 (-6929) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106699x2_3 : Sum (page 106699) 64 8 3183 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106699x1_3 : Sum (page 106699) 32 40 (-3746) := join (a:=32) (n:=32) (m:=8) (z:=(-6929)) (w:=3183) p106699x1_2 p106699x2_3
private theorem p106699x0_3 : Sum (page 106699) 0 72 4873 := join (a:=0) (n:=32) (m:=40) (z:=8619) (w:=(-3746)) p106699x0_1 p106699x1_3
private theorem r106699 : Mixed 106699 106700 := rect_one (certify (K:=127) (blocks:=72) (s:=(-300)) (t:=4873) (by decide +kernel) s106699x0_1 p106699x0_3 (by decide +kernel))
private theorem g106699 : Mixed 106700 106703 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s106703x0_1 : Sum (candidate 106703) 1 127 (-306) := checked (by decide +kernel)
private theorem p106703x0_1 : Sum (page 106703) 0 32 8623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106703x1_2 : Sum (page 106703) 32 32 (-6934) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106703x2_3 : Sum (page 106703) 64 8 3190 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106703x1_3 : Sum (page 106703) 32 40 (-3744) := join (a:=32) (n:=32) (m:=8) (z:=(-6934)) (w:=3190) p106703x1_2 p106703x2_3
private theorem p106703x0_3 : Sum (page 106703) 0 72 4879 := join (a:=0) (n:=32) (m:=40) (z:=8623) (w:=(-3744)) p106703x0_1 p106703x1_3
private theorem r106703 : Mixed 106703 106704 := rect_one (certify (K:=127) (blocks:=72) (s:=(-306)) (t:=4879) (by decide +kernel) s106703x0_1 p106703x0_3 (by decide +kernel))
private theorem g106703 : Mixed 106704 106721 := from_sparse (skip_interval (n:=17) (w:=0x20018081a04028081208058082204018080a10) (by decide +kernel))
private theorem s106721x0_1 : Sum (candidate 106721) 1 127 (-312) := checked (by decide +kernel)
private theorem p106721x0_1 : Sum (page 106721) 0 32 8639 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106721x1_2 : Sum (page 106721) 32 32 (-6963) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106721x2_3 : Sum (page 106721) 64 8 3209 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106721x1_3 : Sum (page 106721) 32 40 (-3754) := join (a:=32) (n:=32) (m:=8) (z:=(-6963)) (w:=3209) p106721x1_2 p106721x2_3
private theorem p106721x0_3 : Sum (page 106721) 0 72 4885 := join (a:=0) (n:=32) (m:=40) (z:=8639) (w:=(-3754)) p106721x0_1 p106721x1_3
private theorem r106721 : Mixed 106721 106722 := rect_one (certify (K:=127) (blocks:=72) (s:=(-312)) (t:=4885) (by decide +kernel) s106721x0_1 p106721x0_3 (by decide +kernel))
private theorem g106721 : Mixed 106722 106727 := from_sparse (skip_interval (n:=5) (w:=0x2018102602) (by decide +kernel))
private theorem s106727x0_1 : Sum (candidate 106727) 1 127 (-302) := checked (by decide +kernel)
private theorem p106727x0_1 : Sum (page 106727) 0 32 8646 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106727x1_2 : Sum (page 106727) 32 32 (-6990) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106727x2_3 : Sum (page 106727) 64 8 3219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106727x1_3 : Sum (page 106727) 32 40 (-3771) := join (a:=32) (n:=32) (m:=8) (z:=(-6990)) (w:=3219) p106727x1_2 p106727x2_3
private theorem p106727x0_3 : Sum (page 106727) 0 72 4875 := join (a:=0) (n:=32) (m:=40) (z:=8646) (w:=(-3771)) p106727x0_1 p106727x1_3
private theorem r106727 : Mixed 106727 106728 := rect_one (certify (K:=127) (blocks:=72) (s:=(-302)) (t:=4875) (by decide +kernel) s106727x0_1 p106727x0_3 (by decide +kernel))
private theorem g106727 : Mixed 106728 106739 := from_sparse (skip_interval (n:=11) (w:=0x806100280816040d8080e08) (by decide +kernel))
private theorem s106739x0_1 : Sum (candidate 106739) 1 127 (-317) := checked (by decide +kernel)
private theorem p106739x0_1 : Sum (page 106739) 0 32 8622 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106739x1_2 : Sum (page 106739) 32 32 (-6944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106739x2_3 : Sum (page 106739) 64 8 3212 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106739x1_3 : Sum (page 106739) 32 40 (-3732) := join (a:=32) (n:=32) (m:=8) (z:=(-6944)) (w:=3212) p106739x1_2 p106739x2_3
private theorem p106739x0_3 : Sum (page 106739) 0 72 4890 := join (a:=0) (n:=32) (m:=40) (z:=8622) (w:=(-3732)) p106739x0_1 p106739x1_3
private theorem r106739 : Mixed 106739 106740 := rect_one (certify (K:=127) (blocks:=72) (s:=(-317)) (t:=4890) (by decide +kernel) s106739x0_1 p106739x0_3 (by decide +kernel))
private theorem g106739 : Mixed 106740 106747 := from_sparse (skip_interval (n:=7) (w:=0x80a08018095a04) (by decide +kernel))
private theorem s106747x0_1 : Sum (candidate 106747) 1 127 (-348) := checked (by decide +kernel)
private theorem p106747x0_1 : Sum (page 106747) 0 32 8646 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106747x1_2 : Sum (page 106747) 32 32 (-6931) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106747x2_3 : Sum (page 106747) 64 8 3206 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106747x1_3 : Sum (page 106747) 32 40 (-3725) := join (a:=32) (n:=32) (m:=8) (z:=(-6931)) (w:=3206) p106747x1_2 p106747x2_3
private theorem p106747x0_3 : Sum (page 106747) 0 72 4921 := join (a:=0) (n:=32) (m:=40) (z:=8646) (w:=(-3725)) p106747x0_1 p106747x1_3
private theorem r106747 : Mixed 106747 106748 := rect_one (certify (K:=127) (blocks:=72) (s:=(-348)) (t:=4921) (by decide +kernel) s106747x0_1 p106747x0_3 (by decide +kernel))
private theorem g106747 : Mixed 106748 106751 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s106751x0_1 : Sum (candidate 106751) 1 127 (-338) := checked (by decide +kernel)
private theorem p106751x0_1 : Sum (page 106751) 0 32 8633 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106751x1_2 : Sum (page 106751) 32 32 (-6930) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106751x2_3 : Sum (page 106751) 64 8 3208 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106751x1_3 : Sum (page 106751) 32 40 (-3722) := join (a:=32) (n:=32) (m:=8) (z:=(-6930)) (w:=3208) p106751x1_2 p106751x2_3
private theorem p106751x0_3 : Sum (page 106751) 0 72 4911 := join (a:=0) (n:=32) (m:=40) (z:=8633) (w:=(-3722)) p106751x0_1 p106751x1_3
private theorem r106751 : Mixed 106751 106752 := rect_one (certify (K:=127) (blocks:=72) (s:=(-338)) (t:=4911) (by decide +kernel) s106751x0_1 p106751x0_3 (by decide +kernel))
private theorem g106751 : Mixed 106752 106753 := from_sparse (skip_interval (n:=1) (w:=0x100) (by decide +kernel))
private theorem s106753x0_1 : Sum (candidate 106753) 1 127 (-346) := checked (by decide +kernel)
private theorem p106753x0_1 : Sum (page 106753) 0 32 8634 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106753x1_2 : Sum (page 106753) 32 32 (-6924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106753x2_3 : Sum (page 106753) 64 8 3209 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106753x1_3 : Sum (page 106753) 32 40 (-3715) := join (a:=32) (n:=32) (m:=8) (z:=(-6924)) (w:=3209) p106753x1_2 p106753x2_3
private theorem p106753x0_3 : Sum (page 106753) 0 72 4919 := join (a:=0) (n:=32) (m:=40) (z:=8634) (w:=(-3715)) p106753x0_1 p106753x1_3
private theorem r106753 : Mixed 106753 106754 := rect_one (certify (K:=127) (blocks:=72) (s:=(-346)) (t:=4919) (by decide +kernel) s106753x0_1 p106753x0_3 (by decide +kernel))
private theorem g106753 : Mixed 106754 106759 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s106759x0_1 : Sum (candidate 106759) 1 127 (-320) := checked (by decide +kernel)
private theorem p106759x0_1 : Sum (page 106759) 0 32 8623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106759x1_2 : Sum (page 106759) 32 32 (-6935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106759x2_3 : Sum (page 106759) 64 8 3205 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106759x1_3 : Sum (page 106759) 32 40 (-3730) := join (a:=32) (n:=32) (m:=8) (z:=(-6935)) (w:=3205) p106759x1_2 p106759x2_3
private theorem p106759x0_3 : Sum (page 106759) 0 72 4893 := join (a:=0) (n:=32) (m:=40) (z:=8623) (w:=(-3730)) p106759x0_1 p106759x1_3
private theorem r106759 : Mixed 106759 106760 := rect_one (certify (K:=127) (blocks:=72) (s:=(-320)) (t:=4893) (by decide +kernel) s106759x0_1 p106759x0_3 (by decide +kernel))
private theorem g106759 : Mixed 106760 106781 := from_sparse (skip_interval (n:=21) (w:=0x40180816080c8080604188081a10048080a04788080608) (by decide +kernel))
private theorem s106781x0_1 : Sum (candidate 106781) 1 127 (-310) := checked (by decide +kernel)
private theorem p106781x0_1 : Sum (page 106781) 0 32 8645 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106781x1_2 : Sum (page 106781) 32 32 (-6955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106781x2_3 : Sum (page 106781) 64 8 3193 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106781x1_3 : Sum (page 106781) 32 40 (-3762) := join (a:=32) (n:=32) (m:=8) (z:=(-6955)) (w:=3193) p106781x1_2 p106781x2_3
private theorem p106781x0_3 : Sum (page 106781) 0 72 4883 := join (a:=0) (n:=32) (m:=40) (z:=8645) (w:=(-3762)) p106781x0_1 p106781x1_3
private theorem r106781 : Mixed 106781 106782 := rect_one (certify (K:=127) (blocks:=72) (s:=(-310)) (t:=4883) (by decide +kernel) s106781x0_1 p106781x0_3 (by decide +kernel))
private theorem g106781 : Mixed 106782 106783 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s106783x0_1 : Sum (candidate 106783) 1 127 (-312) := checked (by decide +kernel)
private theorem p106783x0_1 : Sum (page 106783) 0 32 8642 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106783x1_2 : Sum (page 106783) 32 32 (-6948) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106783x2_3 : Sum (page 106783) 64 8 3191 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106783x1_3 : Sum (page 106783) 32 40 (-3757) := join (a:=32) (n:=32) (m:=8) (z:=(-6948)) (w:=3191) p106783x1_2 p106783x2_3
private theorem p106783x0_3 : Sum (page 106783) 0 72 4885 := join (a:=0) (n:=32) (m:=40) (z:=8642) (w:=(-3757)) p106783x0_1 p106783x1_3
private theorem r106783 : Mixed 106783 106784 := rect_one (certify (K:=127) (blocks:=72) (s:=(-312)) (t:=4885) (by decide +kernel) s106783x0_1 p106783x0_3 (by decide +kernel))
private theorem g106783 : Mixed 106784 106787 := from_sparse (skip_interval (n:=3) (w:=0x83620) (by decide +kernel))
private theorem s106787x0_1 : Sum (candidate 106787) 1 127 (-306) := checked (by decide +kernel)
private theorem p106787x0_1 : Sum (page 106787) 0 32 8642 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106787x1_2 : Sum (page 106787) 32 32 (-6954) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106787x2_3 : Sum (page 106787) 64 8 3191 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106787x1_3 : Sum (page 106787) 32 40 (-3763) := join (a:=32) (n:=32) (m:=8) (z:=(-6954)) (w:=3191) p106787x1_2 p106787x2_3
private theorem p106787x0_3 : Sum (page 106787) 0 72 4879 := join (a:=0) (n:=32) (m:=40) (z:=8642) (w:=(-3763)) p106787x0_1 p106787x1_3
private theorem r106787 : Mixed 106787 106788 := rect_one (certify (K:=127) (blocks:=72) (s:=(-306)) (t:=4879) (by decide +kernel) s106787x0_1 p106787x0_3 (by decide +kernel))
private theorem g106787 : Mixed 106788 106801 := from_sparse (skip_interval (n:=13) (w:=0x100380806040280a1a08018082e04) (by decide +kernel))
private theorem s106801x0_1 : Sum (candidate 106801) 1 126 (-344) := checked (by decide +kernel)
private theorem p106801x0_1 : Sum (page 106801) 0 32 8622 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106801x1_2 : Sum (page 106801) 32 32 (-6923) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106801x2_3 : Sum (page 106801) 64 8 3182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106801x1_3 : Sum (page 106801) 32 40 (-3741) := join (a:=32) (n:=32) (m:=8) (z:=(-6923)) (w:=3182) p106801x1_2 p106801x2_3
private theorem p106801x0_3 : Sum (page 106801) 0 72 4881 := join (a:=0) (n:=32) (m:=40) (z:=8622) (w:=(-3741)) p106801x0_1 p106801x1_3
private theorem r106801 : Mixed 106801 106802 := rect_one (certify (K:=126) (blocks:=72) (s:=(-344)) (t:=4881) (by decide +kernel) s106801x0_1 p106801x0_3 (by decide +kernel))
private theorem g106801 : Mixed 106802 106823 := from_sparse (skip_interval (n:=21) (w:=0x2048104a026f900060203810220201820fe02028101202) (by decide +kernel))
private theorem s106823x0_1 : Sum (candidate 106823) 1 126 (-328) := checked (by decide +kernel)
private theorem p106823x0_1 : Sum (page 106823) 0 32 8629 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106823x1_2 : Sum (page 106823) 32 32 (-6924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106823x2_3 : Sum (page 106823) 64 8 3160 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106823x1_3 : Sum (page 106823) 32 40 (-3764) := join (a:=32) (n:=32) (m:=8) (z:=(-6924)) (w:=3160) p106823x1_2 p106823x2_3
private theorem p106823x0_3 : Sum (page 106823) 0 72 4865 := join (a:=0) (n:=32) (m:=40) (z:=8629) (w:=(-3764)) p106823x0_1 p106823x1_3
private theorem r106823 : Mixed 106823 106824 := rect_one (certify (K:=126) (blocks:=72) (s:=(-328)) (t:=4865) (by decide +kernel) s106823x0_1 p106823x0_3 (by decide +kernel))
private theorem g106823 : Mixed 106824 106853 := from_sparse (skip_interval (n:=29) (w:=0x40180876200680806043c8080e082880826040280806101780a7a04018083208) (by decide +kernel))
private theorem s106853x0_1 : Sum (candidate 106853) 1 126 (-352) := checked (by decide +kernel)
private theorem p106853x0_1 : Sum (page 106853) 0 32 8599 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106853x1_2 : Sum (page 106853) 32 32 (-6875) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106853x2_3 : Sum (page 106853) 64 8 3165 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106853x1_3 : Sum (page 106853) 32 40 (-3710) := join (a:=32) (n:=32) (m:=8) (z:=(-6875)) (w:=3165) p106853x1_2 p106853x2_3
private theorem p106853x0_3 : Sum (page 106853) 0 72 4889 := join (a:=0) (n:=32) (m:=40) (z:=8599) (w:=(-3710)) p106853x0_1 p106853x1_3
private theorem r106853 : Mixed 106853 106854 := rect_one (certify (K:=126) (blocks:=72) (s:=(-352)) (t:=4889) (by decide +kernel) s106853x0_1 p106853x0_3 (by decide +kernel))
private theorem g106853 : Mixed 106854 106859 := from_sparse (skip_interval (n:=5) (w:=0x2048200a02) (by decide +kernel))
private theorem s106859x0_1 : Sum (candidate 106859) 1 126 (-339) := checked (by decide +kernel)
private theorem p106859x0_1 : Sum (page 106859) 0 32 8597 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106859x1_2 : Sum (page 106859) 32 32 (-6882) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106859x2_3 : Sum (page 106859) 64 8 3161 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106859x1_3 : Sum (page 106859) 32 40 (-3721) := join (a:=32) (n:=32) (m:=8) (z:=(-6882)) (w:=3161) p106859x1_2 p106859x2_3
private theorem p106859x0_3 : Sum (page 106859) 0 72 4876 := join (a:=0) (n:=32) (m:=40) (z:=8597) (w:=(-3721)) p106859x0_1 p106859x1_3
private theorem r106859 : Mixed 106859 106860 := rect_one (certify (K:=126) (blocks:=72) (s:=(-339)) (t:=4876) (by decide +kernel) s106859x0_1 p106859x0_3 (by decide +kernel))
private theorem g106859 : Mixed 106860 106861 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s106861x0_1 : Sum (candidate 106861) 1 126 (-335) := checked (by decide +kernel)
private theorem p106861x0_1 : Sum (page 106861) 0 32 8597 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106861x1_2 : Sum (page 106861) 32 32 (-6880) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106861x2_3 : Sum (page 106861) 64 8 3155 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106861x1_3 : Sum (page 106861) 32 40 (-3725) := join (a:=32) (n:=32) (m:=8) (z:=(-6880)) (w:=3155) p106861x1_2 p106861x2_3
private theorem p106861x0_3 : Sum (page 106861) 0 72 4872 := join (a:=0) (n:=32) (m:=40) (z:=8597) (w:=(-3725)) p106861x0_1 p106861x1_3
private theorem r106861 : Mixed 106861 106862 := rect_one (certify (K:=126) (blocks:=72) (s:=(-335)) (t:=4872) (by decide +kernel) s106861x0_1 p106861x0_3 (by decide +kernel))
private theorem g106861 : Mixed 106862 106867 := from_sparse (skip_interval (n:=5) (w:=0x2028400602) (by decide +kernel))
private theorem s106867x0_1 : Sum (candidate 106867) 1 126 (-334) := checked (by decide +kernel)
private theorem p106867x0_1 : Sum (page 106867) 0 32 8594 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106867x1_2 : Sum (page 106867) 32 32 (-6887) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106867x2_3 : Sum (page 106867) 64 8 3164 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106867x1_3 : Sum (page 106867) 32 40 (-3723) := join (a:=32) (n:=32) (m:=8) (z:=(-6887)) (w:=3164) p106867x1_2 p106867x2_3
private theorem p106867x0_3 : Sum (page 106867) 0 72 4871 := join (a:=0) (n:=32) (m:=40) (z:=8594) (w:=(-3723)) p106867x0_1 p106867x1_3
private theorem r106867 : Mixed 106867 106868 := rect_one (certify (K:=126) (blocks:=72) (s:=(-334)) (t:=4871) (by decide +kernel) s106867x0_1 p106867x0_3 (by decide +kernel))
private theorem g106867 : Mixed 106868 106871 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s106871x0_1 : Sum (candidate 106871) 1 126 (-353) := checked (by decide +kernel)
private theorem p106871x0_1 : Sum (page 106871) 0 32 8598 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106871x1_2 : Sum (page 106871) 32 32 (-6872) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106871x2_3 : Sum (page 106871) 64 8 3164 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106871x1_3 : Sum (page 106871) 32 40 (-3708) := join (a:=32) (n:=32) (m:=8) (z:=(-6872)) (w:=3164) p106871x1_2 p106871x2_3
private theorem p106871x0_3 : Sum (page 106871) 0 72 4890 := join (a:=0) (n:=32) (m:=40) (z:=8598) (w:=(-3708)) p106871x0_1 p106871x1_3
private theorem r106871 : Mixed 106871 106872 := rect_one (certify (K:=126) (blocks:=72) (s:=(-353)) (t:=4890) (by decide +kernel) s106871x0_1 p106871x0_3 (by decide +kernel))
private theorem g106871 : Mixed 106872 106877 := from_sparse (skip_interval (n:=5) (w:=0x4048081a08) (by decide +kernel))
private theorem s106877x0_1 : Sum (candidate 106877) 1 126 (-316) := checked (by decide +kernel)
private theorem p106877x0_1 : Sum (page 106877) 0 32 8614 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106877x1_2 : Sum (page 106877) 32 32 (-6924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106877x2_3 : Sum (page 106877) 64 8 3163 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106877x1_3 : Sum (page 106877) 32 40 (-3761) := join (a:=32) (n:=32) (m:=8) (z:=(-6924)) (w:=3163) p106877x1_2 p106877x2_3
private theorem p106877x0_3 : Sum (page 106877) 0 72 4853 := join (a:=0) (n:=32) (m:=40) (z:=8614) (w:=(-3761)) p106877x0_1 p106877x1_3
private theorem r106877 : Mixed 106877 106878 := rect_one (certify (K:=126) (blocks:=72) (s:=(-316)) (t:=4853) (by decide +kernel) s106877x0_1 p106877x0_3 (by decide +kernel))
private theorem g106877 : Mixed 106878 106903 := from_sparse (skip_interval (n:=25) (w:=0x21a8100602038400a020d81116022c8200602028100e0201a002202) (by decide +kernel))
private theorem s106903x0_1 : Sum (candidate 106903) 1 126 (-280) := checked (by decide +kernel)
private theorem p106903x0_1 : Sum (page 106903) 0 32 8560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106903x1_2 : Sum (page 106903) 32 32 (-6896) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106903x2_3 : Sum (page 106903) 64 8 3153 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106903x1_3 : Sum (page 106903) 32 40 (-3743) := join (a:=32) (n:=32) (m:=8) (z:=(-6896)) (w:=3153) p106903x1_2 p106903x2_3
private theorem p106903x0_3 : Sum (page 106903) 0 72 4817 := join (a:=0) (n:=32) (m:=40) (z:=8560) (w:=(-3743)) p106903x0_1 p106903x1_3
private theorem r106903 : Mixed 106903 106904 := rect_one (certify (K:=126) (blocks:=72) (s:=(-280)) (t:=4817) (by decide +kernel) s106903x0_1 p106903x0_3 (by decide +kernel))
private theorem g106903 : Mixed 106904 106907 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s106907x0_1 : Sum (candidate 106907) 1 126 (-281) := checked (by decide +kernel)
private theorem p106907x0_1 : Sum (page 106907) 0 32 8572 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106907x1_2 : Sum (page 106907) 32 32 (-6908) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106907x2_3 : Sum (page 106907) 64 8 3154 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106907x1_3 : Sum (page 106907) 32 40 (-3754) := join (a:=32) (n:=32) (m:=8) (z:=(-6908)) (w:=3154) p106907x1_2 p106907x2_3
private theorem p106907x0_3 : Sum (page 106907) 0 72 4818 := join (a:=0) (n:=32) (m:=40) (z:=8572) (w:=(-3754)) p106907x0_1 p106907x1_3
private theorem r106907 : Mixed 106907 106908 := rect_one (certify (K:=126) (blocks:=72) (s:=(-281)) (t:=4818) (by decide +kernel) s106907x0_1 p106907x0_3 (by decide +kernel))
private theorem g106907 : Mixed 106908 106921 := from_sparse (skip_interval (n:=13) (w:=0x80f8080604028082220048081604) (by decide +kernel))
private theorem s106921x0_1 : Sum (candidate 106921) 1 126 (-325) := checked (by decide +kernel)
private theorem p106921x0_1 : Sum (page 106921) 0 32 8598 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106921x1_2 : Sum (page 106921) 32 32 (-6895) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106921x2_3 : Sum (page 106921) 64 8 3159 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106921x1_3 : Sum (page 106921) 32 40 (-3736) := join (a:=32) (n:=32) (m:=8) (z:=(-6895)) (w:=3159) p106921x1_2 p106921x2_3
private theorem p106921x0_3 : Sum (page 106921) 0 72 4862 := join (a:=0) (n:=32) (m:=40) (z:=8598) (w:=(-3736)) p106921x0_1 p106921x1_3
private theorem r106921 : Mixed 106921 106922 := rect_one (certify (K:=126) (blocks:=72) (s:=(-325)) (t:=4862) (by decide +kernel) s106921x0_1 p106921x0_3 (by decide +kernel))
private theorem g106921 : Mixed 106922 106937 := from_sparse (skip_interval (n:=15) (w:=0x2006021e8101602048402e020c8100602) (by decide +kernel))
private theorem s106937x0_1 : Sum (candidate 106937) 1 126 (-324) := checked (by decide +kernel)
private theorem p106937x0_1 : Sum (page 106937) 0 32 8596 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106937x1_2 : Sum (page 106937) 32 32 (-6886) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106937x2_3 : Sum (page 106937) 64 8 3151 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106937x1_3 : Sum (page 106937) 32 40 (-3735) := join (a:=32) (n:=32) (m:=8) (z:=(-6886)) (w:=3151) p106937x1_2 p106937x2_3
private theorem p106937x0_3 : Sum (page 106937) 0 72 4861 := join (a:=0) (n:=32) (m:=40) (z:=8596) (w:=(-3735)) p106937x0_1 p106937x1_3
private theorem r106937 : Mixed 106937 106938 := rect_one (certify (K:=126) (blocks:=72) (s:=(-324)) (t:=4861) (by decide +kernel) s106937x0_1 p106937x0_3 (by decide +kernel))
private theorem g106937 : Mixed 106938 106949 := from_sparse (skip_interval (n:=11) (w:=0x10360202901ca02018100e02) (by decide +kernel))
private theorem s106949x0_1 : Sum (candidate 106949) 1 126 (-292) := checked (by decide +kernel)
private theorem p106949x0_1 : Sum (page 106949) 0 32 8568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106949x1_2 : Sum (page 106949) 32 32 (-6889) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106949x2_3 : Sum (page 106949) 64 8 3150 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106949x1_3 : Sum (page 106949) 32 40 (-3739) := join (a:=32) (n:=32) (m:=8) (z:=(-6889)) (w:=3150) p106949x1_2 p106949x2_3
private theorem p106949x0_3 : Sum (page 106949) 0 72 4829 := join (a:=0) (n:=32) (m:=40) (z:=8568) (w:=(-3739)) p106949x0_1 p106949x1_3
private theorem r106949 : Mixed 106949 106950 := rect_one (certify (K:=126) (blocks:=72) (s:=(-292)) (t:=4829) (by decide +kernel) s106949x0_1 p106949x0_3 (by decide +kernel))
private theorem g106949 : Mixed 106950 106957 := from_sparse (skip_interval (n:=7) (w:=0x100a02018201a02) (by decide +kernel))
private theorem s106957x0_1 : Sum (candidate 106957) 1 126 (-326) := checked (by decide +kernel)
private theorem p106957x0_1 : Sum (page 106957) 0 32 8593 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106957x1_2 : Sum (page 106957) 32 32 (-6886) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106957x2_3 : Sum (page 106957) 64 8 3156 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106957x1_3 : Sum (page 106957) 32 40 (-3730) := join (a:=32) (n:=32) (m:=8) (z:=(-6886)) (w:=3156) p106957x1_2 p106957x2_3
private theorem p106957x0_3 : Sum (page 106957) 0 72 4863 := join (a:=0) (n:=32) (m:=40) (z:=8593) (w:=(-3730)) p106957x0_1 p106957x1_3
private theorem r106957 : Mixed 106957 106958 := rect_one (certify (K:=126) (blocks:=72) (s:=(-326)) (t:=4863) (by decide +kernel) s106957x0_1 p106957x0_3 (by decide +kernel))
private theorem g106957 : Mixed 106958 106961 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s106961x0_1 : Sum (candidate 106961) 1 126 (-311) := checked (by decide +kernel)
private theorem p106961x0_1 : Sum (page 106961) 0 32 8581 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106961x1_2 : Sum (page 106961) 32 32 (-6901) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106961x2_3 : Sum (page 106961) 64 8 3168 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106961x1_3 : Sum (page 106961) 32 40 (-3733) := join (a:=32) (n:=32) (m:=8) (z:=(-6901)) (w:=3168) p106961x1_2 p106961x2_3
private theorem p106961x0_3 : Sum (page 106961) 0 72 4848 := join (a:=0) (n:=32) (m:=40) (z:=8581) (w:=(-3733)) p106961x0_1 p106961x1_3
private theorem r106961 : Mixed 106961 106962 := rect_one (certify (K:=126) (blocks:=72) (s:=(-311)) (t:=4848) (by decide +kernel) s106961x0_1 p106961x0_3 (by decide +kernel))
private theorem g106961 : Mixed 106962 106963 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s106963x0_1 : Sum (candidate 106963) 1 126 (-308) := checked (by decide +kernel)
private theorem p106963x0_1 : Sum (page 106963) 0 32 8591 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106963x1_2 : Sum (page 106963) 32 32 (-6911) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106963x2_3 : Sum (page 106963) 64 8 3165 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106963x1_3 : Sum (page 106963) 32 40 (-3746) := join (a:=32) (n:=32) (m:=8) (z:=(-6911)) (w:=3165) p106963x1_2 p106963x2_3
private theorem p106963x0_3 : Sum (page 106963) 0 72 4845 := join (a:=0) (n:=32) (m:=40) (z:=8591) (w:=(-3746)) p106963x0_1 p106963x1_3
private theorem r106963 : Mixed 106963 106964 := rect_one (certify (K:=126) (blocks:=72) (s:=(-308)) (t:=4845) (by decide +kernel) s106963x0_1 p106963x0_3 (by decide +kernel))
private theorem g106963 : Mixed 106964 106979 := from_sparse (skip_interval (n:=15) (w:=0x806200c8082e04018085208188081204) (by decide +kernel))
private theorem s106979x0_1 : Sum (candidate 106979) 1 126 (-338) := checked (by decide +kernel)
private theorem p106979x0_1 : Sum (page 106979) 0 32 8596 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106979x1_2 : Sum (page 106979) 32 32 (-6905) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106979x2_3 : Sum (page 106979) 64 8 3184 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106979x1_3 : Sum (page 106979) 32 40 (-3721) := join (a:=32) (n:=32) (m:=8) (z:=(-6905)) (w:=3184) p106979x1_2 p106979x2_3
private theorem p106979x0_3 : Sum (page 106979) 0 72 4875 := join (a:=0) (n:=32) (m:=40) (z:=8596) (w:=(-3721)) p106979x0_1 p106979x1_3
private theorem r106979 : Mixed 106979 106980 := rect_one (certify (K:=126) (blocks:=72) (s:=(-338)) (t:=4875) (by decide +kernel) s106979x0_1 p106979x0_3 (by decide +kernel))
private theorem g106979 : Mixed 106980 106993 := from_sparse (skip_interval (n:=13) (w:=0x10308080604298080a08048080e04) (by decide +kernel))
private theorem s106993x0_1 : Sum (candidate 106993) 1 126 (-328) := checked (by decide +kernel)
private theorem p106993x0_1 : Sum (page 106993) 0 32 8575 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106993x1_2 : Sum (page 106993) 32 32 (-6893) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106993x2_3 : Sum (page 106993) 64 8 3183 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106993x1_3 : Sum (page 106993) 32 40 (-3710) := join (a:=32) (n:=32) (m:=8) (z:=(-6893)) (w:=3183) p106993x1_2 p106993x2_3
private theorem p106993x0_3 : Sum (page 106993) 0 72 4865 := join (a:=0) (n:=32) (m:=40) (z:=8575) (w:=(-3710)) p106993x0_1 p106993x1_3
private theorem r106993 : Mixed 106993 106994 := rect_one (certify (K:=126) (blocks:=72) (s:=(-328)) (t:=4865) (by decide +kernel) s106993x0_1 p106993x0_3 (by decide +kernel))
private theorem g106993 : Mixed 106994 107021 := from_sparse (skip_interval (n:=27) (w:=0x101202338200a0201810e20203b440602028101a02288208602058100602) (by decide +kernel))
private theorem s107021x0_1 : Sum (candidate 107021) 1 126 (-288) := checked (by decide +kernel)
private theorem p107021x0_1 : Sum (page 107021) 0 32 8566 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107021x1_2 : Sum (page 107021) 32 32 (-6923) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107021x2_3 : Sum (page 107021) 64 8 3182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107021x1_3 : Sum (page 107021) 32 40 (-3741) := join (a:=32) (n:=32) (m:=8) (z:=(-6923)) (w:=3182) p107021x1_2 p107021x2_3
private theorem p107021x0_3 : Sum (page 107021) 0 72 4825 := join (a:=0) (n:=32) (m:=40) (z:=8566) (w:=(-3741)) p107021x0_1 p107021x1_3
private theorem r107021 : Mixed 107021 107022 := rect_one (certify (K:=126) (blocks:=72) (s:=(-288)) (t:=4825) (by decide +kernel) s107021x0_1 p107021x0_3 (by decide +kernel))
private theorem g107021 : Mixed 107022 107033 := from_sparse (skip_interval (n:=11) (w:=0x200602068102602018400e02) (by decide +kernel))
private theorem s107033x0_1 : Sum (candidate 107033) 1 126 (-299) := checked (by decide +kernel)
private theorem p107033x0_1 : Sum (page 107033) 0 32 8578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107033x1_2 : Sum (page 107033) 32 32 (-6917) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107033x2_3 : Sum (page 107033) 64 8 3175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107033x1_3 : Sum (page 107033) 32 40 (-3742) := join (a:=32) (n:=32) (m:=8) (z:=(-6917)) (w:=3175) p107033x1_2 p107033x2_3
private theorem p107033x0_3 : Sum (page 107033) 0 72 4836 := join (a:=0) (n:=32) (m:=40) (z:=8578) (w:=(-3742)) p107033x0_1 p107033x1_3
private theorem r107033 : Mixed 107033 107034 := rect_one (certify (K:=126) (blocks:=72) (s:=(-299)) (t:=4836) (by decide +kernel) s107033x0_1 p107033x0_3 (by decide +kernel))
private theorem g107033 : Mixed 107034 107053 := from_sparse (skip_interval (n:=19) (w:=0x100e02018214e02028100602058803a02048100a02) (by decide +kernel))
private theorem s107053x0_1 : Sum (candidate 107053) 1 126 (-303) := checked (by decide +kernel)
private theorem p107053x0_1 : Sum (page 107053) 0 32 8595 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107053x1_2 : Sum (page 107053) 32 32 (-6944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107053x2_3 : Sum (page 107053) 64 8 3189 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107053x1_3 : Sum (page 107053) 32 40 (-3755) := join (a:=32) (n:=32) (m:=8) (z:=(-6944)) (w:=3189) p107053x1_2 p107053x2_3
private theorem p107053x0_3 : Sum (page 107053) 0 72 4840 := join (a:=0) (n:=32) (m:=40) (z:=8595) (w:=(-3755)) p107053x0_1 p107053x1_3
private theorem r107053 : Mixed 107053 107054 := rect_one (certify (K:=126) (blocks:=72) (s:=(-303)) (t:=4840) (by decide +kernel) s107053x0_1 p107053x0_3 (by decide +kernel))
private theorem g107053 : Mixed 107054 107057 := from_sparse (skip_interval (n:=3) (w:=0x403602) (by decide +kernel))
private theorem s107057x0_1 : Sum (candidate 107057) 1 126 (-298) := checked (by decide +kernel)
private theorem p107057x0_1 : Sum (page 107057) 0 32 8593 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107057x1_2 : Sum (page 107057) 32 32 (-6955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107057x2_3 : Sum (page 107057) 64 8 3197 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107057x1_3 : Sum (page 107057) 32 40 (-3758) := join (a:=32) (n:=32) (m:=8) (z:=(-6955)) (w:=3197) p107057x1_2 p107057x2_3
private theorem p107057x0_3 : Sum (page 107057) 0 72 4835 := join (a:=0) (n:=32) (m:=40) (z:=8593) (w:=(-3758)) p107057x0_1 p107057x1_3
private theorem r107057 : Mixed 107057 107058 := rect_one (certify (K:=126) (blocks:=72) (s:=(-298)) (t:=4835) (by decide +kernel) s107057x0_1 p107057x0_3 (by decide +kernel))
private theorem g107057 : Mixed 107058 107069 := from_sparse (skip_interval (n:=11) (w:=0x100602028201602018112e02) (by decide +kernel))
private theorem s107069x0_1 : Sum (candidate 107069) 1 126 (-327) := checked (by decide +kernel)
private theorem p107069x0_1 : Sum (page 107069) 0 32 8632 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107069x1_2 : Sum (page 107069) 32 32 (-6952) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107069x2_3 : Sum (page 107069) 64 8 3184 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107069x1_3 : Sum (page 107069) 32 40 (-3768) := join (a:=32) (n:=32) (m:=8) (z:=(-6952)) (w:=3184) p107069x1_2 p107069x2_3
private theorem p107069x0_3 : Sum (page 107069) 0 72 4864 := join (a:=0) (n:=32) (m:=40) (z:=8632) (w:=(-3768)) p107069x0_1 p107069x1_3
private theorem r107069 : Mixed 107069 107070 := rect_one (certify (K:=126) (blocks:=72) (s:=(-327)) (t:=4864) (by decide +kernel) s107069x0_1 p107069x0_3 (by decide +kernel))
private theorem g107069 : Mixed 107070 107071 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s107071x0_1 : Sum (candidate 107071) 1 126 (-326) := checked (by decide +kernel)
private theorem p107071x0_1 : Sum (page 107071) 0 32 8624 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107071x1_2 : Sum (page 107071) 32 32 (-6946) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107071x2_3 : Sum (page 107071) 64 8 3185 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107071x1_3 : Sum (page 107071) 32 40 (-3761) := join (a:=32) (n:=32) (m:=8) (z:=(-6946)) (w:=3185) p107071x1_2 p107071x2_3
private theorem p107071x0_3 : Sum (page 107071) 0 72 4863 := join (a:=0) (n:=32) (m:=40) (z:=8624) (w:=(-3761)) p107071x0_1 p107071x1_3
private theorem r107071 : Mixed 107071 107072 := rect_one (certify (K:=126) (blocks:=72) (s:=(-326)) (t:=4863) (by decide +kernel) s107071x0_1 p107071x0_3 (by decide +kernel))
private theorem g107071 : Mixed 107072 107077 := from_sparse (skip_interval (n:=5) (w:=0x40c8081240) (by decide +kernel))
private theorem s107077x0_1 : Sum (candidate 107077) 1 126 (-337) := checked (by decide +kernel)
private theorem p107077x0_1 : Sum (page 107077) 0 32 8629 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107077x1_2 : Sum (page 107077) 32 32 (-6943) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107077x2_3 : Sum (page 107077) 64 8 3188 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107077x1_3 : Sum (page 107077) 32 40 (-3755) := join (a:=32) (n:=32) (m:=8) (z:=(-6943)) (w:=3188) p107077x1_2 p107077x2_3
private theorem p107077x0_3 : Sum (page 107077) 0 72 4874 := join (a:=0) (n:=32) (m:=40) (z:=8629) (w:=(-3755)) p107077x0_1 p107077x1_3
private theorem r107077 : Mixed 107077 107078 := rect_one (certify (K:=126) (blocks:=72) (s:=(-337)) (t:=4874) (by decide +kernel) s107077x0_1 p107077x0_3 (by decide +kernel))
private theorem g107077 : Mixed 107078 107089 := from_sparse (skip_interval (n:=11) (w:=0x415a02018102202068200602) (by decide +kernel))
private theorem s107089x0_1 : Sum (candidate 107089) 1 126 (-325) := checked (by decide +kernel)
private theorem p107089x0_1 : Sum (page 107089) 0 32 8627 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107089x1_2 : Sum (page 107089) 32 32 (-6956) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107089x2_3 : Sum (page 107089) 64 8 3191 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107089x1_3 : Sum (page 107089) 32 40 (-3765) := join (a:=32) (n:=32) (m:=8) (z:=(-6956)) (w:=3191) p107089x1_2 p107089x2_3
private theorem p107089x0_3 : Sum (page 107089) 0 72 4862 := join (a:=0) (n:=32) (m:=40) (z:=8627) (w:=(-3765)) p107089x0_1 p107089x1_3
private theorem r107089 : Mixed 107089 107090 := rect_one (certify (K:=126) (blocks:=72) (s:=(-325)) (t:=4862) (by decide +kernel) s107089x0_1 p107089x0_3 (by decide +kernel))
private theorem g107089 : Mixed 107090 107099 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02038101202) (by decide +kernel))
private theorem s107099x0_1 : Sum (candidate 107099) 1 126 (-299) := checked (by decide +kernel)
private theorem p107099x0_1 : Sum (page 107099) 0 32 8601 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107099x1_2 : Sum (page 107099) 32 32 (-6958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107099x2_3 : Sum (page 107099) 64 8 3193 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107099x1_3 : Sum (page 107099) 32 40 (-3765) := join (a:=32) (n:=32) (m:=8) (z:=(-6958)) (w:=3193) p107099x1_2 p107099x2_3
private theorem p107099x0_3 : Sum (page 107099) 0 72 4836 := join (a:=0) (n:=32) (m:=40) (z:=8601) (w:=(-3765)) p107099x0_1 p107099x1_3
private theorem r107099 : Mixed 107099 107100 := rect_one (certify (K:=126) (blocks:=72) (s:=(-299)) (t:=4836) (by decide +kernel) s107099x0_1 p107099x0_3 (by decide +kernel))
private theorem g107099 : Mixed 107100 107101 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s107101x0_1 : Sum (candidate 107101) 1 126 (-280) := checked (by decide +kernel)
private theorem p107101x0_1 : Sum (page 107101) 0 32 8594 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107101x1_2 : Sum (page 107101) 32 32 (-6967) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107101x2_3 : Sum (page 107101) 64 8 3190 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107101x1_3 : Sum (page 107101) 32 40 (-3777) := join (a:=32) (n:=32) (m:=8) (z:=(-6967)) (w:=3190) p107101x1_2 p107101x2_3
private theorem p107101x0_3 : Sum (page 107101) 0 72 4817 := join (a:=0) (n:=32) (m:=40) (z:=8594) (w:=(-3777)) p107101x0_1 p107101x1_3
private theorem r107101 : Mixed 107101 107102 := rect_one (certify (K:=126) (blocks:=72) (s:=(-280)) (t:=4817) (by decide +kernel) s107101x0_1 p107101x0_3 (by decide +kernel))
private theorem g107101 : Mixed 107102 107119 := from_sparse (skip_interval (n:=17) (w:=0x2088100602158202e020d8100e02028800602) (by decide +kernel))
private theorem s107119x0_1 : Sum (candidate 107119) 1 126 (-292) := checked (by decide +kernel)
private theorem p107119x0_1 : Sum (page 107119) 0 32 8653 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107119x1_2 : Sum (page 107119) 32 32 (-7007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107119x2_3 : Sum (page 107119) 64 8 3183 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107119x1_3 : Sum (page 107119) 32 40 (-3824) := join (a:=32) (n:=32) (m:=8) (z:=(-7007)) (w:=3183) p107119x1_2 p107119x2_3
private theorem p107119x0_3 : Sum (page 107119) 0 72 4829 := join (a:=0) (n:=32) (m:=40) (z:=8653) (w:=(-3824)) p107119x0_1 p107119x1_3
private theorem r107119 : Mixed 107119 107120 := rect_one (certify (K:=126) (blocks:=72) (s:=(-292)) (t:=4829) (by decide +kernel) s107119x0_1 p107119x0_3 (by decide +kernel))
private theorem g107119 : Mixed 107120 107123 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s107123x0_1 : Sum (candidate 107123) 1 126 (-307) := checked (by decide +kernel)
private theorem p107123x0_1 : Sum (page 107123) 0 32 8656 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107123x1_2 : Sum (page 107123) 32 32 (-7004) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107123x2_3 : Sum (page 107123) 64 8 3192 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p107123x1_3 : Sum (page 107123) 32 40 (-3812) := join (a:=32) (n:=32) (m:=8) (z:=(-7004)) (w:=3192) p107123x1_2 p107123x2_3
private theorem p107123x0_3 : Sum (page 107123) 0 72 4844 := join (a:=0) (n:=32) (m:=40) (z:=8656) (w:=(-3812)) p107123x0_1 p107123x1_3
private theorem r107123 : Mixed 107123 107124 := rect_one (certify (K:=126) (blocks:=72) (s:=(-307)) (t:=4844) (by decide +kernel) s107123x0_1 p107123x0_3 (by decide +kernel))
private theorem g107123 : Mixed 107124 107137 := from_sparse (skip_interval (n:=13) (w:=0x800280806044a808160804808fa04) (by decide +kernel))
private theorem h0_1 : Mixed 106657 106658 := r106657
private theorem h1_2 : Mixed 106658 106661 := g106657
private theorem h2_3 : Mixed 106661 106662 := r106661
private theorem h1_3 : Mixed 106658 106662 := mixed_join (b:=106661) h1_2 h2_3
private theorem h0_3 : Mixed 106657 106662 := mixed_join (b:=106658) h0_1 h1_3
private theorem h3_4 : Mixed 106662 106663 := g106661
private theorem h4_5 : Mixed 106663 106664 := r106663
private theorem h5_6 : Mixed 106664 106669 := g106663
private theorem h4_6 : Mixed 106663 106669 := mixed_join (b:=106664) h4_5 h5_6
private theorem h3_6 : Mixed 106662 106669 := mixed_join (b:=106663) h3_4 h4_6
private theorem h0_6 : Mixed 106657 106669 := mixed_join (b:=106662) h0_3 h3_6
private theorem h6_7 : Mixed 106669 106670 := r106669
private theorem h7_8 : Mixed 106670 106681 := g106669
private theorem h8_9 : Mixed 106681 106682 := r106681
private theorem h7_9 : Mixed 106670 106682 := mixed_join (b:=106681) h7_8 h8_9
private theorem h6_9 : Mixed 106669 106682 := mixed_join (b:=106670) h6_7 h7_9
private theorem h9_10 : Mixed 106682 106693 := g106681
private theorem h10_11 : Mixed 106693 106694 := r106693
private theorem h11_12 : Mixed 106694 106699 := g106693
private theorem h10_12 : Mixed 106693 106699 := mixed_join (b:=106694) h10_11 h11_12
private theorem h9_12 : Mixed 106682 106699 := mixed_join (b:=106693) h9_10 h10_12
private theorem h6_12 : Mixed 106669 106699 := mixed_join (b:=106682) h6_9 h9_12
private theorem h0_12 : Mixed 106657 106699 := mixed_join (b:=106669) h0_6 h6_12
private theorem h12_13 : Mixed 106699 106700 := r106699
private theorem h13_14 : Mixed 106700 106703 := g106699
private theorem h14_15 : Mixed 106703 106704 := r106703
private theorem h13_15 : Mixed 106700 106704 := mixed_join (b:=106703) h13_14 h14_15
private theorem h12_15 : Mixed 106699 106704 := mixed_join (b:=106700) h12_13 h13_15
private theorem h15_16 : Mixed 106704 106721 := g106703
private theorem h16_17 : Mixed 106721 106722 := r106721
private theorem h17_18 : Mixed 106722 106727 := g106721
private theorem h16_18 : Mixed 106721 106727 := mixed_join (b:=106722) h16_17 h17_18
private theorem h15_18 : Mixed 106704 106727 := mixed_join (b:=106721) h15_16 h16_18
private theorem h12_18 : Mixed 106699 106727 := mixed_join (b:=106704) h12_15 h15_18
private theorem h18_19 : Mixed 106727 106728 := r106727
private theorem h19_20 : Mixed 106728 106739 := g106727
private theorem h20_21 : Mixed 106739 106740 := r106739
private theorem h19_21 : Mixed 106728 106740 := mixed_join (b:=106739) h19_20 h20_21
private theorem h18_21 : Mixed 106727 106740 := mixed_join (b:=106728) h18_19 h19_21
private theorem h21_22 : Mixed 106740 106747 := g106739
private theorem h22_23 : Mixed 106747 106748 := r106747
private theorem h23_24 : Mixed 106748 106751 := g106747
private theorem h22_24 : Mixed 106747 106751 := mixed_join (b:=106748) h22_23 h23_24
private theorem h21_24 : Mixed 106740 106751 := mixed_join (b:=106747) h21_22 h22_24
private theorem h18_24 : Mixed 106727 106751 := mixed_join (b:=106740) h18_21 h21_24
private theorem h12_24 : Mixed 106699 106751 := mixed_join (b:=106727) h12_18 h18_24
private theorem h0_24 : Mixed 106657 106751 := mixed_join (b:=106699) h0_12 h12_24
private theorem h24_25 : Mixed 106751 106752 := r106751
private theorem h25_26 : Mixed 106752 106753 := g106751
private theorem h26_27 : Mixed 106753 106754 := r106753
private theorem h25_27 : Mixed 106752 106754 := mixed_join (b:=106753) h25_26 h26_27
private theorem h24_27 : Mixed 106751 106754 := mixed_join (b:=106752) h24_25 h25_27
private theorem h27_28 : Mixed 106754 106759 := g106753
private theorem h28_29 : Mixed 106759 106760 := r106759
private theorem h29_30 : Mixed 106760 106781 := g106759
private theorem h28_30 : Mixed 106759 106781 := mixed_join (b:=106760) h28_29 h29_30
private theorem h27_30 : Mixed 106754 106781 := mixed_join (b:=106759) h27_28 h28_30
private theorem h24_30 : Mixed 106751 106781 := mixed_join (b:=106754) h24_27 h27_30
private theorem h30_31 : Mixed 106781 106782 := r106781
private theorem h31_32 : Mixed 106782 106783 := g106781
private theorem h32_33 : Mixed 106783 106784 := r106783
private theorem h31_33 : Mixed 106782 106784 := mixed_join (b:=106783) h31_32 h32_33
private theorem h30_33 : Mixed 106781 106784 := mixed_join (b:=106782) h30_31 h31_33
private theorem h33_34 : Mixed 106784 106787 := g106783
private theorem h34_35 : Mixed 106787 106788 := r106787
private theorem h35_36 : Mixed 106788 106801 := g106787
private theorem h34_36 : Mixed 106787 106801 := mixed_join (b:=106788) h34_35 h35_36
private theorem h33_36 : Mixed 106784 106801 := mixed_join (b:=106787) h33_34 h34_36
private theorem h30_36 : Mixed 106781 106801 := mixed_join (b:=106784) h30_33 h33_36
private theorem h24_36 : Mixed 106751 106801 := mixed_join (b:=106781) h24_30 h30_36
private theorem h36_37 : Mixed 106801 106802 := r106801
private theorem h37_38 : Mixed 106802 106823 := g106801
private theorem h38_39 : Mixed 106823 106824 := r106823
private theorem h37_39 : Mixed 106802 106824 := mixed_join (b:=106823) h37_38 h38_39
private theorem h36_39 : Mixed 106801 106824 := mixed_join (b:=106802) h36_37 h37_39
private theorem h39_40 : Mixed 106824 106853 := g106823
private theorem h40_41 : Mixed 106853 106854 := r106853
private theorem h41_42 : Mixed 106854 106859 := g106853
private theorem h40_42 : Mixed 106853 106859 := mixed_join (b:=106854) h40_41 h41_42
private theorem h39_42 : Mixed 106824 106859 := mixed_join (b:=106853) h39_40 h40_42
private theorem h36_42 : Mixed 106801 106859 := mixed_join (b:=106824) h36_39 h39_42
private theorem h42_43 : Mixed 106859 106860 := r106859
private theorem h43_44 : Mixed 106860 106861 := g106859
private theorem h44_45 : Mixed 106861 106862 := r106861
private theorem h43_45 : Mixed 106860 106862 := mixed_join (b:=106861) h43_44 h44_45
private theorem h42_45 : Mixed 106859 106862 := mixed_join (b:=106860) h42_43 h43_45
private theorem h45_46 : Mixed 106862 106867 := g106861
private theorem h46_47 : Mixed 106867 106868 := r106867
private theorem h47_48 : Mixed 106868 106871 := g106867
private theorem h46_48 : Mixed 106867 106871 := mixed_join (b:=106868) h46_47 h47_48
private theorem h45_48 : Mixed 106862 106871 := mixed_join (b:=106867) h45_46 h46_48
private theorem h42_48 : Mixed 106859 106871 := mixed_join (b:=106862) h42_45 h45_48
private theorem h36_48 : Mixed 106801 106871 := mixed_join (b:=106859) h36_42 h42_48
private theorem h24_48 : Mixed 106751 106871 := mixed_join (b:=106801) h24_36 h36_48
private theorem h0_48 : Mixed 106657 106871 := mixed_join (b:=106751) h0_24 h24_48
private theorem h48_49 : Mixed 106871 106872 := r106871
private theorem h49_50 : Mixed 106872 106877 := g106871
private theorem h50_51 : Mixed 106877 106878 := r106877
private theorem h49_51 : Mixed 106872 106878 := mixed_join (b:=106877) h49_50 h50_51
private theorem h48_51 : Mixed 106871 106878 := mixed_join (b:=106872) h48_49 h49_51
private theorem h51_52 : Mixed 106878 106903 := g106877
private theorem h52_53 : Mixed 106903 106904 := r106903
private theorem h53_54 : Mixed 106904 106907 := g106903
private theorem h52_54 : Mixed 106903 106907 := mixed_join (b:=106904) h52_53 h53_54
private theorem h51_54 : Mixed 106878 106907 := mixed_join (b:=106903) h51_52 h52_54
private theorem h48_54 : Mixed 106871 106907 := mixed_join (b:=106878) h48_51 h51_54
private theorem h54_55 : Mixed 106907 106908 := r106907
private theorem h55_56 : Mixed 106908 106921 := g106907
private theorem h56_57 : Mixed 106921 106922 := r106921
private theorem h55_57 : Mixed 106908 106922 := mixed_join (b:=106921) h55_56 h56_57
private theorem h54_57 : Mixed 106907 106922 := mixed_join (b:=106908) h54_55 h55_57
private theorem h57_58 : Mixed 106922 106937 := g106921
private theorem h58_59 : Mixed 106937 106938 := r106937
private theorem h59_60 : Mixed 106938 106949 := g106937
private theorem h58_60 : Mixed 106937 106949 := mixed_join (b:=106938) h58_59 h59_60
private theorem h57_60 : Mixed 106922 106949 := mixed_join (b:=106937) h57_58 h58_60
private theorem h54_60 : Mixed 106907 106949 := mixed_join (b:=106922) h54_57 h57_60
private theorem h48_60 : Mixed 106871 106949 := mixed_join (b:=106907) h48_54 h54_60
private theorem h60_61 : Mixed 106949 106950 := r106949
private theorem h61_62 : Mixed 106950 106957 := g106949
private theorem h62_63 : Mixed 106957 106958 := r106957
private theorem h61_63 : Mixed 106950 106958 := mixed_join (b:=106957) h61_62 h62_63
private theorem h60_63 : Mixed 106949 106958 := mixed_join (b:=106950) h60_61 h61_63
private theorem h63_64 : Mixed 106958 106961 := g106957
private theorem h64_65 : Mixed 106961 106962 := r106961
private theorem h65_66 : Mixed 106962 106963 := g106961
private theorem h64_66 : Mixed 106961 106963 := mixed_join (b:=106962) h64_65 h65_66
private theorem h63_66 : Mixed 106958 106963 := mixed_join (b:=106961) h63_64 h64_66
private theorem h60_66 : Mixed 106949 106963 := mixed_join (b:=106958) h60_63 h63_66
private theorem h66_67 : Mixed 106963 106964 := r106963
private theorem h67_68 : Mixed 106964 106979 := g106963
private theorem h68_69 : Mixed 106979 106980 := r106979
private theorem h67_69 : Mixed 106964 106980 := mixed_join (b:=106979) h67_68 h68_69
private theorem h66_69 : Mixed 106963 106980 := mixed_join (b:=106964) h66_67 h67_69
private theorem h69_70 : Mixed 106980 106993 := g106979
private theorem h70_71 : Mixed 106993 106994 := r106993
private theorem h71_72 : Mixed 106994 107021 := g106993
private theorem h70_72 : Mixed 106993 107021 := mixed_join (b:=106994) h70_71 h71_72
private theorem h69_72 : Mixed 106980 107021 := mixed_join (b:=106993) h69_70 h70_72
private theorem h66_72 : Mixed 106963 107021 := mixed_join (b:=106980) h66_69 h69_72
private theorem h60_72 : Mixed 106949 107021 := mixed_join (b:=106963) h60_66 h66_72
private theorem h48_72 : Mixed 106871 107021 := mixed_join (b:=106949) h48_60 h60_72
private theorem h72_73 : Mixed 107021 107022 := r107021
private theorem h73_74 : Mixed 107022 107033 := g107021
private theorem h74_75 : Mixed 107033 107034 := r107033
private theorem h73_75 : Mixed 107022 107034 := mixed_join (b:=107033) h73_74 h74_75
private theorem h72_75 : Mixed 107021 107034 := mixed_join (b:=107022) h72_73 h73_75
private theorem h75_76 : Mixed 107034 107053 := g107033
private theorem h76_77 : Mixed 107053 107054 := r107053
private theorem h77_78 : Mixed 107054 107057 := g107053
private theorem h76_78 : Mixed 107053 107057 := mixed_join (b:=107054) h76_77 h77_78
private theorem h75_78 : Mixed 107034 107057 := mixed_join (b:=107053) h75_76 h76_78
private theorem h72_78 : Mixed 107021 107057 := mixed_join (b:=107034) h72_75 h75_78
private theorem h78_79 : Mixed 107057 107058 := r107057
private theorem h79_80 : Mixed 107058 107069 := g107057
private theorem h80_81 : Mixed 107069 107070 := r107069
private theorem h79_81 : Mixed 107058 107070 := mixed_join (b:=107069) h79_80 h80_81
private theorem h78_81 : Mixed 107057 107070 := mixed_join (b:=107058) h78_79 h79_81
private theorem h81_82 : Mixed 107070 107071 := g107069
private theorem h82_83 : Mixed 107071 107072 := r107071
private theorem h83_84 : Mixed 107072 107077 := g107071
private theorem h82_84 : Mixed 107071 107077 := mixed_join (b:=107072) h82_83 h83_84
private theorem h81_84 : Mixed 107070 107077 := mixed_join (b:=107071) h81_82 h82_84
private theorem h78_84 : Mixed 107057 107077 := mixed_join (b:=107070) h78_81 h81_84
private theorem h72_84 : Mixed 107021 107077 := mixed_join (b:=107057) h72_78 h78_84
private theorem h84_85 : Mixed 107077 107078 := r107077
private theorem h85_86 : Mixed 107078 107089 := g107077
private theorem h86_87 : Mixed 107089 107090 := r107089
private theorem h85_87 : Mixed 107078 107090 := mixed_join (b:=107089) h85_86 h86_87
private theorem h84_87 : Mixed 107077 107090 := mixed_join (b:=107078) h84_85 h85_87
private theorem h87_88 : Mixed 107090 107099 := g107089
private theorem h88_89 : Mixed 107099 107100 := r107099
private theorem h89_90 : Mixed 107100 107101 := g107099
private theorem h88_90 : Mixed 107099 107101 := mixed_join (b:=107100) h88_89 h89_90
private theorem h87_90 : Mixed 107090 107101 := mixed_join (b:=107099) h87_88 h88_90
private theorem h84_90 : Mixed 107077 107101 := mixed_join (b:=107090) h84_87 h87_90
private theorem h90_91 : Mixed 107101 107102 := r107101
private theorem h91_92 : Mixed 107102 107119 := g107101
private theorem h92_93 : Mixed 107119 107120 := r107119
private theorem h91_93 : Mixed 107102 107120 := mixed_join (b:=107119) h91_92 h92_93
private theorem h90_93 : Mixed 107101 107120 := mixed_join (b:=107102) h90_91 h91_93
private theorem h93_94 : Mixed 107120 107123 := g107119
private theorem h94_95 : Mixed 107123 107124 := r107123
private theorem h95_96 : Mixed 107124 107137 := g107123
private theorem h94_96 : Mixed 107123 107137 := mixed_join (b:=107124) h94_95 h95_96
private theorem h93_96 : Mixed 107120 107137 := mixed_join (b:=107123) h93_94 h94_96
private theorem h90_96 : Mixed 107101 107137 := mixed_join (b:=107120) h90_93 h93_96
private theorem h84_96 : Mixed 107077 107137 := mixed_join (b:=107101) h84_90 h90_96
private theorem h72_96 : Mixed 107021 107137 := mixed_join (b:=107077) h72_84 h84_96
private theorem h48_96 : Mixed 106871 107137 := mixed_join (b:=107021) h48_72 h72_96
private theorem h0_96 : Mixed 106657 107137 := mixed_join (b:=106871) h0_48 h48_96
public theorem rows : Mixed 106657 107137 := h0_96
end ButheNumeric.Rect.RectGroup214
