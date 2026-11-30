module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup133
private theorem s62701x0_1 : Sum (candidate 62701) 1 165 (-309) := checked (by decide +kernel)
private theorem p62701x0_1 : Sum (page 62701) 0 32 14694 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62701x1_2 : Sum (page 62701) 32 32 (-11882) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62701x2_3 : Sum (page 62701) 64 30 (-21642) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62701x1_3 : Sum (page 62701) 32 62 (-33524) := join (a:=32) (n:=32) (m:=30) (z:=(-11882)) (w:=(-21642)) p62701x1_2 p62701x2_3
private theorem p62701x0_3 : Sum (page 62701) 0 94 (-18830) := join (a:=0) (n:=32) (m:=62) (z:=14694) (w:=(-33524)) p62701x0_1 p62701x1_3
private theorem r62701 : Mixed 62701 62702 := rect_one (certify (K:=165) (blocks:=94) (s:=(-309)) (t:=(-18830)) (by decide +kernel) s62701x0_1 p62701x0_3 (by decide +kernel))
private theorem g62701 : Mixed 62702 62723 := from_sparse (skip_interval (n:=21) (w:=0x20dbd426021d8100602038201602018109202028401202) (by decide +kernel))
private theorem s62723x0_1 : Sum (candidate 62723) 1 165 (-410) := checked (by decide +kernel)
private theorem p62723x0_1 : Sum (page 62723) 0 32 14689 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62723x1_2 : Sum (page 62723) 32 32 (-11820) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62723x2_3 : Sum (page 62723) 64 30 (-21598) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62723x1_3 : Sum (page 62723) 32 62 (-33418) := join (a:=32) (n:=32) (m:=30) (z:=(-11820)) (w:=(-21598)) p62723x1_2 p62723x2_3
private theorem p62723x0_3 : Sum (page 62723) 0 94 (-18729) := join (a:=0) (n:=32) (m:=62) (z:=14689) (w:=(-33418)) p62723x0_1 p62723x1_3
private theorem r62723 : Mixed 62723 62724 := rect_one (certify (K:=165) (blocks:=94) (s:=(-410)) (t:=(-18729)) (by decide +kernel) s62723x0_1 p62723x0_3 (by decide +kernel))
private theorem g62723 : Mixed 62724 62731 := from_sparse (skip_interval (n:=7) (w:=0x92a08018083204) (by decide +kernel))
private theorem s62731x0_1 : Sum (candidate 62731) 1 165 (-393) := checked (by decide +kernel)
private theorem p62731x0_1 : Sum (page 62731) 0 32 14661 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62731x1_2 : Sum (page 62731) 32 32 (-11831) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62731x2_3 : Sum (page 62731) 64 30 (-21576) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62731x1_3 : Sum (page 62731) 32 62 (-33407) := join (a:=32) (n:=32) (m:=30) (z:=(-11831)) (w:=(-21576)) p62731x1_2 p62731x2_3
private theorem p62731x0_3 : Sum (page 62731) 0 94 (-18746) := join (a:=0) (n:=32) (m:=62) (z:=14661) (w:=(-33407)) p62731x0_1 p62731x1_3
private theorem r62731 : Mixed 62731 62732 := rect_one (certify (K:=165) (blocks:=94) (s:=(-393)) (t:=(-18746)) (by decide +kernel) s62731x0_1 p62731x0_3 (by decide +kernel))
private theorem g62731 : Mixed 62732 62743 := from_sparse (skip_interval (n:=11) (w:=0x80e04048085610028080604) (by decide +kernel))
private theorem s62743x0_1 : Sum (candidate 62743) 1 165 (-322) := checked (by decide +kernel)
private theorem p62743x0_1 : Sum (page 62743) 0 32 14631 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62743x1_2 : Sum (page 62743) 32 32 (-11838) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62743x2_3 : Sum (page 62743) 64 30 (-21610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62743x1_3 : Sum (page 62743) 32 62 (-33448) := join (a:=32) (n:=32) (m:=30) (z:=(-11838)) (w:=(-21610)) p62743x1_2 p62743x2_3
private theorem p62743x0_3 : Sum (page 62743) 0 94 (-18817) := join (a:=0) (n:=32) (m:=62) (z:=14631) (w:=(-33448)) p62743x0_1 p62743x1_3
private theorem r62743 : Mixed 62743 62744 := rect_one (certify (K:=165) (blocks:=94) (s:=(-322)) (t:=(-18817)) (by decide +kernel) s62743x0_1 p62743x0_3 (by decide +kernel))
private theorem g62743 : Mixed 62744 62753 := from_sparse (skip_interval (n:=9) (w:=0x20018090604088080608) (by decide +kernel))
private theorem s62753x0_1 : Sum (candidate 62753) 1 165 (-345) := checked (by decide +kernel)
private theorem p62753x0_1 : Sum (page 62753) 0 32 14639 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62753x1_2 : Sum (page 62753) 32 32 (-11828) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62753x2_3 : Sum (page 62753) 64 30 (-21605) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62753x1_3 : Sum (page 62753) 32 62 (-33433) := join (a:=32) (n:=32) (m:=30) (z:=(-11828)) (w:=(-21605)) p62753x1_2 p62753x2_3
private theorem p62753x0_3 : Sum (page 62753) 0 94 (-18794) := join (a:=0) (n:=32) (m:=62) (z:=14639) (w:=(-33433)) p62753x0_1 p62753x1_3
private theorem r62753 : Mixed 62753 62754 := rect_one (certify (K:=165) (blocks:=94) (s:=(-345)) (t:=(-18794)) (by decide +kernel) s62753x0_1 p62753x0_3 (by decide +kernel))
private theorem g62753 : Mixed 62754 62761 := from_sparse (skip_interval (n:=7) (w:=0x20c202048100a02) (by decide +kernel))
private theorem s62761x0_1 : Sum (candidate 62761) 1 165 (-361) := checked (by decide +kernel)
private theorem p62761x0_1 : Sum (page 62761) 0 32 14632 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62761x1_2 : Sum (page 62761) 32 32 (-11838) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62761x2_3 : Sum (page 62761) 64 30 (-21572) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62761x1_3 : Sum (page 62761) 32 62 (-33410) := join (a:=32) (n:=32) (m:=30) (z:=(-11838)) (w:=(-21572)) p62761x1_2 p62761x2_3
private theorem p62761x0_3 : Sum (page 62761) 0 94 (-18778) := join (a:=0) (n:=32) (m:=62) (z:=14632) (w:=(-33410)) p62761x0_1 p62761x1_3
private theorem r62761 : Mixed 62761 62762 := rect_one (certify (K:=165) (blocks:=94) (s:=(-361)) (t:=(-18778)) (by decide +kernel) s62761x0_1 p62761x0_3 (by decide +kernel))
private theorem g62761 : Mixed 62762 62773 := from_sparse (skip_interval (n:=11) (w:=0x105202018402e02028100602) (by decide +kernel))
private theorem s62773x0_1 : Sum (candidate 62773) 1 165 (-419) := checked (by decide +kernel)
private theorem p62773x0_1 : Sum (page 62773) 0 32 14667 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62773x1_2 : Sum (page 62773) 32 32 (-11847) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62773x2_3 : Sum (page 62773) 64 30 (-21540) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62773x1_3 : Sum (page 62773) 32 62 (-33387) := join (a:=32) (n:=32) (m:=30) (z:=(-11847)) (w:=(-21540)) p62773x1_2 p62773x2_3
private theorem p62773x0_3 : Sum (page 62773) 0 94 (-18720) := join (a:=0) (n:=32) (m:=62) (z:=14667) (w:=(-33387)) p62773x0_1 p62773x1_3
private theorem r62773 : Mixed 62773 62774 := rect_one (certify (K:=165) (blocks:=94) (s:=(-419)) (t:=(-18720)) (by decide +kernel) s62773x0_1 p62773x0_3 (by decide +kernel))
private theorem g62773 : Mixed 62774 62791 := from_sparse (skip_interval (n:=17) (w:=0x2128100602029000e0201810860205820a202) (by decide +kernel))
private theorem s62791x0_1 : Sum (candidate 62791) 1 165 (-445) := checked (by decide +kernel)
private theorem p62791x0_1 : Sum (page 62791) 0 32 14685 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62791x1_2 : Sum (page 62791) 32 32 (-11800) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62791x2_3 : Sum (page 62791) 64 30 (-21579) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62791x1_3 : Sum (page 62791) 32 62 (-33379) := join (a:=32) (n:=32) (m:=30) (z:=(-11800)) (w:=(-21579)) p62791x1_2 p62791x2_3
private theorem p62791x0_3 : Sum (page 62791) 0 94 (-18694) := join (a:=0) (n:=32) (m:=62) (z:=14685) (w:=(-33379)) p62791x0_1 p62791x1_3
private theorem r62791 : Mixed 62791 62792 := rect_one (certify (K:=165) (blocks:=94) (s:=(-445)) (t:=(-18694)) (by decide +kernel) s62791x0_1 p62791x0_3 (by decide +kernel))
private theorem g62791 : Mixed 62792 62801 := from_sparse (skip_interval (n:=9) (w:=0x10018080e04028081208) (by decide +kernel))
private theorem s62801x0_1 : Sum (candidate 62801) 1 165 (-417) := checked (by decide +kernel)
private theorem p62801x0_1 : Sum (page 62801) 0 32 14675 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62801x1_2 : Sum (page 62801) 32 32 (-11816) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62801x2_3 : Sum (page 62801) 64 30 (-21581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62801x1_3 : Sum (page 62801) 32 62 (-33397) := join (a:=32) (n:=32) (m:=30) (z:=(-11816)) (w:=(-21581)) p62801x1_2 p62801x2_3
private theorem p62801x0_3 : Sum (page 62801) 0 94 (-18722) := join (a:=0) (n:=32) (m:=62) (z:=14675) (w:=(-33397)) p62801x0_1 p62801x1_3
private theorem r62801 : Mixed 62801 62802 := rect_one (certify (K:=165) (blocks:=94) (s:=(-417)) (t:=(-18722)) (by decide +kernel) s62801x0_1 p62801x0_3 (by decide +kernel))
private theorem g62801 : Mixed 62802 62819 := from_sparse (skip_interval (n:=17) (w:=0x2018800a020b8101202358216a02018101a02) (by decide +kernel))
private theorem s62819x0_1 : Sum (candidate 62819) 1 165 (-408) := checked (by decide +kernel)
private theorem p62819x0_1 : Sum (page 62819) 0 32 14635 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62819x1_2 : Sum (page 62819) 32 32 (-11801) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62819x2_3 : Sum (page 62819) 64 30 (-21565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62819x1_3 : Sum (page 62819) 32 62 (-33366) := join (a:=32) (n:=32) (m:=30) (z:=(-11801)) (w:=(-21565)) p62819x1_2 p62819x2_3
private theorem p62819x0_3 : Sum (page 62819) 0 94 (-18731) := join (a:=0) (n:=32) (m:=62) (z:=14635) (w:=(-33366)) p62819x0_1 p62819x1_3
private theorem r62819 : Mixed 62819 62820 := rect_one (certify (K:=165) (blocks:=94) (s:=(-408)) (t:=(-18731)) (by decide +kernel) s62819x0_1 p62819x0_3 (by decide +kernel))
private theorem g62819 : Mixed 62820 62827 := from_sparse (skip_interval (n:=7) (w:=0x83208018081604) (by decide +kernel))
private theorem s62827x0_1 : Sum (candidate 62827) 1 165 (-381) := checked (by decide +kernel)
private theorem p62827x0_1 : Sum (page 62827) 0 32 14639 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62827x1_2 : Sum (page 62827) 32 32 (-11809) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62827x2_3 : Sum (page 62827) 64 30 (-21588) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62827x1_3 : Sum (page 62827) 32 62 (-33397) := join (a:=32) (n:=32) (m:=30) (z:=(-11809)) (w:=(-21588)) p62827x1_2 p62827x2_3
private theorem p62827x0_3 : Sum (page 62827) 0 94 (-18758) := join (a:=0) (n:=32) (m:=62) (z:=14639) (w:=(-33397)) p62827x0_1 p62827x1_3
private theorem r62827 : Mixed 62827 62828 := rect_one (certify (K:=165) (blocks:=94) (s:=(-381)) (t:=(-18758)) (by decide +kernel) s62827x0_1 p62827x0_3 (by decide +kernel))
private theorem g62827 : Mixed 62828 62851 := from_sparse (skip_interval (n:=23) (w:=0x82280048080a04058080608038083e04018082610298083604) (by decide +kernel))
private theorem s62851x0_1 : Sum (candidate 62851) 1 165 (-390) := checked (by decide +kernel)
private theorem p62851x0_1 : Sum (page 62851) 0 32 14632 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62851x1_2 : Sum (page 62851) 32 32 (-11737) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62851x2_3 : Sum (page 62851) 64 30 (-21644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62851x1_3 : Sum (page 62851) 32 62 (-33381) := join (a:=32) (n:=32) (m:=30) (z:=(-11737)) (w:=(-21644)) p62851x1_2 p62851x2_3
private theorem p62851x0_3 : Sum (page 62851) 0 94 (-18749) := join (a:=0) (n:=32) (m:=62) (z:=14632) (w:=(-33381)) p62851x0_1 p62851x1_3
private theorem r62851 : Mixed 62851 62852 := rect_one (certify (K:=165) (blocks:=94) (s:=(-390)) (t:=(-18749)) (by decide +kernel) s62851x0_1 p62851x0_3 (by decide +kernel))
private theorem g62851 : Mixed 62852 62861 := from_sparse (skip_interval (n:=9) (w:=0x401809de08028080604) (by decide +kernel))
private theorem s62861x0_1 : Sum (candidate 62861) 1 165 (-430) := checked (by decide +kernel)
private theorem p62861x0_1 : Sum (page 62861) 0 32 14661 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62861x1_2 : Sum (page 62861) 32 32 (-11768) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62861x2_3 : Sum (page 62861) 64 30 (-21602) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62861x1_3 : Sum (page 62861) 32 62 (-33370) := join (a:=32) (n:=32) (m:=30) (z:=(-11768)) (w:=(-21602)) p62861x1_2 p62861x2_3
private theorem p62861x0_3 : Sum (page 62861) 0 94 (-18709) := join (a:=0) (n:=32) (m:=62) (z:=14661) (w:=(-33370)) p62861x0_1 p62861x1_3
private theorem r62861 : Mixed 62861 62862 := rect_one (certify (K:=165) (blocks:=94) (s:=(-430)) (t:=(-18709)) (by decide +kernel) s62861x0_1 p62861x0_3 (by decide +kernel))
private theorem g62861 : Mixed 62862 62869 := from_sparse (skip_interval (n:=7) (w:=0x106202048404a02) (by decide +kernel))
private theorem s62869x0_1 : Sum (candidate 62869) 1 165 (-407) := checked (by decide +kernel)
private theorem p62869x0_1 : Sum (page 62869) 0 32 14634 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62869x1_2 : Sum (page 62869) 32 32 (-11785) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62869x2_3 : Sum (page 62869) 64 30 (-21581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62869x1_3 : Sum (page 62869) 32 62 (-33366) := join (a:=32) (n:=32) (m:=30) (z:=(-11785)) (w:=(-21581)) p62869x1_2 p62869x2_3
private theorem p62869x0_3 : Sum (page 62869) 0 94 (-18732) := join (a:=0) (n:=32) (m:=62) (z:=14634) (w:=(-33366)) p62869x0_1 p62869x1_3
private theorem r62869 : Mixed 62869 62870 := rect_one (certify (K:=165) (blocks:=94) (s:=(-407)) (t:=(-18732)) (by decide +kernel) s62869x0_1 p62869x0_3 (by decide +kernel))
private theorem g62869 : Mixed 62870 62873 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s62873x0_1 : Sum (candidate 62873) 1 165 (-362) := checked (by decide +kernel)
private theorem p62873x0_1 : Sum (page 62873) 0 32 14606 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62873x1_2 : Sum (page 62873) 32 32 (-11806) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62873x2_3 : Sum (page 62873) 64 30 (-21577) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62873x1_3 : Sum (page 62873) 32 62 (-33383) := join (a:=32) (n:=32) (m:=30) (z:=(-11806)) (w:=(-21577)) p62873x1_2 p62873x2_3
private theorem p62873x0_3 : Sum (page 62873) 0 94 (-18777) := join (a:=0) (n:=32) (m:=62) (z:=14606) (w:=(-33383)) p62873x0_1 p62873x1_3
private theorem r62873 : Mixed 62873 62874 := rect_one (certify (K:=165) (blocks:=94) (s:=(-362)) (t:=(-18777)) (by decide +kernel) s62873x0_1 p62873x0_3 (by decide +kernel))
private theorem g62873 : Mixed 62874 62897 := from_sparse (skip_interval (n:=23) (w:=0x400602368107a0201820160202810360203881c60201810fa02) (by decide +kernel))
private theorem s62897x0_1 : Sum (candidate 62897) 1 165 (-376) := checked (by decide +kernel)
private theorem p62897x0_1 : Sum (page 62897) 0 32 14656 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62897x1_2 : Sum (page 62897) 32 32 (-11825) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62897x2_3 : Sum (page 62897) 64 30 (-21594) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62897x1_3 : Sum (page 62897) 32 62 (-33419) := join (a:=32) (n:=32) (m:=30) (z:=(-11825)) (w:=(-21594)) p62897x1_2 p62897x2_3
private theorem p62897x0_3 : Sum (page 62897) 0 94 (-18763) := join (a:=0) (n:=32) (m:=62) (z:=14656) (w:=(-33419)) p62897x0_1 p62897x1_3
private theorem r62897 : Mixed 62897 62898 := rect_one (certify (K:=165) (blocks:=94) (s:=(-376)) (t:=(-18763)) (by decide +kernel) s62897x0_1 p62897x0_3 (by decide +kernel))
private theorem g62897 : Mixed 62898 62903 := from_sparse (skip_interval (n:=5) (w:=0x2048103e02) (by decide +kernel))
private theorem s62903x0_1 : Sum (candidate 62903) 1 165 (-398) := checked (by decide +kernel)
private theorem p62903x0_1 : Sum (page 62903) 0 32 14627 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62903x1_2 : Sum (page 62903) 32 32 (-11805) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62903x2_3 : Sum (page 62903) 64 30 (-21563) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62903x1_3 : Sum (page 62903) 32 62 (-33368) := join (a:=32) (n:=32) (m:=30) (z:=(-11805)) (w:=(-21563)) p62903x1_2 p62903x2_3
private theorem p62903x0_3 : Sum (page 62903) 0 94 (-18741) := join (a:=0) (n:=32) (m:=62) (z:=14627) (w:=(-33368)) p62903x0_1 p62903x1_3
private theorem r62903 : Mixed 62903 62904 := rect_one (certify (K:=165) (blocks:=94) (s:=(-398)) (t:=(-18741)) (by decide +kernel) s62903x0_1 p62903x0_3 (by decide +kernel))
private theorem g62903 : Mixed 62904 62921 := from_sparse (skip_interval (n:=17) (w:=0x80480822040280806401a8080e04018080a08) (by decide +kernel))
private theorem s62921x0_1 : Sum (candidate 62921) 1 165 (-429) := checked (by decide +kernel)
private theorem p62921x0_1 : Sum (page 62921) 0 32 14603 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62921x1_2 : Sum (page 62921) 32 32 (-11762) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62921x2_3 : Sum (page 62921) 64 30 (-21551) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62921x1_3 : Sum (page 62921) 32 62 (-33313) := join (a:=32) (n:=32) (m:=30) (z:=(-11762)) (w:=(-21551)) p62921x1_2 p62921x2_3
private theorem p62921x0_3 : Sum (page 62921) 0 94 (-18710) := join (a:=0) (n:=32) (m:=62) (z:=14603) (w:=(-33313)) p62921x0_1 p62921x1_3
private theorem r62921 : Mixed 62921 62922 := rect_one (certify (K:=165) (blocks:=94) (s:=(-429)) (t:=(-18710)) (by decide +kernel) s62921x0_1 p62921x0_3 (by decide +kernel))
private theorem g62921 : Mixed 62922 62927 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s62927x0_1 : Sum (candidate 62927) 1 165 (-416) := checked (by decide +kernel)
private theorem p62927x0_1 : Sum (page 62927) 0 32 14600 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62927x1_2 : Sum (page 62927) 32 32 (-11794) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62927x2_3 : Sum (page 62927) 64 30 (-21529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62927x1_3 : Sum (page 62927) 32 62 (-33323) := join (a:=32) (n:=32) (m:=30) (z:=(-11794)) (w:=(-21529)) p62927x1_2 p62927x2_3
private theorem p62927x0_3 : Sum (page 62927) 0 94 (-18723) := join (a:=0) (n:=32) (m:=62) (z:=14600) (w:=(-33323)) p62927x0_1 p62927x1_3
private theorem r62927 : Mixed 62927 62928 := rect_one (certify (K:=165) (blocks:=94) (s:=(-416)) (t:=(-18723)) (by decide +kernel) s62927x0_1 p62927x0_3 (by decide +kernel))
private theorem g62927 : Mixed 62928 62929 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s62929x0_1 : Sum (candidate 62929) 1 165 (-397) := checked (by decide +kernel)
private theorem p62929x0_1 : Sum (page 62929) 0 32 14602 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62929x1_2 : Sum (page 62929) 32 32 (-11810) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62929x2_3 : Sum (page 62929) 64 30 (-21534) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62929x1_3 : Sum (page 62929) 32 62 (-33344) := join (a:=32) (n:=32) (m:=30) (z:=(-11810)) (w:=(-21534)) p62929x1_2 p62929x2_3
private theorem p62929x0_3 : Sum (page 62929) 0 94 (-18742) := join (a:=0) (n:=32) (m:=62) (z:=14602) (w:=(-33344)) p62929x0_1 p62929x1_3
private theorem r62929 : Mixed 62929 62930 := rect_one (certify (K:=165) (blocks:=94) (s:=(-397)) (t:=(-18742)) (by decide +kernel) s62929x0_1 p62929x0_3 (by decide +kernel))
private theorem g62929 : Mixed 62930 62939 := from_sparse (skip_interval (n:=9) (w:=0x2798200a02068100602) (by decide +kernel))
private theorem s62939x0_1 : Sum (candidate 62939) 1 165 (-403) := checked (by decide +kernel)
private theorem p62939x0_1 : Sum (page 62939) 0 32 14636 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62939x1_2 : Sum (page 62939) 32 32 (-11848) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62939x2_3 : Sum (page 62939) 64 30 (-21524) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62939x1_3 : Sum (page 62939) 32 62 (-33372) := join (a:=32) (n:=32) (m:=30) (z:=(-11848)) (w:=(-21524)) p62939x1_2 p62939x2_3
private theorem p62939x0_3 : Sum (page 62939) 0 94 (-18736) := join (a:=0) (n:=32) (m:=62) (z:=14636) (w:=(-33372)) p62939x0_1 p62939x1_3
private theorem r62939 : Mixed 62939 62940 := rect_one (certify (K:=165) (blocks:=94) (s:=(-403)) (t:=(-18736)) (by decide +kernel) s62939x0_1 p62939x0_3 (by decide +kernel))
private theorem g62939 : Mixed 62940 62969 := from_sparse (skip_interval (n:=29) (w:=0x8018080a04278080610068093a04048081608038080604098080a2001808e204) (by decide +kernel))
private theorem s62969x0_1 : Sum (candidate 62969) 1 164 (-355) := checked (by decide +kernel)
private theorem p62969x0_1 : Sum (page 62969) 0 32 14644 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62969x1_2 : Sum (page 62969) 32 32 (-11809) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62969x2_3 : Sum (page 62969) 64 30 (-21503) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62969x1_3 : Sum (page 62969) 32 62 (-33312) := join (a:=32) (n:=32) (m:=30) (z:=(-11809)) (w:=(-21503)) p62969x1_2 p62969x2_3
private theorem p62969x0_3 : Sum (page 62969) 0 94 (-18668) := join (a:=0) (n:=32) (m:=62) (z:=14644) (w:=(-33312)) p62969x0_1 p62969x1_3
private theorem r62969 : Mixed 62969 62970 := rect_one (certify (K:=164) (blocks:=94) (s:=(-355)) (t:=(-18668)) (by decide +kernel) s62969x0_1 p62969x0_3 (by decide +kernel))
private theorem g62969 : Mixed 62970 62971 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s62971x0_1 : Sum (candidate 62971) 1 164 (-351) := checked (by decide +kernel)
private theorem p62971x0_1 : Sum (page 62971) 0 32 14659 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62971x1_2 : Sum (page 62971) 32 32 (-11818) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62971x2_3 : Sum (page 62971) 64 30 (-21513) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62971x1_3 : Sum (page 62971) 32 62 (-33331) := join (a:=32) (n:=32) (m:=30) (z:=(-11818)) (w:=(-21513)) p62971x1_2 p62971x2_3
private theorem p62971x0_3 : Sum (page 62971) 0 94 (-18672) := join (a:=0) (n:=32) (m:=62) (z:=14659) (w:=(-33331)) p62971x0_1 p62971x1_3
private theorem r62971 : Mixed 62971 62972 := rect_one (certify (K:=164) (blocks:=94) (s:=(-351)) (t:=(-18672)) (by decide +kernel) s62971x0_1 p62971x0_3 (by decide +kernel))
private theorem g62971 : Mixed 62972 62981 := from_sparse (skip_interval (n:=9) (w:=0x4018088e7b0c8081204) (by decide +kernel))
private theorem s62981x0_1 : Sum (candidate 62981) 1 164 (-349) := checked (by decide +kernel)
private theorem p62981x0_1 : Sum (page 62981) 0 32 14625 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62981x1_2 : Sum (page 62981) 32 32 (-11791) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62981x2_3 : Sum (page 62981) 64 30 (-21508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62981x1_3 : Sum (page 62981) 32 62 (-33299) := join (a:=32) (n:=32) (m:=30) (z:=(-11791)) (w:=(-21508)) p62981x1_2 p62981x2_3
private theorem p62981x0_3 : Sum (page 62981) 0 94 (-18674) := join (a:=0) (n:=32) (m:=62) (z:=14625) (w:=(-33299)) p62981x0_1 p62981x1_3
private theorem r62981 : Mixed 62981 62982 := rect_one (certify (K:=164) (blocks:=94) (s:=(-349)) (t:=(-18674)) (by decide +kernel) s62981x0_1 p62981x0_3 (by decide +kernel))
private theorem g62981 : Mixed 62982 62983 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s62983x0_1 : Sum (candidate 62983) 1 164 (-357) := checked (by decide +kernel)
private theorem p62983x0_1 : Sum (page 62983) 0 32 14625 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62983x1_2 : Sum (page 62983) 32 32 (-11771) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62983x2_3 : Sum (page 62983) 64 30 (-21520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62983x1_3 : Sum (page 62983) 32 62 (-33291) := join (a:=32) (n:=32) (m:=30) (z:=(-11771)) (w:=(-21520)) p62983x1_2 p62983x2_3
private theorem p62983x0_3 : Sum (page 62983) 0 94 (-18666) := join (a:=0) (n:=32) (m:=62) (z:=14625) (w:=(-33291)) p62983x0_1 p62983x1_3
private theorem r62983 : Mixed 62983 62984 := rect_one (certify (K:=164) (blocks:=94) (s:=(-357)) (t:=(-18666)) (by decide +kernel) s62983x0_1 p62983x0_3 (by decide +kernel))
private theorem g62983 : Mixed 62984 62987 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s62987x0_1 : Sum (candidate 62987) 1 164 (-342) := checked (by decide +kernel)
private theorem p62987x0_1 : Sum (page 62987) 0 32 14586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62987x1_2 : Sum (page 62987) 32 32 (-11736) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62987x2_3 : Sum (page 62987) 64 30 (-21531) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62987x1_3 : Sum (page 62987) 32 62 (-33267) := join (a:=32) (n:=32) (m:=30) (z:=(-11736)) (w:=(-21531)) p62987x1_2 p62987x2_3
private theorem p62987x0_3 : Sum (page 62987) 0 94 (-18681) := join (a:=0) (n:=32) (m:=62) (z:=14586) (w:=(-33267)) p62987x0_1 p62987x1_3
private theorem r62987 : Mixed 62987 62988 := rect_one (certify (K:=164) (blocks:=94) (s:=(-342)) (t:=(-18681)) (by decide +kernel) s62987x0_1 p62987x0_3 (by decide +kernel))
private theorem g62987 : Mixed 62988 62989 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s62989x0_1 : Sum (candidate 62989) 1 164 (-325) := checked (by decide +kernel)
private theorem p62989x0_1 : Sum (page 62989) 0 32 14583 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62989x1_2 : Sum (page 62989) 32 32 (-11732) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62989x2_3 : Sum (page 62989) 64 30 (-21549) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62989x1_3 : Sum (page 62989) 32 62 (-33281) := join (a:=32) (n:=32) (m:=30) (z:=(-11732)) (w:=(-21549)) p62989x1_2 p62989x2_3
private theorem p62989x0_3 : Sum (page 62989) 0 94 (-18698) := join (a:=0) (n:=32) (m:=62) (z:=14583) (w:=(-33281)) p62989x0_1 p62989x1_3
private theorem r62989 : Mixed 62989 62990 := rect_one (certify (K:=164) (blocks:=94) (s:=(-325)) (t:=(-18698)) (by decide +kernel) s62989x0_1 p62989x0_3 (by decide +kernel))
private theorem g62989 : Mixed 62990 63001 := from_sparse (skip_interval (n:=11) (w:=0x209202018100a02038403602) (by decide +kernel))
private theorem s63001x0_1 : Sum (candidate 63001) 1 164 (-334) := checked (by decide +kernel)
private theorem p63001x0_1 : Sum (page 63001) 0 32 14589 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63001x1_2 : Sum (page 63001) 32 32 (-11727) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63001x2_3 : Sum (page 63001) 64 30 (-21551) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63001x1_3 : Sum (page 63001) 32 62 (-33278) := join (a:=32) (n:=32) (m:=30) (z:=(-11727)) (w:=(-21551)) p63001x1_2 p63001x2_3
private theorem p63001x0_3 : Sum (page 63001) 0 94 (-18689) := join (a:=0) (n:=32) (m:=62) (z:=14589) (w:=(-33278)) p63001x0_1 p63001x1_3
private theorem r63001 : Mixed 63001 63002 := rect_one (certify (K:=164) (blocks:=94) (s:=(-334)) (t:=(-18689)) (by decide +kernel) s63001x0_1 p63001x0_3 (by decide +kernel))
private theorem g63001 : Mixed 63002 63029 := from_sparse (skip_interval (n:=27) (w:=0x1012020c84026020181016020e82006021e8101a02048800e02028100602) (by decide +kernel))
private theorem s63029x0_1 : Sum (candidate 63029) 1 164 (-423) := checked (by decide +kernel)
private theorem p63029x0_1 : Sum (page 63029) 0 32 14626 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63029x1_2 : Sum (page 63029) 32 32 (-11691) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63029x2_3 : Sum (page 63029) 64 30 (-21535) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63029x1_3 : Sum (page 63029) 32 62 (-33226) := join (a:=32) (n:=32) (m:=30) (z:=(-11691)) (w:=(-21535)) p63029x1_2 p63029x2_3
private theorem p63029x0_3 : Sum (page 63029) 0 94 (-18600) := join (a:=0) (n:=32) (m:=62) (z:=14626) (w:=(-33226)) p63029x0_1 p63029x1_3
private theorem r63029 : Mixed 63029 63030 := rect_one (certify (K:=164) (blocks:=94) (s:=(-423)) (t:=(-18600)) (by decide +kernel) s63029x0_1 p63029x0_3 (by decide +kernel))
private theorem g63029 : Mixed 63030 63031 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s63031x0_1 : Sum (candidate 63031) 1 164 (-408) := checked (by decide +kernel)
private theorem p63031x0_1 : Sum (page 63031) 0 32 14628 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63031x1_2 : Sum (page 63031) 32 32 (-11693) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63031x2_3 : Sum (page 63031) 64 30 (-21550) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63031x1_3 : Sum (page 63031) 32 62 (-33243) := join (a:=32) (n:=32) (m:=30) (z:=(-11693)) (w:=(-21550)) p63031x1_2 p63031x2_3
private theorem p63031x0_3 : Sum (page 63031) 0 94 (-18615) := join (a:=0) (n:=32) (m:=62) (z:=14628) (w:=(-33243)) p63031x0_1 p63031x1_3
private theorem r63031 : Mixed 63031 63032 := rect_one (certify (K:=164) (blocks:=94) (s:=(-408)) (t:=(-18615)) (by decide +kernel) s63031x0_1 p63031x0_3 (by decide +kernel))
private theorem g63031 : Mixed 63032 63059 := from_sparse (skip_interval (n:=27) (w:=0x80610028082204018080e082180836040b808f240018095204028080608) (by decide +kernel))
private theorem s63059x0_1 : Sum (candidate 63059) 1 164 (-396) := checked (by decide +kernel)
private theorem p63059x0_1 : Sum (page 63059) 0 32 14609 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63059x1_2 : Sum (page 63059) 32 32 (-11749) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63059x2_3 : Sum (page 63059) 64 30 (-21487) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63059x1_3 : Sum (page 63059) 32 62 (-33236) := join (a:=32) (n:=32) (m:=30) (z:=(-11749)) (w:=(-21487)) p63059x1_2 p63059x2_3
private theorem p63059x0_3 : Sum (page 63059) 0 94 (-18627) := join (a:=0) (n:=32) (m:=62) (z:=14609) (w:=(-33236)) p63059x0_1 p63059x1_3
private theorem r63059 : Mixed 63059 63060 := rect_one (certify (K:=164) (blocks:=94) (s:=(-396)) (t:=(-18627)) (by decide +kernel) s63059x0_1 p63059x0_3 (by decide +kernel))
private theorem g63059 : Mixed 63060 63067 := from_sparse (skip_interval (n:=7) (w:=0x80a08048082604) (by decide +kernel))
private theorem s63067x0_1 : Sum (candidate 63067) 1 164 (-398) := checked (by decide +kernel)
private theorem p63067x0_1 : Sum (page 63067) 0 32 14584 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63067x1_2 : Sum (page 63067) 32 32 (-11753) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63067x2_3 : Sum (page 63067) 64 30 (-21456) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63067x1_3 : Sum (page 63067) 32 62 (-33209) := join (a:=32) (n:=32) (m:=30) (z:=(-11753)) (w:=(-21456)) p63067x1_2 p63067x2_3
private theorem p63067x0_3 : Sum (page 63067) 0 94 (-18625) := join (a:=0) (n:=32) (m:=62) (z:=14584) (w:=(-33209)) p63067x0_1 p63067x1_3
private theorem r63067 : Mixed 63067 63068 := rect_one (certify (K:=164) (blocks:=94) (s:=(-398)) (t:=(-18625)) (by decide +kernel) s63067x0_1 p63067x0_3 (by decide +kernel))
private theorem g63067 : Mixed 63068 63073 := from_sparse (skip_interval (n:=5) (w:=0x201d8080604) (by decide +kernel))
private theorem s63073x0_1 : Sum (candidate 63073) 1 164 (-400) := checked (by decide +kernel)
private theorem p63073x0_1 : Sum (page 63073) 0 32 14603 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63073x1_2 : Sum (page 63073) 32 32 (-11773) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63073x2_3 : Sum (page 63073) 64 30 (-21453) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63073x1_3 : Sum (page 63073) 32 62 (-33226) := join (a:=32) (n:=32) (m:=30) (z:=(-11773)) (w:=(-21453)) p63073x1_2 p63073x2_3
private theorem p63073x0_3 : Sum (page 63073) 0 94 (-18623) := join (a:=0) (n:=32) (m:=62) (z:=14603) (w:=(-33226)) p63073x0_1 p63073x1_3
private theorem r63073 : Mixed 63073 63074 := rect_one (certify (K:=164) (blocks:=94) (s:=(-400)) (t:=(-18623)) (by decide +kernel) s63073x0_1 p63073x0_3 (by decide +kernel))
private theorem g63073 : Mixed 63074 63079 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s63079x0_1 : Sum (candidate 63079) 1 164 (-351) := checked (by decide +kernel)
private theorem p63079x0_1 : Sum (page 63079) 0 32 14573 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63079x1_2 : Sum (page 63079) 32 32 (-11809) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63079x2_3 : Sum (page 63079) 64 30 (-21436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63079x1_3 : Sum (page 63079) 32 62 (-33245) := join (a:=32) (n:=32) (m:=30) (z:=(-11809)) (w:=(-21436)) p63079x1_2 p63079x2_3
private theorem p63079x0_3 : Sum (page 63079) 0 94 (-18672) := join (a:=0) (n:=32) (m:=62) (z:=14573) (w:=(-33245)) p63079x0_1 p63079x1_3
private theorem r63079 : Mixed 63079 63080 := rect_one (certify (K:=164) (blocks:=94) (s:=(-351)) (t:=(-18672)) (by decide +kernel) s63079x0_1 p63079x0_3 (by decide +kernel))
private theorem g63079 : Mixed 63080 63097 := from_sparse (skip_interval (n:=17) (w:=0x8028080604038081a10018080a04638081208) (by decide +kernel))
private theorem s63097x0_1 : Sum (candidate 63097) 1 164 (-313) := checked (by decide +kernel)
private theorem p63097x0_1 : Sum (page 63097) 0 32 14588 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63097x1_2 : Sum (page 63097) 32 32 (-11854) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63097x2_3 : Sum (page 63097) 64 30 (-21444) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63097x1_3 : Sum (page 63097) 32 62 (-33298) := join (a:=32) (n:=32) (m:=30) (z:=(-11854)) (w:=(-21444)) p63097x1_2 p63097x2_3
private theorem p63097x0_3 : Sum (page 63097) 0 94 (-18710) := join (a:=0) (n:=32) (m:=62) (z:=14588) (w:=(-33298)) p63097x0_1 p63097x1_3
private theorem r63097 : Mixed 63097 63098 := rect_one (certify (K:=164) (blocks:=94) (s:=(-313)) (t:=(-18710)) (by decide +kernel) s63097x0_1 p63097x0_3 (by decide +kernel))
private theorem g63097 : Mixed 63098 63103 := from_sparse (skip_interval (n:=5) (w:=0x22c810a202) (by decide +kernel))
private theorem s63103x0_1 : Sum (candidate 63103) 1 164 (-300) := checked (by decide +kernel)
private theorem p63103x0_1 : Sum (page 63103) 0 32 14595 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63103x1_2 : Sum (page 63103) 32 32 (-11864) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63103x2_3 : Sum (page 63103) 64 30 (-21454) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63103x1_3 : Sum (page 63103) 32 62 (-33318) := join (a:=32) (n:=32) (m:=30) (z:=(-11864)) (w:=(-21454)) p63103x1_2 p63103x2_3
private theorem p63103x0_3 : Sum (page 63103) 0 94 (-18723) := join (a:=0) (n:=32) (m:=62) (z:=14595) (w:=(-33318)) p63103x0_1 p63103x1_3
private theorem r63103 : Mixed 63103 63104 := rect_one (certify (K:=164) (blocks:=94) (s:=(-300)) (t:=(-18723)) (by decide +kernel) s63103x0_1 p63103x0_3 (by decide +kernel))
private theorem g63103 : Mixed 63104 63113 := from_sparse (skip_interval (n:=9) (w:=0x801809be04058080680) (by decide +kernel))
private theorem s63113x0_1 : Sum (candidate 63113) 1 164 (-294) := checked (by decide +kernel)
private theorem p63113x0_1 : Sum (page 63113) 0 32 14562 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63113x1_2 : Sum (page 63113) 32 32 (-11828) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63113x2_3 : Sum (page 63113) 64 30 (-21463) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63113x1_3 : Sum (page 63113) 32 62 (-33291) := join (a:=32) (n:=32) (m:=30) (z:=(-11828)) (w:=(-21463)) p63113x1_2 p63113x2_3
private theorem p63113x0_3 : Sum (page 63113) 0 94 (-18729) := join (a:=0) (n:=32) (m:=62) (z:=14562) (w:=(-33291)) p63113x0_1 p63113x1_3
private theorem r63113 : Mixed 63113 63114 := rect_one (certify (K:=164) (blocks:=94) (s:=(-294)) (t:=(-18729)) (by decide +kernel) s63113x0_1 p63113x0_3 (by decide +kernel))
private theorem g63113 : Mixed 63114 63127 := from_sparse (skip_interval (n:=13) (w:=0x2328100602088400e02048100a02) (by decide +kernel))
private theorem s63127x0_1 : Sum (candidate 63127) 1 164 (-321) := checked (by decide +kernel)
private theorem p63127x0_1 : Sum (page 63127) 0 32 14582 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63127x1_2 : Sum (page 63127) 32 32 (-11767) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63127x2_3 : Sum (page 63127) 64 30 (-21517) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63127x1_3 : Sum (page 63127) 32 62 (-33284) := join (a:=32) (n:=32) (m:=30) (z:=(-11767)) (w:=(-21517)) p63127x1_2 p63127x2_3
private theorem p63127x0_3 : Sum (page 63127) 0 94 (-18702) := join (a:=0) (n:=32) (m:=62) (z:=14582) (w:=(-33284)) p63127x0_1 p63127x1_3
private theorem r63127 : Mixed 63127 63128 := rect_one (certify (K:=164) (blocks:=94) (s:=(-321)) (t:=(-18702)) (by decide +kernel) s63127x0_1 p63127x0_3 (by decide +kernel))
private theorem g63127 : Mixed 63128 63131 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s63131x0_1 : Sum (candidate 63131) 1 164 (-359) := checked (by decide +kernel)
private theorem p63131x0_1 : Sum (page 63131) 0 32 14592 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63131x1_2 : Sum (page 63131) 32 32 (-11740) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63131x2_3 : Sum (page 63131) 64 30 (-21516) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63131x1_3 : Sum (page 63131) 32 62 (-33256) := join (a:=32) (n:=32) (m:=30) (z:=(-11740)) (w:=(-21516)) p63131x1_2 p63131x2_3
private theorem p63131x0_3 : Sum (page 63131) 0 94 (-18664) := join (a:=0) (n:=32) (m:=62) (z:=14592) (w:=(-33256)) p63131x0_1 p63131x1_3
private theorem r63131 : Mixed 63131 63132 := rect_one (certify (K:=164) (blocks:=94) (s:=(-359)) (t:=(-18664)) (by decide +kernel) s63131x0_1 p63131x0_3 (by decide +kernel))
private theorem g63131 : Mixed 63132 63149 := from_sparse (skip_interval (n:=17) (w:=0x4018080a08748080604338082620048080e04) (by decide +kernel))
private theorem s63149x0_1 : Sum (candidate 63149) 1 164 (-365) := checked (by decide +kernel)
private theorem p63149x0_1 : Sum (page 63149) 0 32 14567 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63149x1_2 : Sum (page 63149) 32 32 (-11776) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63149x2_3 : Sum (page 63149) 64 30 (-21449) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63149x1_3 : Sum (page 63149) 32 62 (-33225) := join (a:=32) (n:=32) (m:=30) (z:=(-11776)) (w:=(-21449)) p63149x1_2 p63149x2_3
private theorem p63149x0_3 : Sum (page 63149) 0 94 (-18658) := join (a:=0) (n:=32) (m:=62) (z:=14567) (w:=(-33225)) p63149x0_1 p63149x1_3
private theorem r63149 : Mixed 63149 63150 := rect_one (certify (K:=164) (blocks:=94) (s:=(-365)) (t:=(-18658)) (by decide +kernel) s63149x0_1 p63149x0_3 (by decide +kernel))
private theorem g63149 : Mixed 63150 63179 := from_sparse (skip_interval (n:=29) (w:=0x20182032020581012025a9001a0201810a602188200602448100a020d8401602) (by decide +kernel))
private theorem s63179x0_1 : Sum (candidate 63179) 1 164 (-453) := checked (by decide +kernel)
private theorem p63179x0_1 : Sum (page 63179) 0 32 14595 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63179x1_2 : Sum (page 63179) 32 32 (-11711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63179x2_3 : Sum (page 63179) 64 30 (-21454) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63179x1_3 : Sum (page 63179) 32 62 (-33165) := join (a:=32) (n:=32) (m:=30) (z:=(-11711)) (w:=(-21454)) p63179x1_2 p63179x2_3
private theorem p63179x0_3 : Sum (page 63179) 0 94 (-18570) := join (a:=0) (n:=32) (m:=62) (z:=14595) (w:=(-33165)) p63179x0_1 p63179x1_3
private theorem r63179 : Mixed 63179 63180 := rect_one (certify (K:=164) (blocks:=94) (s:=(-453)) (t:=(-18570)) (by decide +kernel) s63179x0_1 p63179x0_3 (by decide +kernel))
private theorem g63179 : Mixed 63180 63197 := from_sparse (skip_interval (n:=17) (w:=0x4018081a080e8081204598080a10018082e04) (by decide +kernel))
private theorem s63197x0_1 : Sum (candidate 63197) 1 164 (-384) := checked (by decide +kernel)
private theorem p63197x0_1 : Sum (page 63197) 0 32 14536 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63197x1_2 : Sum (page 63197) 32 32 (-11675) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63197x2_3 : Sum (page 63197) 64 30 (-21500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63197x1_3 : Sum (page 63197) 32 62 (-33175) := join (a:=32) (n:=32) (m:=30) (z:=(-11675)) (w:=(-21500)) p63197x1_2 p63197x2_3
private theorem p63197x0_3 : Sum (page 63197) 0 94 (-18639) := join (a:=0) (n:=32) (m:=62) (z:=14536) (w:=(-33175)) p63197x0_1 p63197x1_3
private theorem r63197 : Mixed 63197 63198 := rect_one (certify (K:=164) (blocks:=94) (s:=(-384)) (t:=(-18639)) (by decide +kernel) s63197x0_1 p63197x0_3 (by decide +kernel))
private theorem g63197 : Mixed 63198 63199 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s63199x0_1 : Sum (candidate 63199) 1 164 (-376) := checked (by decide +kernel)
private theorem p63199x0_1 : Sum (page 63199) 0 32 14548 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63199x1_2 : Sum (page 63199) 32 32 (-11687) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63199x2_3 : Sum (page 63199) 64 30 (-21508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63199x1_3 : Sum (page 63199) 32 62 (-33195) := join (a:=32) (n:=32) (m:=30) (z:=(-11687)) (w:=(-21508)) p63199x1_2 p63199x2_3
private theorem p63199x0_3 : Sum (page 63199) 0 94 (-18647) := join (a:=0) (n:=32) (m:=62) (z:=14548) (w:=(-33195)) p63199x0_1 p63199x1_3
private theorem r63199 : Mixed 63199 63200 := rect_one (certify (K:=164) (blocks:=94) (s:=(-376)) (t:=(-18647)) (by decide +kernel) s63199x0_1 p63199x0_3 (by decide +kernel))
private theorem g63199 : Mixed 63200 63211 := from_sparse (skip_interval (n:=11) (w:=0x83e080d8080a04038080620) (by decide +kernel))
private theorem s63211x0_1 : Sum (candidate 63211) 1 164 (-413) := checked (by decide +kernel)
private theorem p63211x0_1 : Sum (page 63211) 0 32 14581 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63211x1_2 : Sum (page 63211) 32 32 (-11721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63211x2_3 : Sum (page 63211) 64 30 (-21470) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63211x1_3 : Sum (page 63211) 32 62 (-33191) := join (a:=32) (n:=32) (m:=30) (z:=(-11721)) (w:=(-21470)) p63211x1_2 p63211x2_3
private theorem p63211x0_3 : Sum (page 63211) 0 94 (-18610) := join (a:=0) (n:=32) (m:=62) (z:=14581) (w:=(-33191)) p63211x0_1 p63211x1_3
private theorem r63211 : Mixed 63211 63212 := rect_one (certify (K:=164) (blocks:=94) (s:=(-413)) (t:=(-18610)) (by decide +kernel) s63211x0_1 p63211x0_3 (by decide +kernel))
private theorem g63211 : Mixed 63212 63241 := from_sparse (skip_interval (n:=29) (w:=0x8058080604028084af7018086a040b8081208088097e04018080e10028080604) (by decide +kernel))
private theorem s63241x0_1 : Sum (candidate 63241) 1 164 (-409) := checked (by decide +kernel)
private theorem p63241x0_1 : Sum (page 63241) 0 32 14584 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63241x1_2 : Sum (page 63241) 32 32 (-11760) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63241x2_3 : Sum (page 63241) 64 30 (-21438) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63241x1_3 : Sum (page 63241) 32 62 (-33198) := join (a:=32) (n:=32) (m:=30) (z:=(-11760)) (w:=(-21438)) p63241x1_2 p63241x2_3
private theorem p63241x0_3 : Sum (page 63241) 0 94 (-18614) := join (a:=0) (n:=32) (m:=62) (z:=14584) (w:=(-33198)) p63241x0_1 p63241x1_3
private theorem r63241 : Mixed 63241 63242 := rect_one (certify (K:=164) (blocks:=94) (s:=(-409)) (t:=(-18614)) (by decide +kernel) s63241x0_1 p63241x0_3 (by decide +kernel))
private theorem g63241 : Mixed 63242 63247 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s63247x0_1 : Sum (candidate 63247) 1 164 (-390) := checked (by decide +kernel)
private theorem p63247x0_1 : Sum (page 63247) 0 32 14567 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63247x1_2 : Sum (page 63247) 32 32 (-11765) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63247x2_3 : Sum (page 63247) 64 30 (-21435) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63247x1_3 : Sum (page 63247) 32 62 (-33200) := join (a:=32) (n:=32) (m:=30) (z:=(-11765)) (w:=(-21435)) p63247x1_2 p63247x2_3
private theorem p63247x0_3 : Sum (page 63247) 0 94 (-18633) := join (a:=0) (n:=32) (m:=62) (z:=14567) (w:=(-33200)) p63247x0_1 p63247x1_3
private theorem r63247 : Mixed 63247 63248 := rect_one (certify (K:=164) (blocks:=94) (s:=(-390)) (t:=(-18633)) (by decide +kernel) s63247x0_1 p63247x0_3 (by decide +kernel))
private theorem g63247 : Mixed 63248 63277 := from_sparse (skip_interval (n:=29) (w:=0x40c8080608068092e04018080a2014808a204188082208018085604098080610) (by decide +kernel))
private theorem s63277x0_1 : Sum (candidate 63277) 1 164 (-347) := checked (by decide +kernel)
private theorem p63277x0_1 : Sum (page 63277) 0 32 14529 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63277x1_2 : Sum (page 63277) 32 32 (-11764) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63277x2_3 : Sum (page 63277) 64 30 (-21441) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63277x1_3 : Sum (page 63277) 32 62 (-33205) := join (a:=32) (n:=32) (m:=30) (z:=(-11764)) (w:=(-21441)) p63277x1_2 p63277x2_3
private theorem p63277x0_3 : Sum (page 63277) 0 94 (-18676) := join (a:=0) (n:=32) (m:=62) (z:=14529) (w:=(-33205)) p63277x0_1 p63277x1_3
private theorem r63277 : Mixed 63277 63278 := rect_one (certify (K:=164) (blocks:=94) (s:=(-347)) (t:=(-18676)) (by decide +kernel) s63277x0_1 p63277x0_3 (by decide +kernel))
private theorem g63277 : Mixed 63278 63281 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s63281x0_1 : Sum (candidate 63281) 1 164 (-367) := checked (by decide +kernel)
private theorem p63281x0_1 : Sum (page 63281) 0 32 14527 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63281x1_2 : Sum (page 63281) 32 32 (-11742) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63281x2_3 : Sum (page 63281) 64 30 (-21441) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p63281x1_3 : Sum (page 63281) 32 62 (-33183) := join (a:=32) (n:=32) (m:=30) (z:=(-11742)) (w:=(-21441)) p63281x1_2 p63281x2_3
private theorem p63281x0_3 : Sum (page 63281) 0 94 (-18656) := join (a:=0) (n:=32) (m:=62) (z:=14527) (w:=(-33183)) p63281x0_1 p63281x1_3
private theorem r63281 : Mixed 63281 63282 := rect_one (certify (K:=164) (blocks:=94) (s:=(-367)) (t:=(-18656)) (by decide +kernel) s63281x0_1 p63281x0_3 (by decide +kernel))
private theorem g63281 : Mixed 63282 63299 := from_sparse (skip_interval (n:=17) (w:=0x2049000a02538100602098200e0201810f202) (by decide +kernel))
private theorem h0_1 : Mixed 62701 62702 := r62701
private theorem h1_2 : Mixed 62702 62723 := g62701
private theorem h2_3 : Mixed 62723 62724 := r62723
private theorem h1_3 : Mixed 62702 62724 := mixed_join (b:=62723) h1_2 h2_3
private theorem h0_3 : Mixed 62701 62724 := mixed_join (b:=62702) h0_1 h1_3
private theorem h3_4 : Mixed 62724 62731 := g62723
private theorem h4_5 : Mixed 62731 62732 := r62731
private theorem h5_6 : Mixed 62732 62743 := g62731
private theorem h4_6 : Mixed 62731 62743 := mixed_join (b:=62732) h4_5 h5_6
private theorem h3_6 : Mixed 62724 62743 := mixed_join (b:=62731) h3_4 h4_6
private theorem h0_6 : Mixed 62701 62743 := mixed_join (b:=62724) h0_3 h3_6
private theorem h6_7 : Mixed 62743 62744 := r62743
private theorem h7_8 : Mixed 62744 62753 := g62743
private theorem h8_9 : Mixed 62753 62754 := r62753
private theorem h7_9 : Mixed 62744 62754 := mixed_join (b:=62753) h7_8 h8_9
private theorem h6_9 : Mixed 62743 62754 := mixed_join (b:=62744) h6_7 h7_9
private theorem h9_10 : Mixed 62754 62761 := g62753
private theorem h10_11 : Mixed 62761 62762 := r62761
private theorem h11_12 : Mixed 62762 62773 := g62761
private theorem h10_12 : Mixed 62761 62773 := mixed_join (b:=62762) h10_11 h11_12
private theorem h9_12 : Mixed 62754 62773 := mixed_join (b:=62761) h9_10 h10_12
private theorem h6_12 : Mixed 62743 62773 := mixed_join (b:=62754) h6_9 h9_12
private theorem h0_12 : Mixed 62701 62773 := mixed_join (b:=62743) h0_6 h6_12
private theorem h12_13 : Mixed 62773 62774 := r62773
private theorem h13_14 : Mixed 62774 62791 := g62773
private theorem h14_15 : Mixed 62791 62792 := r62791
private theorem h13_15 : Mixed 62774 62792 := mixed_join (b:=62791) h13_14 h14_15
private theorem h12_15 : Mixed 62773 62792 := mixed_join (b:=62774) h12_13 h13_15
private theorem h15_16 : Mixed 62792 62801 := g62791
private theorem h16_17 : Mixed 62801 62802 := r62801
private theorem h17_18 : Mixed 62802 62819 := g62801
private theorem h16_18 : Mixed 62801 62819 := mixed_join (b:=62802) h16_17 h17_18
private theorem h15_18 : Mixed 62792 62819 := mixed_join (b:=62801) h15_16 h16_18
private theorem h12_18 : Mixed 62773 62819 := mixed_join (b:=62792) h12_15 h15_18
private theorem h18_19 : Mixed 62819 62820 := r62819
private theorem h19_20 : Mixed 62820 62827 := g62819
private theorem h20_21 : Mixed 62827 62828 := r62827
private theorem h19_21 : Mixed 62820 62828 := mixed_join (b:=62827) h19_20 h20_21
private theorem h18_21 : Mixed 62819 62828 := mixed_join (b:=62820) h18_19 h19_21
private theorem h21_22 : Mixed 62828 62851 := g62827
private theorem h22_23 : Mixed 62851 62852 := r62851
private theorem h23_24 : Mixed 62852 62861 := g62851
private theorem h22_24 : Mixed 62851 62861 := mixed_join (b:=62852) h22_23 h23_24
private theorem h21_24 : Mixed 62828 62861 := mixed_join (b:=62851) h21_22 h22_24
private theorem h18_24 : Mixed 62819 62861 := mixed_join (b:=62828) h18_21 h21_24
private theorem h12_24 : Mixed 62773 62861 := mixed_join (b:=62819) h12_18 h18_24
private theorem h0_24 : Mixed 62701 62861 := mixed_join (b:=62773) h0_12 h12_24
private theorem h24_25 : Mixed 62861 62862 := r62861
private theorem h25_26 : Mixed 62862 62869 := g62861
private theorem h26_27 : Mixed 62869 62870 := r62869
private theorem h25_27 : Mixed 62862 62870 := mixed_join (b:=62869) h25_26 h26_27
private theorem h24_27 : Mixed 62861 62870 := mixed_join (b:=62862) h24_25 h25_27
private theorem h27_28 : Mixed 62870 62873 := g62869
private theorem h28_29 : Mixed 62873 62874 := r62873
private theorem h29_30 : Mixed 62874 62897 := g62873
private theorem h28_30 : Mixed 62873 62897 := mixed_join (b:=62874) h28_29 h29_30
private theorem h27_30 : Mixed 62870 62897 := mixed_join (b:=62873) h27_28 h28_30
private theorem h24_30 : Mixed 62861 62897 := mixed_join (b:=62870) h24_27 h27_30
private theorem h30_31 : Mixed 62897 62898 := r62897
private theorem h31_32 : Mixed 62898 62903 := g62897
private theorem h32_33 : Mixed 62903 62904 := r62903
private theorem h31_33 : Mixed 62898 62904 := mixed_join (b:=62903) h31_32 h32_33
private theorem h30_33 : Mixed 62897 62904 := mixed_join (b:=62898) h30_31 h31_33
private theorem h33_34 : Mixed 62904 62921 := g62903
private theorem h34_35 : Mixed 62921 62922 := r62921
private theorem h35_36 : Mixed 62922 62927 := g62921
private theorem h34_36 : Mixed 62921 62927 := mixed_join (b:=62922) h34_35 h35_36
private theorem h33_36 : Mixed 62904 62927 := mixed_join (b:=62921) h33_34 h34_36
private theorem h30_36 : Mixed 62897 62927 := mixed_join (b:=62904) h30_33 h33_36
private theorem h24_36 : Mixed 62861 62927 := mixed_join (b:=62897) h24_30 h30_36
private theorem h36_37 : Mixed 62927 62928 := r62927
private theorem h37_38 : Mixed 62928 62929 := g62927
private theorem h38_39 : Mixed 62929 62930 := r62929
private theorem h37_39 : Mixed 62928 62930 := mixed_join (b:=62929) h37_38 h38_39
private theorem h36_39 : Mixed 62927 62930 := mixed_join (b:=62928) h36_37 h37_39
private theorem h39_40 : Mixed 62930 62939 := g62929
private theorem h40_41 : Mixed 62939 62940 := r62939
private theorem h41_42 : Mixed 62940 62969 := g62939
private theorem h40_42 : Mixed 62939 62969 := mixed_join (b:=62940) h40_41 h41_42
private theorem h39_42 : Mixed 62930 62969 := mixed_join (b:=62939) h39_40 h40_42
private theorem h36_42 : Mixed 62927 62969 := mixed_join (b:=62930) h36_39 h39_42
private theorem h42_43 : Mixed 62969 62970 := r62969
private theorem h43_44 : Mixed 62970 62971 := g62969
private theorem h44_45 : Mixed 62971 62972 := r62971
private theorem h43_45 : Mixed 62970 62972 := mixed_join (b:=62971) h43_44 h44_45
private theorem h42_45 : Mixed 62969 62972 := mixed_join (b:=62970) h42_43 h43_45
private theorem h45_46 : Mixed 62972 62981 := g62971
private theorem h46_47 : Mixed 62981 62982 := r62981
private theorem h47_48 : Mixed 62982 62983 := g62981
private theorem h46_48 : Mixed 62981 62983 := mixed_join (b:=62982) h46_47 h47_48
private theorem h45_48 : Mixed 62972 62983 := mixed_join (b:=62981) h45_46 h46_48
private theorem h42_48 : Mixed 62969 62983 := mixed_join (b:=62972) h42_45 h45_48
private theorem h36_48 : Mixed 62927 62983 := mixed_join (b:=62969) h36_42 h42_48
private theorem h24_48 : Mixed 62861 62983 := mixed_join (b:=62927) h24_36 h36_48
private theorem h0_48 : Mixed 62701 62983 := mixed_join (b:=62861) h0_24 h24_48
private theorem h48_49 : Mixed 62983 62984 := r62983
private theorem h49_50 : Mixed 62984 62987 := g62983
private theorem h50_51 : Mixed 62987 62988 := r62987
private theorem h49_51 : Mixed 62984 62988 := mixed_join (b:=62987) h49_50 h50_51
private theorem h48_51 : Mixed 62983 62988 := mixed_join (b:=62984) h48_49 h49_51
private theorem h51_52 : Mixed 62988 62989 := g62987
private theorem h52_53 : Mixed 62989 62990 := r62989
private theorem h53_54 : Mixed 62990 63001 := g62989
private theorem h52_54 : Mixed 62989 63001 := mixed_join (b:=62990) h52_53 h53_54
private theorem h51_54 : Mixed 62988 63001 := mixed_join (b:=62989) h51_52 h52_54
private theorem h48_54 : Mixed 62983 63001 := mixed_join (b:=62988) h48_51 h51_54
private theorem h54_55 : Mixed 63001 63002 := r63001
private theorem h55_56 : Mixed 63002 63029 := g63001
private theorem h56_57 : Mixed 63029 63030 := r63029
private theorem h55_57 : Mixed 63002 63030 := mixed_join (b:=63029) h55_56 h56_57
private theorem h54_57 : Mixed 63001 63030 := mixed_join (b:=63002) h54_55 h55_57
private theorem h57_58 : Mixed 63030 63031 := g63029
private theorem h58_59 : Mixed 63031 63032 := r63031
private theorem h59_60 : Mixed 63032 63059 := g63031
private theorem h58_60 : Mixed 63031 63059 := mixed_join (b:=63032) h58_59 h59_60
private theorem h57_60 : Mixed 63030 63059 := mixed_join (b:=63031) h57_58 h58_60
private theorem h54_60 : Mixed 63001 63059 := mixed_join (b:=63030) h54_57 h57_60
private theorem h48_60 : Mixed 62983 63059 := mixed_join (b:=63001) h48_54 h54_60
private theorem h60_61 : Mixed 63059 63060 := r63059
private theorem h61_62 : Mixed 63060 63067 := g63059
private theorem h62_63 : Mixed 63067 63068 := r63067
private theorem h61_63 : Mixed 63060 63068 := mixed_join (b:=63067) h61_62 h62_63
private theorem h60_63 : Mixed 63059 63068 := mixed_join (b:=63060) h60_61 h61_63
private theorem h63_64 : Mixed 63068 63073 := g63067
private theorem h64_65 : Mixed 63073 63074 := r63073
private theorem h65_66 : Mixed 63074 63079 := g63073
private theorem h64_66 : Mixed 63073 63079 := mixed_join (b:=63074) h64_65 h65_66
private theorem h63_66 : Mixed 63068 63079 := mixed_join (b:=63073) h63_64 h64_66
private theorem h60_66 : Mixed 63059 63079 := mixed_join (b:=63068) h60_63 h63_66
private theorem h66_67 : Mixed 63079 63080 := r63079
private theorem h67_68 : Mixed 63080 63097 := g63079
private theorem h68_69 : Mixed 63097 63098 := r63097
private theorem h67_69 : Mixed 63080 63098 := mixed_join (b:=63097) h67_68 h68_69
private theorem h66_69 : Mixed 63079 63098 := mixed_join (b:=63080) h66_67 h67_69
private theorem h69_70 : Mixed 63098 63103 := g63097
private theorem h70_71 : Mixed 63103 63104 := r63103
private theorem h71_72 : Mixed 63104 63113 := g63103
private theorem h70_72 : Mixed 63103 63113 := mixed_join (b:=63104) h70_71 h71_72
private theorem h69_72 : Mixed 63098 63113 := mixed_join (b:=63103) h69_70 h70_72
private theorem h66_72 : Mixed 63079 63113 := mixed_join (b:=63098) h66_69 h69_72
private theorem h60_72 : Mixed 63059 63113 := mixed_join (b:=63079) h60_66 h66_72
private theorem h48_72 : Mixed 62983 63113 := mixed_join (b:=63059) h48_60 h60_72
private theorem h72_73 : Mixed 63113 63114 := r63113
private theorem h73_74 : Mixed 63114 63127 := g63113
private theorem h74_75 : Mixed 63127 63128 := r63127
private theorem h73_75 : Mixed 63114 63128 := mixed_join (b:=63127) h73_74 h74_75
private theorem h72_75 : Mixed 63113 63128 := mixed_join (b:=63114) h72_73 h73_75
private theorem h75_76 : Mixed 63128 63131 := g63127
private theorem h76_77 : Mixed 63131 63132 := r63131
private theorem h77_78 : Mixed 63132 63149 := g63131
private theorem h76_78 : Mixed 63131 63149 := mixed_join (b:=63132) h76_77 h77_78
private theorem h75_78 : Mixed 63128 63149 := mixed_join (b:=63131) h75_76 h76_78
private theorem h72_78 : Mixed 63113 63149 := mixed_join (b:=63128) h72_75 h75_78
private theorem h78_79 : Mixed 63149 63150 := r63149
private theorem h79_80 : Mixed 63150 63179 := g63149
private theorem h80_81 : Mixed 63179 63180 := r63179
private theorem h79_81 : Mixed 63150 63180 := mixed_join (b:=63179) h79_80 h80_81
private theorem h78_81 : Mixed 63149 63180 := mixed_join (b:=63150) h78_79 h79_81
private theorem h81_82 : Mixed 63180 63197 := g63179
private theorem h82_83 : Mixed 63197 63198 := r63197
private theorem h83_84 : Mixed 63198 63199 := g63197
private theorem h82_84 : Mixed 63197 63199 := mixed_join (b:=63198) h82_83 h83_84
private theorem h81_84 : Mixed 63180 63199 := mixed_join (b:=63197) h81_82 h82_84
private theorem h78_84 : Mixed 63149 63199 := mixed_join (b:=63180) h78_81 h81_84
private theorem h72_84 : Mixed 63113 63199 := mixed_join (b:=63149) h72_78 h78_84
private theorem h84_85 : Mixed 63199 63200 := r63199
private theorem h85_86 : Mixed 63200 63211 := g63199
private theorem h86_87 : Mixed 63211 63212 := r63211
private theorem h85_87 : Mixed 63200 63212 := mixed_join (b:=63211) h85_86 h86_87
private theorem h84_87 : Mixed 63199 63212 := mixed_join (b:=63200) h84_85 h85_87
private theorem h87_88 : Mixed 63212 63241 := g63211
private theorem h88_89 : Mixed 63241 63242 := r63241
private theorem h89_90 : Mixed 63242 63247 := g63241
private theorem h88_90 : Mixed 63241 63247 := mixed_join (b:=63242) h88_89 h89_90
private theorem h87_90 : Mixed 63212 63247 := mixed_join (b:=63241) h87_88 h88_90
private theorem h84_90 : Mixed 63199 63247 := mixed_join (b:=63212) h84_87 h87_90
private theorem h90_91 : Mixed 63247 63248 := r63247
private theorem h91_92 : Mixed 63248 63277 := g63247
private theorem h92_93 : Mixed 63277 63278 := r63277
private theorem h91_93 : Mixed 63248 63278 := mixed_join (b:=63277) h91_92 h92_93
private theorem h90_93 : Mixed 63247 63278 := mixed_join (b:=63248) h90_91 h91_93
private theorem h93_94 : Mixed 63278 63281 := g63277
private theorem h94_95 : Mixed 63281 63282 := r63281
private theorem h95_96 : Mixed 63282 63299 := g63281
private theorem h94_96 : Mixed 63281 63299 := mixed_join (b:=63282) h94_95 h95_96
private theorem h93_96 : Mixed 63278 63299 := mixed_join (b:=63281) h93_94 h94_96
private theorem h90_96 : Mixed 63247 63299 := mixed_join (b:=63278) h90_93 h93_96
private theorem h84_96 : Mixed 63199 63299 := mixed_join (b:=63247) h84_90 h90_96
private theorem h72_96 : Mixed 63113 63299 := mixed_join (b:=63199) h72_84 h84_96
private theorem h48_96 : Mixed 62983 63299 := mixed_join (b:=63113) h48_72 h72_96
private theorem h0_96 : Mixed 62701 63299 := mixed_join (b:=62983) h0_48 h48_96
public theorem rows : Mixed 62701 63299 := h0_96
end ButheNumeric.Rect.RectGroup133
