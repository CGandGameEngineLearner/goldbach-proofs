module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup196
private theorem s96601x0_1 : Sum (candidate 96601) 1 133 (-490) := checked (by decide +kernel)
private theorem p96601x0_1 : Sum (page 96601) 0 32 9547 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96601x1_2 : Sum (page 96601) 32 32 (-7702) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96601x2_3 : Sum (page 96601) 64 12 (-2684) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96601x1_3 : Sum (page 96601) 32 44 (-10386) := join (a:=32) (n:=32) (m:=12) (z:=(-7702)) (w:=(-2684)) p96601x1_2 p96601x2_3
private theorem p96601x0_3 : Sum (page 96601) 0 76 (-839) := join (a:=0) (n:=32) (m:=44) (z:=9547) (w:=(-10386)) p96601x0_1 p96601x1_3
private theorem r96601 : Mixed 96601 96602 := rect_one (certify (K:=133) (blocks:=76) (s:=(-490)) (t:=(-839)) (by decide +kernel) s96601x0_1 p96601x0_3 (by decide +kernel))
private theorem g96601 : Mixed 96602 96643 := from_sparse (skip_interval (n:=41) (w:=0x278a000602148100a02288208e020681006023e8402e02018106a02278201202058102202018800e02028100602) (by decide +kernel))
private theorem s96643x0_1 : Sum (candidate 96643) 1 132 (-435) := checked (by decide +kernel)
private theorem p96643x0_1 : Sum (page 96643) 0 32 9451 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96643x1_2 : Sum (page 96643) 32 32 (-7685) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96643x2_3 : Sum (page 96643) 64 12 (-2650) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96643x1_3 : Sum (page 96643) 32 44 (-10335) := join (a:=32) (n:=32) (m:=12) (z:=(-7685)) (w:=(-2650)) p96643x1_2 p96643x2_3
private theorem p96643x0_3 : Sum (page 96643) 0 76 (-884) := join (a:=0) (n:=32) (m:=44) (z:=9451) (w:=(-10335)) p96643x0_1 p96643x1_3
private theorem r96643 : Mixed 96643 96644 := rect_one (certify (K:=132) (blocks:=76) (s:=(-435)) (t:=(-884)) (by decide +kernel) s96643x0_1 p96643x0_3 (by decide +kernel))
private theorem g96643 : Mixed 96644 96661 := from_sparse (skip_interval (n:=17) (w:=0x4518080610028082604048080e083f8080604) (by decide +kernel))
private theorem s96661x0_1 : Sum (candidate 96661) 1 132 (-430) := checked (by decide +kernel)
private theorem p96661x0_1 : Sum (page 96661) 0 32 9430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96661x1_2 : Sum (page 96661) 32 32 (-7659) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96661x2_3 : Sum (page 96661) 64 12 (-2660) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96661x1_3 : Sum (page 96661) 32 44 (-10319) := join (a:=32) (n:=32) (m:=12) (z:=(-7659)) (w:=(-2660)) p96661x1_2 p96661x2_3
private theorem p96661x0_3 : Sum (page 96661) 0 76 (-889) := join (a:=0) (n:=32) (m:=44) (z:=9430) (w:=(-10319)) p96661x0_1 p96661x1_3
private theorem r96661 : Mixed 96661 96662 := rect_one (certify (K:=132) (blocks:=76) (s:=(-430)) (t:=(-889)) (by decide +kernel) s96661x0_1 p96661x0_3 (by decide +kernel))
private theorem g96661 : Mixed 96662 96667 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s96667x0_1 : Sum (candidate 96667) 1 132 (-460) := checked (by decide +kernel)
private theorem p96667x0_1 : Sum (page 96667) 0 32 9449 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96667x1_2 : Sum (page 96667) 32 32 (-7644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96667x2_3 : Sum (page 96667) 64 12 (-2664) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96667x1_3 : Sum (page 96667) 32 44 (-10308) := join (a:=32) (n:=32) (m:=12) (z:=(-7644)) (w:=(-2664)) p96667x1_2 p96667x2_3
private theorem p96667x0_3 : Sum (page 96667) 0 76 (-859) := join (a:=0) (n:=32) (m:=44) (z:=9449) (w:=(-10308)) p96667x0_1 p96667x1_3
private theorem r96667 : Mixed 96667 96668 := rect_one (certify (K:=132) (blocks:=76) (s:=(-460)) (t:=(-859)) (by decide +kernel) s96667x0_1 p96667x0_3 (by decide +kernel))
private theorem g96667 : Mixed 96668 96671 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s96671x0_1 : Sum (candidate 96671) 1 132 (-478) := checked (by decide +kernel)
private theorem p96671x0_1 : Sum (page 96671) 0 32 9461 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96671x1_2 : Sum (page 96671) 32 32 (-7644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96671x2_3 : Sum (page 96671) 64 12 (-2658) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96671x1_3 : Sum (page 96671) 32 44 (-10302) := join (a:=32) (n:=32) (m:=12) (z:=(-7644)) (w:=(-2658)) p96671x1_2 p96671x2_3
private theorem p96671x0_3 : Sum (page 96671) 0 76 (-841) := join (a:=0) (n:=32) (m:=44) (z:=9461) (w:=(-10302)) p96671x0_1 p96671x1_3
private theorem r96671 : Mixed 96671 96672 := rect_one (certify (K:=132) (blocks:=76) (s:=(-478)) (t:=(-841)) (by decide +kernel) s96671x0_1 p96671x0_3 (by decide +kernel))
private theorem g96671 : Mixed 96672 96697 := from_sparse (skip_interval (n:=25) (w:=0x8028080604038083e100d8080a043680806083c80862040180a2a20) (by decide +kernel))
private theorem s96697x0_1 : Sum (candidate 96697) 1 132 (-488) := checked (by decide +kernel)
private theorem p96697x0_1 : Sum (page 96697) 0 32 9540 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96697x1_2 : Sum (page 96697) 32 32 (-7705) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96697x2_3 : Sum (page 96697) 64 12 (-2666) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96697x1_3 : Sum (page 96697) 32 44 (-10371) := join (a:=32) (n:=32) (m:=12) (z:=(-7705)) (w:=(-2666)) p96697x1_2 p96697x2_3
private theorem p96697x0_3 : Sum (page 96697) 0 76 (-831) := join (a:=0) (n:=32) (m:=44) (z:=9540) (w:=(-10371)) p96697x0_1 p96697x1_3
private theorem r96697 : Mixed 96697 96698 := rect_one (certify (K:=132) (blocks:=76) (s:=(-488)) (t:=(-831)) (by decide +kernel) s96697x0_1 p96697x0_3 (by decide +kernel))
private theorem g96697 : Mixed 96698 96703 := from_sparse (skip_interval (n:=5) (w:=0x2058100602) (by decide +kernel))
private theorem s96703x0_1 : Sum (candidate 96703) 1 132 (-494) := checked (by decide +kernel)
private theorem p96703x0_1 : Sum (page 96703) 0 32 9543 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96703x1_2 : Sum (page 96703) 32 32 (-7691) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96703x2_3 : Sum (page 96703) 64 12 (-2677) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96703x1_3 : Sum (page 96703) 32 44 (-10368) := join (a:=32) (n:=32) (m:=12) (z:=(-7691)) (w:=(-2677)) p96703x1_2 p96703x2_3
private theorem p96703x0_3 : Sum (page 96703) 0 76 (-825) := join (a:=0) (n:=32) (m:=44) (z:=9543) (w:=(-10368)) p96703x0_1 p96703x1_3
private theorem r96703 : Mixed 96703 96704 := rect_one (certify (K:=132) (blocks:=76) (s:=(-494)) (t:=(-825)) (by decide +kernel) s96703x0_1 p96703x0_3 (by decide +kernel))
private theorem g96703 : Mixed 96704 96721 := from_sparse (skip_interval (n:=17) (w:=0x1003808060402808220801808c204068081240) (by decide +kernel))
private theorem s96721x0_1 : Sum (candidate 96721) 1 132 (-471) := checked (by decide +kernel)
private theorem p96721x0_1 : Sum (page 96721) 0 32 9544 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96721x1_2 : Sum (page 96721) 32 32 (-7727) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96721x2_3 : Sum (page 96721) 64 12 (-2665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96721x1_3 : Sum (page 96721) 32 44 (-10392) := join (a:=32) (n:=32) (m:=12) (z:=(-7727)) (w:=(-2665)) p96721x1_2 p96721x2_3
private theorem p96721x0_3 : Sum (page 96721) 0 76 (-848) := join (a:=0) (n:=32) (m:=44) (z:=9544) (w:=(-10392)) p96721x0_1 p96721x1_3
private theorem r96721 : Mixed 96721 96722 := rect_one (certify (K:=132) (blocks:=76) (s:=(-471)) (t:=(-848)) (by decide +kernel) s96721x0_1 p96721x0_3 (by decide +kernel))
private theorem g96721 : Mixed 96722 96731 := from_sparse (skip_interval (n:=9) (w:=0x2018218a020c8101202) (by decide +kernel))
private theorem s96731x0_1 : Sum (candidate 96731) 1 132 (-467) := checked (by decide +kernel)
private theorem p96731x0_1 : Sum (page 96731) 0 32 9541 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96731x1_2 : Sum (page 96731) 32 32 (-7730) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96731x2_3 : Sum (page 96731) 64 12 (-2663) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96731x1_3 : Sum (page 96731) 32 44 (-10393) := join (a:=32) (n:=32) (m:=12) (z:=(-7730)) (w:=(-2663)) p96731x1_2 p96731x2_3
private theorem p96731x0_3 : Sum (page 96731) 0 76 (-852) := join (a:=0) (n:=32) (m:=44) (z:=9541) (w:=(-10393)) p96731x0_1 p96731x1_3
private theorem r96731 : Mixed 96731 96732 := rect_one (certify (K:=132) (blocks:=76) (s:=(-467)) (t:=(-852)) (by decide +kernel) s96731x0_1 p96731x0_3 (by decide +kernel))
private theorem g96731 : Mixed 96732 96737 := from_sparse (skip_interval (n:=5) (w:=0x20018080e04) (by decide +kernel))
private theorem s96737x0_1 : Sum (candidate 96737) 1 132 (-464) := checked (by decide +kernel)
private theorem p96737x0_1 : Sum (page 96737) 0 32 9527 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96737x1_2 : Sum (page 96737) 32 32 (-7717) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96737x2_3 : Sum (page 96737) 64 12 (-2665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96737x1_3 : Sum (page 96737) 32 44 (-10382) := join (a:=32) (n:=32) (m:=12) (z:=(-7717)) (w:=(-2665)) p96737x1_2 p96737x2_3
private theorem p96737x0_3 : Sum (page 96737) 0 76 (-855) := join (a:=0) (n:=32) (m:=44) (z:=9527) (w:=(-10382)) p96737x0_1 p96737x1_3
private theorem r96737 : Mixed 96737 96738 := rect_one (certify (K:=132) (blocks:=76) (s:=(-464)) (t:=(-855)) (by decide +kernel) s96737x0_1 p96737x0_3 (by decide +kernel))
private theorem g96737 : Mixed 96738 96739 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s96739x0_1 : Sum (candidate 96739) 1 132 (-460) := checked (by decide +kernel)
private theorem p96739x0_1 : Sum (page 96739) 0 32 9522 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96739x1_2 : Sum (page 96739) 32 32 (-7710) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96739x2_3 : Sum (page 96739) 64 12 (-2671) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96739x1_3 : Sum (page 96739) 32 44 (-10381) := join (a:=32) (n:=32) (m:=12) (z:=(-7710)) (w:=(-2671)) p96739x1_2 p96739x2_3
private theorem p96739x0_3 : Sum (page 96739) 0 76 (-859) := join (a:=0) (n:=32) (m:=44) (z:=9522) (w:=(-10381)) p96739x0_1 p96739x1_3
private theorem r96739 : Mixed 96739 96740 := rect_one (certify (K:=132) (blocks:=76) (s:=(-460)) (t:=(-859)) (by decide +kernel) s96739x0_1 p96739x0_3 (by decide +kernel))
private theorem g96739 : Mixed 96740 96749 := from_sparse (skip_interval (n:=9) (w:=0x4018080a082c8083604) (by decide +kernel))
private theorem s96749x0_1 : Sum (candidate 96749) 1 132 (-467) := checked (by decide +kernel)
private theorem p96749x0_1 : Sum (page 96749) 0 32 9488 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96749x1_2 : Sum (page 96749) 32 32 (-7669) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96749x2_3 : Sum (page 96749) 64 12 (-2671) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96749x1_3 : Sum (page 96749) 32 44 (-10340) := join (a:=32) (n:=32) (m:=12) (z:=(-7669)) (w:=(-2671)) p96749x1_2 p96749x2_3
private theorem p96749x0_3 : Sum (page 96749) 0 76 (-852) := join (a:=0) (n:=32) (m:=44) (z:=9488) (w:=(-10340)) p96749x0_1 p96749x1_3
private theorem r96749 : Mixed 96749 96750 := rect_one (certify (K:=132) (blocks:=76) (s:=(-467)) (t:=(-852)) (by decide +kernel) s96749x0_1 p96749x0_3 (by decide +kernel))
private theorem g96749 : Mixed 96750 96757 := from_sparse (skip_interval (n:=7) (w:=0x100a02018403e02) (by decide +kernel))
private theorem s96757x0_1 : Sum (candidate 96757) 1 132 (-502) := checked (by decide +kernel)
private theorem p96757x0_1 : Sum (page 96757) 0 32 9514 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96757x1_2 : Sum (page 96757) 32 32 (-7663) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96757x2_3 : Sum (page 96757) 64 12 (-2668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96757x1_3 : Sum (page 96757) 32 44 (-10331) := join (a:=32) (n:=32) (m:=12) (z:=(-7663)) (w:=(-2668)) p96757x1_2 p96757x2_3
private theorem p96757x0_3 : Sum (page 96757) 0 76 (-817) := join (a:=0) (n:=32) (m:=44) (z:=9514) (w:=(-10331)) p96757x0_1 p96757x1_3
private theorem r96757 : Mixed 96757 96758 := rect_one (certify (K:=132) (blocks:=76) (s:=(-502)) (t:=(-817)) (by decide +kernel) s96757x0_1 p96757x0_3 (by decide +kernel))
private theorem g96757 : Mixed 96758 96763 := from_sparse (skip_interval (n:=5) (w:=0x2038201202) (by decide +kernel))
private theorem s96763x0_1 : Sum (candidate 96763) 1 132 (-514) := checked (by decide +kernel)
private theorem p96763x0_1 : Sum (page 96763) 0 32 9521 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96763x1_2 : Sum (page 96763) 32 32 (-7669) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96763x2_3 : Sum (page 96763) 64 12 (-2657) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96763x1_3 : Sum (page 96763) 32 44 (-10326) := join (a:=32) (n:=32) (m:=12) (z:=(-7669)) (w:=(-2657)) p96763x1_2 p96763x2_3
private theorem p96763x0_3 : Sum (page 96763) 0 76 (-805) := join (a:=0) (n:=32) (m:=44) (z:=9521) (w:=(-10326)) p96763x0_1 p96763x1_3
private theorem r96763 : Mixed 96763 96764 := rect_one (certify (K:=132) (blocks:=76) (s:=(-514)) (t:=(-805)) (by decide +kernel) s96763x0_1 p96763x0_3 (by decide +kernel))
private theorem g96763 : Mixed 96764 96769 := from_sparse (skip_interval (n:=5) (w:=0xbd058080604) (by decide +kernel))
private theorem s96769x0_1 : Sum (candidate 96769) 1 132 (-537) := checked (by decide +kernel)
private theorem p96769x0_1 : Sum (page 96769) 0 32 9523 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96769x1_2 : Sum (page 96769) 32 32 (-7644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96769x2_3 : Sum (page 96769) 64 12 (-2661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96769x1_3 : Sum (page 96769) 32 44 (-10305) := join (a:=32) (n:=32) (m:=12) (z:=(-7644)) (w:=(-2661)) p96769x1_2 p96769x2_3
private theorem p96769x0_3 : Sum (page 96769) 0 76 (-782) := join (a:=0) (n:=32) (m:=44) (z:=9523) (w:=(-10305)) p96769x0_1 p96769x1_3
private theorem r96769 : Mixed 96769 96770 := rect_one (certify (K:=132) (blocks:=76) (s:=(-537)) (t:=(-782)) (by decide +kernel) s96769x0_1 p96769x0_3 (by decide +kernel))
private theorem g96769 : Mixed 96770 96779 := from_sparse (skip_interval (n:=9) (w:=0x20482032020e8100602) (by decide +kernel))
private theorem s96779x0_1 : Sum (candidate 96779) 1 132 (-498) := checked (by decide +kernel)
private theorem p96779x0_1 : Sum (page 96779) 0 32 9503 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96779x1_2 : Sum (page 96779) 32 32 (-7647) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96779x2_3 : Sum (page 96779) 64 12 (-2677) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96779x1_3 : Sum (page 96779) 32 44 (-10324) := join (a:=32) (n:=32) (m:=12) (z:=(-7647)) (w:=(-2677)) p96779x1_2 p96779x2_3
private theorem p96779x0_3 : Sum (page 96779) 0 76 (-821) := join (a:=0) (n:=32) (m:=44) (z:=9503) (w:=(-10324)) p96779x0_1 p96779x1_3
private theorem r96779 : Mixed 96779 96780 := rect_one (certify (K:=132) (blocks:=76) (s:=(-498)) (t:=(-821)) (by decide +kernel) s96779x0_1 p96779x0_3 (by decide +kernel))
private theorem g96779 : Mixed 96780 96787 := from_sparse (skip_interval (n:=7) (w:=0x80a10018082204) (by decide +kernel))
private theorem s96787x0_1 : Sum (candidate 96787) 1 132 (-537) := checked (by decide +kernel)
private theorem p96787x0_1 : Sum (page 96787) 0 32 9534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96787x1_2 : Sum (page 96787) 32 32 (-7641) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96787x2_3 : Sum (page 96787) 64 12 (-2675) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96787x1_3 : Sum (page 96787) 32 44 (-10316) := join (a:=32) (n:=32) (m:=12) (z:=(-7641)) (w:=(-2675)) p96787x1_2 p96787x2_3
private theorem p96787x0_3 : Sum (page 96787) 0 76 (-782) := join (a:=0) (n:=32) (m:=44) (z:=9534) (w:=(-10316)) p96787x0_1 p96787x1_3
private theorem r96787 : Mixed 96787 96788 := rect_one (certify (K:=132) (blocks:=76) (s:=(-537)) (t:=(-782)) (by decide +kernel) s96787x0_1 p96787x0_3 (by decide +kernel))
private theorem g96787 : Mixed 96788 96797 := from_sparse (skip_interval (n:=9) (w:=0x42880856084b8080604) (by decide +kernel))
private theorem s96797x0_1 : Sum (candidate 96797) 1 132 (-516) := checked (by decide +kernel)
private theorem p96797x0_1 : Sum (page 96797) 0 32 9515 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96797x1_2 : Sum (page 96797) 32 32 (-7634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96797x2_3 : Sum (page 96797) 64 12 (-2684) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96797x1_3 : Sum (page 96797) 32 44 (-10318) := join (a:=32) (n:=32) (m:=12) (z:=(-7634)) (w:=(-2684)) p96797x1_2 p96797x2_3
private theorem p96797x0_3 : Sum (page 96797) 0 76 (-803) := join (a:=0) (n:=32) (m:=44) (z:=9515) (w:=(-10318)) p96797x0_1 p96797x1_3
private theorem r96797 : Mixed 96797 96798 := rect_one (certify (K:=132) (blocks:=76) (s:=(-516)) (t:=(-803)) (by decide +kernel) s96797x0_1 p96797x0_3 (by decide +kernel))
private theorem g96797 : Mixed 96798 96799 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s96799x0_1 : Sum (candidate 96799) 1 132 (-535) := checked (by decide +kernel)
private theorem p96799x0_1 : Sum (page 96799) 0 32 9522 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96799x1_2 : Sum (page 96799) 32 32 (-7625) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96799x2_3 : Sum (page 96799) 64 12 (-2681) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96799x1_3 : Sum (page 96799) 32 44 (-10306) := join (a:=32) (n:=32) (m:=12) (z:=(-7625)) (w:=(-2681)) p96799x1_2 p96799x2_3
private theorem p96799x0_3 : Sum (page 96799) 0 76 (-784) := join (a:=0) (n:=32) (m:=44) (z:=9522) (w:=(-10306)) p96799x0_1 p96799x1_3
private theorem r96799 : Mixed 96799 96800 := rect_one (certify (K:=132) (blocks:=76) (s:=(-535)) (t:=(-784)) (by decide +kernel) s96799x0_1 p96799x0_3 (by decide +kernel))
private theorem g96799 : Mixed 96800 96821 := from_sparse (skip_interval (n:=21) (w:=0x4018080e10028081204058090608018080a04038080620) (by decide +kernel))
private theorem s96821x0_1 : Sum (candidate 96821) 1 132 (-489) := checked (by decide +kernel)
private theorem p96821x0_1 : Sum (page 96821) 0 32 9520 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96821x1_2 : Sum (page 96821) 32 32 (-7633) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96821x2_3 : Sum (page 96821) 64 12 (-2717) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96821x1_3 : Sum (page 96821) 32 44 (-10350) := join (a:=32) (n:=32) (m:=12) (z:=(-7633)) (w:=(-2717)) p96821x1_2 p96821x2_3
private theorem p96821x0_3 : Sum (page 96821) 0 76 (-830) := join (a:=0) (n:=32) (m:=44) (z:=9520) (w:=(-10350)) p96821x0_1 p96821x1_3
private theorem r96821 : Mixed 96821 96822 := rect_one (certify (K:=132) (blocks:=76) (s:=(-489)) (t:=(-830)) (by decide +kernel) s96821x0_1 p96821x0_3 (by decide +kernel))
private theorem g96821 : Mixed 96822 96823 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s96823x0_1 : Sum (candidate 96823) 1 132 (-496) := checked (by decide +kernel)
private theorem p96823x0_1 : Sum (page 96823) 0 32 9517 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96823x1_2 : Sum (page 96823) 32 32 (-7631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96823x2_3 : Sum (page 96823) 64 12 (-2709) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96823x1_3 : Sum (page 96823) 32 44 (-10340) := join (a:=32) (n:=32) (m:=12) (z:=(-7631)) (w:=(-2709)) p96823x1_2 p96823x2_3
private theorem p96823x0_3 : Sum (page 96823) 0 76 (-823) := join (a:=0) (n:=32) (m:=44) (z:=9517) (w:=(-10340)) p96823x0_1 p96823x1_3
private theorem r96823 : Mixed 96823 96824 := rect_one (certify (K:=132) (blocks:=76) (s:=(-496)) (t:=(-823)) (by decide +kernel) s96823x0_1 p96823x0_3 (by decide +kernel))
private theorem g96823 : Mixed 96824 96827 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s96827x0_1 : Sum (candidate 96827) 1 132 (-498) := checked (by decide +kernel)
private theorem p96827x0_1 : Sum (page 96827) 0 32 9515 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96827x1_2 : Sum (page 96827) 32 32 (-7625) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96827x2_3 : Sum (page 96827) 64 12 (-2711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96827x1_3 : Sum (page 96827) 32 44 (-10336) := join (a:=32) (n:=32) (m:=12) (z:=(-7625)) (w:=(-2711)) p96827x1_2 p96827x2_3
private theorem p96827x0_3 : Sum (page 96827) 0 76 (-821) := join (a:=0) (n:=32) (m:=44) (z:=9515) (w:=(-10336)) p96827x0_1 p96827x1_3
private theorem r96827 : Mixed 96827 96828 := rect_one (certify (K:=132) (blocks:=76) (s:=(-498)) (t:=(-821)) (by decide +kernel) s96827x0_1 p96827x0_3 (by decide +kernel))
private theorem g96827 : Mixed 96828 96847 := from_sparse (skip_interval (n:=19) (w:=0x80a0401808e208598080604028081640048084a04) (by decide +kernel))
private theorem s96847x0_1 : Sum (candidate 96847) 1 132 (-527) := checked (by decide +kernel)
private theorem p96847x0_1 : Sum (page 96847) 0 32 9483 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96847x1_2 : Sum (page 96847) 32 32 (-7561) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96847x2_3 : Sum (page 96847) 64 12 (-2714) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96847x1_3 : Sum (page 96847) 32 44 (-10275) := join (a:=32) (n:=32) (m:=12) (z:=(-7561)) (w:=(-2714)) p96847x1_2 p96847x2_3
private theorem p96847x0_3 : Sum (page 96847) 0 76 (-792) := join (a:=0) (n:=32) (m:=44) (z:=9483) (w:=(-10275)) p96847x0_1 p96847x1_3
private theorem r96847 : Mixed 96847 96848 := rect_one (certify (K:=132) (blocks:=76) (s:=(-527)) (t:=(-792)) (by decide +kernel) s96847x0_1 p96847x0_3 (by decide +kernel))
private theorem g96847 : Mixed 96848 96851 := from_sparse (skip_interval (n:=3) (w:=0x83610) (by decide +kernel))
private theorem s96851x0_1 : Sum (candidate 96851) 1 132 (-518) := checked (by decide +kernel)
private theorem p96851x0_1 : Sum (page 96851) 0 32 9496 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96851x1_2 : Sum (page 96851) 32 32 (-7586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96851x2_3 : Sum (page 96851) 64 12 (-2711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96851x1_3 : Sum (page 96851) 32 44 (-10297) := join (a:=32) (n:=32) (m:=12) (z:=(-7586)) (w:=(-2711)) p96851x1_2 p96851x2_3
private theorem p96851x0_3 : Sum (page 96851) 0 76 (-801) := join (a:=0) (n:=32) (m:=44) (z:=9496) (w:=(-10297)) p96851x0_1 p96851x1_3
private theorem r96851 : Mixed 96851 96852 := rect_one (certify (K:=132) (blocks:=76) (s:=(-518)) (t:=(-801)) (by decide +kernel) s96851x0_1 p96851x0_3 (by decide +kernel))
private theorem g96851 : Mixed 96852 96857 := from_sparse (skip_interval (n:=5) (w:=0x8018082e04) (by decide +kernel))
private theorem s96857x0_1 : Sum (candidate 96857) 1 132 (-523) := checked (by decide +kernel)
private theorem p96857x0_1 : Sum (page 96857) 0 32 9494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96857x1_2 : Sum (page 96857) 32 32 (-7577) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96857x2_3 : Sum (page 96857) 64 12 (-2713) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96857x1_3 : Sum (page 96857) 32 44 (-10290) := join (a:=32) (n:=32) (m:=12) (z:=(-7577)) (w:=(-2713)) p96857x1_2 p96857x2_3
private theorem p96857x0_3 : Sum (page 96857) 0 76 (-796) := join (a:=0) (n:=32) (m:=44) (z:=9494) (w:=(-10290)) p96857x0_1 p96857x1_3
private theorem r96857 : Mixed 96857 96858 := rect_one (certify (K:=132) (blocks:=76) (s:=(-523)) (t:=(-796)) (by decide +kernel) s96857x0_1 p96857x0_3 (by decide +kernel))
private theorem g96857 : Mixed 96858 96893 := from_sparse (skip_interval (n:=35) (w:=0x100602068200e02048102202098400602058103e020182092024e8101202028801a02018100e02) (by decide +kernel))
private theorem s96893x0_1 : Sum (candidate 96893) 1 132 (-478) := checked (by decide +kernel)
private theorem p96893x0_1 : Sum (page 96893) 0 32 9499 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96893x1_2 : Sum (page 96893) 32 32 (-7608) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96893x2_3 : Sum (page 96893) 64 12 (-2732) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96893x1_3 : Sum (page 96893) 32 44 (-10340) := join (a:=32) (n:=32) (m:=12) (z:=(-7608)) (w:=(-2732)) p96893x1_2 p96893x2_3
private theorem p96893x0_3 : Sum (page 96893) 0 76 (-841) := join (a:=0) (n:=32) (m:=44) (z:=9499) (w:=(-10340)) p96893x0_1 p96893x1_3
private theorem r96893 : Mixed 96893 96894 := rect_one (certify (K:=132) (blocks:=76) (s:=(-478)) (t:=(-841)) (by decide +kernel) s96893x0_1 p96893x0_3 (by decide +kernel))
private theorem g96893 : Mixed 96894 96907 := from_sparse (skip_interval (n:=13) (w:=0x202820360203810160201a000a02) (by decide +kernel))
private theorem s96907x0_1 : Sum (candidate 96907) 1 132 (-501) := checked (by decide +kernel)
private theorem p96907x0_1 : Sum (page 96907) 0 32 9482 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96907x1_2 : Sum (page 96907) 32 32 (-7585) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96907x2_3 : Sum (page 96907) 64 12 (-2715) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96907x1_3 : Sum (page 96907) 32 44 (-10300) := join (a:=32) (n:=32) (m:=12) (z:=(-7585)) (w:=(-2715)) p96907x1_2 p96907x2_3
private theorem p96907x0_3 : Sum (page 96907) 0 76 (-818) := join (a:=0) (n:=32) (m:=44) (z:=9482) (w:=(-10300)) p96907x0_1 p96907x1_3
private theorem r96907 : Mixed 96907 96908 := rect_one (certify (K:=132) (blocks:=76) (s:=(-501)) (t:=(-818)) (by decide +kernel) s96907x0_1 p96907x0_3 (by decide +kernel))
private theorem g96907 : Mixed 96908 96911 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s96911x0_1 : Sum (candidate 96911) 1 132 (-510) := checked (by decide +kernel)
private theorem p96911x0_1 : Sum (page 96911) 0 32 9492 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96911x1_2 : Sum (page 96911) 32 32 (-7587) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96911x2_3 : Sum (page 96911) 64 12 (-2714) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96911x1_3 : Sum (page 96911) 32 44 (-10301) := join (a:=32) (n:=32) (m:=12) (z:=(-7587)) (w:=(-2714)) p96911x1_2 p96911x2_3
private theorem p96911x0_3 : Sum (page 96911) 0 76 (-809) := join (a:=0) (n:=32) (m:=44) (z:=9492) (w:=(-10301)) p96911x0_1 p96911x1_3
private theorem r96911 : Mixed 96911 96912 := rect_one (certify (K:=132) (blocks:=76) (s:=(-510)) (t:=(-809)) (by decide +kernel) s96911x0_1 p96911x0_3 (by decide +kernel))
private theorem g96911 : Mixed 96912 96931 := from_sparse (skip_interval (n:=19) (w:=0x80e20018083204338081208098082204018098e10) (by decide +kernel))
private theorem s96931x0_1 : Sum (candidate 96931) 1 132 (-419) := checked (by decide +kernel)
private theorem p96931x0_1 : Sum (page 96931) 0 32 9412 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96931x1_2 : Sum (page 96931) 32 32 (-7619) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96931x2_3 : Sum (page 96931) 64 12 (-2693) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96931x1_3 : Sum (page 96931) 32 44 (-10312) := join (a:=32) (n:=32) (m:=12) (z:=(-7619)) (w:=(-2693)) p96931x1_2 p96931x2_3
private theorem p96931x0_3 : Sum (page 96931) 0 76 (-900) := join (a:=0) (n:=32) (m:=44) (z:=9412) (w:=(-10312)) p96931x0_1 p96931x1_3
private theorem r96931 : Mixed 96931 96932 := rect_one (certify (K:=132) (blocks:=76) (s:=(-419)) (t:=(-900)) (by decide +kernel) s96931x0_1 p96931x0_3 (by decide +kernel))
private theorem g96931 : Mixed 96932 96953 := from_sparse (skip_interval (n:=21) (w:=0x80180886040e8080610038081a04048083e08028080604) (by decide +kernel))
private theorem s96953x0_1 : Sum (candidate 96953) 1 132 (-371) := checked (by decide +kernel)
private theorem p96953x0_1 : Sum (page 96953) 0 32 9435 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96953x1_2 : Sum (page 96953) 32 32 (-7685) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96953x2_3 : Sum (page 96953) 64 12 (-2698) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96953x1_3 : Sum (page 96953) 32 44 (-10383) := join (a:=32) (n:=32) (m:=12) (z:=(-7685)) (w:=(-2698)) p96953x1_2 p96953x2_3
private theorem p96953x0_3 : Sum (page 96953) 0 76 (-948) := join (a:=0) (n:=32) (m:=44) (z:=9435) (w:=(-10383)) p96953x0_1 p96953x1_3
private theorem r96953 : Mixed 96953 96954 := rect_one (certify (K:=132) (blocks:=76) (s:=(-371)) (t:=(-948)) (by decide +kernel) s96953x0_1 p96953x0_3 (by decide +kernel))
private theorem g96953 : Mixed 96954 96959 := from_sparse (skip_interval (n:=5) (w:=0x2428100a02) (by decide +kernel))
private theorem s96959x0_1 : Sum (candidate 96959) 1 132 (-391) := checked (by decide +kernel)
private theorem p96959x0_1 : Sum (page 96959) 0 32 9450 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96959x1_2 : Sum (page 96959) 32 32 (-7676) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96959x2_3 : Sum (page 96959) 64 12 (-2702) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96959x1_3 : Sum (page 96959) 32 44 (-10378) := join (a:=32) (n:=32) (m:=12) (z:=(-7676)) (w:=(-2702)) p96959x1_2 p96959x2_3
private theorem p96959x0_3 : Sum (page 96959) 0 76 (-928) := join (a:=0) (n:=32) (m:=44) (z:=9450) (w:=(-10378)) p96959x0_1 p96959x1_3
private theorem r96959 : Mixed 96959 96960 := rect_one (certify (K:=132) (blocks:=76) (s:=(-391)) (t:=(-928)) (by decide +kernel) s96959x0_1 p96959x0_3 (by decide +kernel))
private theorem g96959 : Mixed 96960 96973 := from_sparse (skip_interval (n:=13) (w:=0x4188080608068080a04018085e40) (by decide +kernel))
private theorem s96973x0_1 : Sum (candidate 96973) 1 132 (-425) := checked (by decide +kernel)
private theorem p96973x0_1 : Sum (page 96973) 0 32 9530 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96973x1_2 : Sum (page 96973) 32 32 (-7708) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96973x2_3 : Sum (page 96973) 64 12 (-2716) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96973x1_3 : Sum (page 96973) 32 44 (-10424) := join (a:=32) (n:=32) (m:=12) (z:=(-7708)) (w:=(-2716)) p96973x1_2 p96973x2_3
private theorem p96973x0_3 : Sum (page 96973) 0 76 (-894) := join (a:=0) (n:=32) (m:=44) (z:=9530) (w:=(-10424)) p96973x0_1 p96973x1_3
private theorem r96973 : Mixed 96973 96974 := rect_one (certify (K:=132) (blocks:=76) (s:=(-425)) (t:=(-894)) (by decide +kernel) s96973x0_1 p96973x0_3 (by decide +kernel))
private theorem g96973 : Mixed 96974 96979 := from_sparse (skip_interval (n:=5) (w:=0x2128401202) (by decide +kernel))
private theorem s96979x0_1 : Sum (candidate 96979) 1 132 (-439) := checked (by decide +kernel)
private theorem p96979x0_1 : Sum (page 96979) 0 32 9530 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96979x1_2 : Sum (page 96979) 32 32 (-7692) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96979x2_3 : Sum (page 96979) 64 12 (-2718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96979x1_3 : Sum (page 96979) 32 44 (-10410) := join (a:=32) (n:=32) (m:=12) (z:=(-7692)) (w:=(-2718)) p96979x1_2 p96979x2_3
private theorem p96979x0_3 : Sum (page 96979) 0 76 (-880) := join (a:=0) (n:=32) (m:=44) (z:=9530) (w:=(-10410)) p96979x0_1 p96979x1_3
private theorem r96979 : Mixed 96979 96980 := rect_one (certify (K:=132) (blocks:=76) (s:=(-439)) (t:=(-880)) (by decide +kernel) s96979x0_1 p96979x0_3 (by decide +kernel))
private theorem g96979 : Mixed 96980 96989 := from_sparse (skip_interval (n:=9) (w:=0x4018080a08928080604) (by decide +kernel))
private theorem s96989x0_1 : Sum (candidate 96989) 1 132 (-475) := checked (by decide +kernel)
private theorem p96989x0_1 : Sum (page 96989) 0 32 9541 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96989x1_2 : Sum (page 96989) 32 32 (-7674) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96989x2_3 : Sum (page 96989) 64 12 (-2711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96989x1_3 : Sum (page 96989) 32 44 (-10385) := join (a:=32) (n:=32) (m:=12) (z:=(-7674)) (w:=(-2711)) p96989x1_2 p96989x2_3
private theorem p96989x0_3 : Sum (page 96989) 0 76 (-844) := join (a:=0) (n:=32) (m:=44) (z:=9541) (w:=(-10385)) p96989x0_1 p96989x1_3
private theorem r96989 : Mixed 96989 96990 := rect_one (certify (K:=132) (blocks:=76) (s:=(-475)) (t:=(-844)) (by decide +kernel) s96989x0_1 p96989x0_3 (by decide +kernel))
private theorem g96989 : Mixed 96990 96997 := from_sparse (skip_interval (n:=7) (w:=0x100a02048802e02) (by decide +kernel))
private theorem s96997x0_1 : Sum (candidate 96997) 1 132 (-485) := checked (by decide +kernel)
private theorem p96997x0_1 : Sum (page 96997) 0 32 9563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96997x1_2 : Sum (page 96997) 32 32 (-7698) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96997x2_3 : Sum (page 96997) 64 12 (-2699) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p96997x1_3 : Sum (page 96997) 32 44 (-10397) := join (a:=32) (n:=32) (m:=12) (z:=(-7698)) (w:=(-2699)) p96997x1_2 p96997x2_3
private theorem p96997x0_3 : Sum (page 96997) 0 76 (-834) := join (a:=0) (n:=32) (m:=44) (z:=9563) (w:=(-10397)) p96997x0_1 p96997x1_3
private theorem r96997 : Mixed 96997 96998 := rect_one (certify (K:=132) (blocks:=76) (s:=(-485)) (t:=(-834)) (by decide +kernel) s96997x0_1 p96997x0_3 (by decide +kernel))
private theorem g96997 : Mixed 96998 97001 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s97001x0_1 : Sum (candidate 97001) 1 132 (-487) := checked (by decide +kernel)
private theorem p97001x0_1 : Sum (page 97001) 0 32 9548 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97001x1_2 : Sum (page 97001) 32 32 (-7690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97001x2_3 : Sum (page 97001) 64 12 (-2690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97001x1_3 : Sum (page 97001) 32 44 (-10380) := join (a:=32) (n:=32) (m:=12) (z:=(-7690)) (w:=(-2690)) p97001x1_2 p97001x2_3
private theorem p97001x0_3 : Sum (page 97001) 0 76 (-832) := join (a:=0) (n:=32) (m:=44) (z:=9548) (w:=(-10380)) p97001x0_1 p97001x1_3
private theorem r97001 : Mixed 97001 97002 := rect_one (certify (K:=132) (blocks:=76) (s:=(-487)) (t:=(-832)) (by decide +kernel) s97001x0_1 p97001x0_3 (by decide +kernel))
private theorem g97001 : Mixed 97002 97003 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s97003x0_1 : Sum (candidate 97003) 1 132 (-476) := checked (by decide +kernel)
private theorem p97003x0_1 : Sum (page 97003) 0 32 9533 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97003x1_2 : Sum (page 97003) 32 32 (-7685) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97003x2_3 : Sum (page 97003) 64 12 (-2691) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97003x1_3 : Sum (page 97003) 32 44 (-10376) := join (a:=32) (n:=32) (m:=12) (z:=(-7685)) (w:=(-2691)) p97003x1_2 p97003x2_3
private theorem p97003x0_3 : Sum (page 97003) 0 76 (-843) := join (a:=0) (n:=32) (m:=44) (z:=9533) (w:=(-10376)) p97003x0_1 p97003x1_3
private theorem r97003 : Mixed 97003 97004 := rect_one (certify (K:=132) (blocks:=76) (s:=(-476)) (t:=(-843)) (by decide +kernel) s97003x0_1 p97003x0_3 (by decide +kernel))
private theorem g97003 : Mixed 97004 97007 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s97007x0_1 : Sum (candidate 97007) 1 132 (-471) := checked (by decide +kernel)
private theorem p97007x0_1 : Sum (page 97007) 0 32 9522 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97007x1_2 : Sum (page 97007) 32 32 (-7687) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97007x2_3 : Sum (page 97007) 64 12 (-2683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97007x1_3 : Sum (page 97007) 32 44 (-10370) := join (a:=32) (n:=32) (m:=12) (z:=(-7687)) (w:=(-2683)) p97007x1_2 p97007x2_3
private theorem p97007x0_3 : Sum (page 97007) 0 76 (-848) := join (a:=0) (n:=32) (m:=44) (z:=9522) (w:=(-10370)) p97007x0_1 p97007x1_3
private theorem r97007 : Mixed 97007 97008 := rect_one (certify (K:=132) (blocks:=76) (s:=(-471)) (t:=(-848)) (by decide +kernel) s97007x0_1 p97007x0_3 (by decide +kernel))
private theorem g97007 : Mixed 97008 97021 := from_sparse (skip_interval (n:=13) (w:=0x4068080608028080e040d8081610) (by decide +kernel))
private theorem s97021x0_1 : Sum (candidate 97021) 1 132 (-445) := checked (by decide +kernel)
private theorem p97021x0_1 : Sum (page 97021) 0 32 9445 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97021x1_2 : Sum (page 97021) 32 32 (-7634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97021x2_3 : Sum (page 97021) 64 12 (-2685) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97021x1_3 : Sum (page 97021) 32 44 (-10319) := join (a:=32) (n:=32) (m:=12) (z:=(-7634)) (w:=(-2685)) p97021x1_2 p97021x2_3
private theorem p97021x0_3 : Sum (page 97021) 0 76 (-874) := join (a:=0) (n:=32) (m:=44) (z:=9445) (w:=(-10319)) p97021x0_1 p97021x1_3
private theorem r97021 : Mixed 97021 97022 := rect_one (certify (K:=132) (blocks:=76) (s:=(-445)) (t:=(-874)) (by decide +kernel) s97021x0_1 p97021x0_3 (by decide +kernel))
private theorem g97021 : Mixed 97022 97039 := from_sparse (skip_interval (n:=17) (w:=0x20b8100602098201602048100e020cc000602) (by decide +kernel))
private theorem s97039x0_1 : Sum (candidate 97039) 1 132 (-489) := checked (by decide +kernel)
private theorem p97039x0_1 : Sum (page 97039) 0 32 9464 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97039x1_2 : Sum (page 97039) 32 32 (-7614) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97039x2_3 : Sum (page 97039) 64 12 (-2680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97039x1_3 : Sum (page 97039) 32 44 (-10294) := join (a:=32) (n:=32) (m:=12) (z:=(-7614)) (w:=(-2680)) p97039x1_2 p97039x2_3
private theorem p97039x0_3 : Sum (page 97039) 0 76 (-830) := join (a:=0) (n:=32) (m:=44) (z:=9464) (w:=(-10294)) p97039x0_1 p97039x1_3
private theorem r97039 : Mixed 97039 97040 := rect_one (certify (K:=132) (blocks:=76) (s:=(-489)) (t:=(-830)) (by decide +kernel) s97039x0_1 p97039x0_3 (by decide +kernel))
private theorem g97039 : Mixed 97040 97073 := from_sparse (skip_interval (n:=33) (w:=0x100180a36043880836080e808ca04018088e2002808060412808d608048080a041a8080610) (by decide +kernel))
private theorem s97073x0_1 : Sum (candidate 97073) 1 132 (-469) := checked (by decide +kernel)
private theorem p97073x0_1 : Sum (page 97073) 0 32 9480 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97073x1_2 : Sum (page 97073) 32 32 (-7640) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97073x2_3 : Sum (page 97073) 64 12 (-2690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97073x1_3 : Sum (page 97073) 32 44 (-10330) := join (a:=32) (n:=32) (m:=12) (z:=(-7640)) (w:=(-2690)) p97073x1_2 p97073x2_3
private theorem p97073x0_3 : Sum (page 97073) 0 76 (-850) := join (a:=0) (n:=32) (m:=44) (z:=9480) (w:=(-10330)) p97073x0_1 p97073x1_3
private theorem r97073 : Mixed 97073 97074 := rect_one (certify (K:=132) (blocks:=76) (s:=(-469)) (t:=(-850)) (by decide +kernel) s97073x0_1 p97073x0_3 (by decide +kernel))
private theorem g97073 : Mixed 97074 97081 := from_sparse (skip_interval (n:=7) (w:=0x218202018103202) (by decide +kernel))
private theorem s97081x0_1 : Sum (candidate 97081) 1 132 (-468) := checked (by decide +kernel)
private theorem p97081x0_1 : Sum (page 97081) 0 32 9500 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97081x1_2 : Sum (page 97081) 32 32 (-7659) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97081x2_3 : Sum (page 97081) 64 12 (-2692) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97081x1_3 : Sum (page 97081) 32 44 (-10351) := join (a:=32) (n:=32) (m:=12) (z:=(-7659)) (w:=(-2692)) p97081x1_2 p97081x2_3
private theorem p97081x0_3 : Sum (page 97081) 0 76 (-851) := join (a:=0) (n:=32) (m:=44) (z:=9500) (w:=(-10351)) p97081x0_1 p97081x1_3
private theorem r97081 : Mixed 97081 97082 := rect_one (certify (K:=132) (blocks:=76) (s:=(-468)) (t:=(-851)) (by decide +kernel) s97081x0_1 p97081x0_3 (by decide +kernel))
private theorem g97081 : Mixed 97082 97103 := from_sparse (skip_interval (n:=21) (w:=0x204810b2020382006024b8109e02019002202028101202) (by decide +kernel))
private theorem s97103x0_1 : Sum (candidate 97103) 1 132 (-487) := checked (by decide +kernel)
private theorem p97103x0_1 : Sum (page 97103) 0 32 9489 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97103x1_2 : Sum (page 97103) 32 32 (-7648) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97103x2_3 : Sum (page 97103) 64 12 (-2673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97103x1_3 : Sum (page 97103) 32 44 (-10321) := join (a:=32) (n:=32) (m:=12) (z:=(-7648)) (w:=(-2673)) p97103x1_2 p97103x2_3
private theorem p97103x0_3 : Sum (page 97103) 0 76 (-832) := join (a:=0) (n:=32) (m:=44) (z:=9489) (w:=(-10321)) p97103x0_1 p97103x1_3
private theorem r97103 : Mixed 97103 97104 := rect_one (certify (K:=132) (blocks:=76) (s:=(-487)) (t:=(-832)) (by decide +kernel) s97103x0_1 p97103x0_3 (by decide +kernel))
private theorem g97103 : Mixed 97104 97117 := from_sparse (skip_interval (n:=13) (w:=0x40280806080380a1a04018080a10) (by decide +kernel))
private theorem s97117x0_1 : Sum (candidate 97117) 1 132 (-485) := checked (by decide +kernel)
private theorem p97117x0_1 : Sum (page 97117) 0 32 9491 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97117x1_2 : Sum (page 97117) 32 32 (-7661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97117x2_3 : Sum (page 97117) 64 12 (-2664) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97117x1_3 : Sum (page 97117) 32 44 (-10325) := join (a:=32) (n:=32) (m:=12) (z:=(-7661)) (w:=(-2664)) p97117x1_2 p97117x2_3
private theorem p97117x0_3 : Sum (page 97117) 0 76 (-834) := join (a:=0) (n:=32) (m:=44) (z:=9491) (w:=(-10325)) p97117x0_1 p97117x1_3
private theorem r97117 : Mixed 97117 97118 := rect_one (certify (K:=132) (blocks:=76) (s:=(-485)) (t:=(-834)) (by decide +kernel) s97117x0_1 p97117x0_3 (by decide +kernel))
private theorem g97117 : Mixed 97118 97127 := from_sparse (skip_interval (n:=9) (w:=0x2018101a0208880a202) (by decide +kernel))
private theorem s97127x0_1 : Sum (candidate 97127) 1 132 (-462) := checked (by decide +kernel)
private theorem p97127x0_1 : Sum (page 97127) 0 32 9490 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97127x1_2 : Sum (page 97127) 32 32 (-7676) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97127x2_3 : Sum (page 97127) 64 12 (-2671) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97127x1_3 : Sum (page 97127) 32 44 (-10347) := join (a:=32) (n:=32) (m:=12) (z:=(-7676)) (w:=(-2671)) p97127x1_2 p97127x2_3
private theorem p97127x0_3 : Sum (page 97127) 0 76 (-857) := join (a:=0) (n:=32) (m:=44) (z:=9490) (w:=(-10347)) p97127x0_1 p97127x1_3
private theorem r97127 : Mixed 97127 97128 := rect_one (certify (K:=132) (blocks:=76) (s:=(-462)) (t:=(-857)) (by decide +kernel) s97127x0_1 p97127x0_3 (by decide +kernel))
private theorem g97127 : Mixed 97128 97151 := from_sparse (skip_interval (n:=23) (w:=0x80604098080a08018081604038081210028091204018082e08) (by decide +kernel))
private theorem s97151x0_1 : Sum (candidate 97151) 1 132 (-473) := checked (by decide +kernel)
private theorem p97151x0_1 : Sum (page 97151) 0 32 9489 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97151x1_2 : Sum (page 97151) 32 32 (-7683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97151x2_3 : Sum (page 97151) 64 12 (-2652) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97151x1_3 : Sum (page 97151) 32 44 (-10335) := join (a:=32) (n:=32) (m:=12) (z:=(-7683)) (w:=(-2652)) p97151x1_2 p97151x2_3
private theorem p97151x0_3 : Sum (page 97151) 0 76 (-846) := join (a:=0) (n:=32) (m:=44) (z:=9489) (w:=(-10335)) p97151x0_1 p97151x1_3
private theorem r97151 : Mixed 97151 97152 := rect_one (certify (K:=132) (blocks:=76) (s:=(-473)) (t:=(-846)) (by decide +kernel) s97151x0_1 p97151x0_3 (by decide +kernel))
private theorem g97151 : Mixed 97152 97157 := from_sparse (skip_interval (n:=5) (w:=0x4048080e80) (by decide +kernel))
private theorem s97157x0_1 : Sum (candidate 97157) 1 132 (-470) := checked (by decide +kernel)
private theorem p97157x0_1 : Sum (page 97157) 0 32 9501 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97157x1_2 : Sum (page 97157) 32 32 (-7686) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97157x2_3 : Sum (page 97157) 64 12 (-2664) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97157x1_3 : Sum (page 97157) 32 44 (-10350) := join (a:=32) (n:=32) (m:=12) (z:=(-7686)) (w:=(-2664)) p97157x1_2 p97157x2_3
private theorem p97157x0_3 : Sum (page 97157) 0 76 (-849) := join (a:=0) (n:=32) (m:=44) (z:=9501) (w:=(-10350)) p97157x0_1 p97157x1_3
private theorem r97157 : Mixed 97157 97158 := rect_one (certify (K:=132) (blocks:=76) (s:=(-470)) (t:=(-849)) (by decide +kernel) s97157x0_1 p97157x0_3 (by decide +kernel))
private theorem g97157 : Mixed 97158 97159 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s97159x0_1 : Sum (candidate 97159) 1 132 (-465) := checked (by decide +kernel)
private theorem p97159x0_1 : Sum (page 97159) 0 32 9502 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97159x1_2 : Sum (page 97159) 32 32 (-7693) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97159x2_3 : Sum (page 97159) 64 12 (-2663) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p97159x1_3 : Sum (page 97159) 32 44 (-10356) := join (a:=32) (n:=32) (m:=12) (z:=(-7693)) (w:=(-2663)) p97159x1_2 p97159x2_3
private theorem p97159x0_3 : Sum (page 97159) 0 76 (-854) := join (a:=0) (n:=32) (m:=44) (z:=9502) (w:=(-10356)) p97159x0_1 p97159x1_3
private theorem r97159 : Mixed 97159 97160 := rect_one (certify (K:=132) (blocks:=76) (s:=(-465)) (t:=(-854)) (by decide +kernel) s97159x0_1 p97159x0_3 (by decide +kernel))
private theorem g97159 : Mixed 97160 97169 := from_sparse (skip_interval (n:=9) (w:=0x10018080a04248080608) (by decide +kernel))
private theorem h0_1 : Mixed 96601 96602 := r96601
private theorem h1_2 : Mixed 96602 96643 := g96601
private theorem h2_3 : Mixed 96643 96644 := r96643
private theorem h1_3 : Mixed 96602 96644 := mixed_join (b:=96643) h1_2 h2_3
private theorem h0_3 : Mixed 96601 96644 := mixed_join (b:=96602) h0_1 h1_3
private theorem h3_4 : Mixed 96644 96661 := g96643
private theorem h4_5 : Mixed 96661 96662 := r96661
private theorem h5_6 : Mixed 96662 96667 := g96661
private theorem h4_6 : Mixed 96661 96667 := mixed_join (b:=96662) h4_5 h5_6
private theorem h3_6 : Mixed 96644 96667 := mixed_join (b:=96661) h3_4 h4_6
private theorem h0_6 : Mixed 96601 96667 := mixed_join (b:=96644) h0_3 h3_6
private theorem h6_7 : Mixed 96667 96668 := r96667
private theorem h7_8 : Mixed 96668 96671 := g96667
private theorem h8_9 : Mixed 96671 96672 := r96671
private theorem h7_9 : Mixed 96668 96672 := mixed_join (b:=96671) h7_8 h8_9
private theorem h6_9 : Mixed 96667 96672 := mixed_join (b:=96668) h6_7 h7_9
private theorem h9_10 : Mixed 96672 96697 := g96671
private theorem h10_11 : Mixed 96697 96698 := r96697
private theorem h11_12 : Mixed 96698 96703 := g96697
private theorem h10_12 : Mixed 96697 96703 := mixed_join (b:=96698) h10_11 h11_12
private theorem h9_12 : Mixed 96672 96703 := mixed_join (b:=96697) h9_10 h10_12
private theorem h6_12 : Mixed 96667 96703 := mixed_join (b:=96672) h6_9 h9_12
private theorem h0_12 : Mixed 96601 96703 := mixed_join (b:=96667) h0_6 h6_12
private theorem h12_13 : Mixed 96703 96704 := r96703
private theorem h13_14 : Mixed 96704 96721 := g96703
private theorem h14_15 : Mixed 96721 96722 := r96721
private theorem h13_15 : Mixed 96704 96722 := mixed_join (b:=96721) h13_14 h14_15
private theorem h12_15 : Mixed 96703 96722 := mixed_join (b:=96704) h12_13 h13_15
private theorem h15_16 : Mixed 96722 96731 := g96721
private theorem h16_17 : Mixed 96731 96732 := r96731
private theorem h17_18 : Mixed 96732 96737 := g96731
private theorem h16_18 : Mixed 96731 96737 := mixed_join (b:=96732) h16_17 h17_18
private theorem h15_18 : Mixed 96722 96737 := mixed_join (b:=96731) h15_16 h16_18
private theorem h12_18 : Mixed 96703 96737 := mixed_join (b:=96722) h12_15 h15_18
private theorem h18_19 : Mixed 96737 96738 := r96737
private theorem h19_20 : Mixed 96738 96739 := g96737
private theorem h20_21 : Mixed 96739 96740 := r96739
private theorem h19_21 : Mixed 96738 96740 := mixed_join (b:=96739) h19_20 h20_21
private theorem h18_21 : Mixed 96737 96740 := mixed_join (b:=96738) h18_19 h19_21
private theorem h21_22 : Mixed 96740 96749 := g96739
private theorem h22_23 : Mixed 96749 96750 := r96749
private theorem h23_24 : Mixed 96750 96757 := g96749
private theorem h22_24 : Mixed 96749 96757 := mixed_join (b:=96750) h22_23 h23_24
private theorem h21_24 : Mixed 96740 96757 := mixed_join (b:=96749) h21_22 h22_24
private theorem h18_24 : Mixed 96737 96757 := mixed_join (b:=96740) h18_21 h21_24
private theorem h12_24 : Mixed 96703 96757 := mixed_join (b:=96737) h12_18 h18_24
private theorem h0_24 : Mixed 96601 96757 := mixed_join (b:=96703) h0_12 h12_24
private theorem h24_25 : Mixed 96757 96758 := r96757
private theorem h25_26 : Mixed 96758 96763 := g96757
private theorem h26_27 : Mixed 96763 96764 := r96763
private theorem h25_27 : Mixed 96758 96764 := mixed_join (b:=96763) h25_26 h26_27
private theorem h24_27 : Mixed 96757 96764 := mixed_join (b:=96758) h24_25 h25_27
private theorem h27_28 : Mixed 96764 96769 := g96763
private theorem h28_29 : Mixed 96769 96770 := r96769
private theorem h29_30 : Mixed 96770 96779 := g96769
private theorem h28_30 : Mixed 96769 96779 := mixed_join (b:=96770) h28_29 h29_30
private theorem h27_30 : Mixed 96764 96779 := mixed_join (b:=96769) h27_28 h28_30
private theorem h24_30 : Mixed 96757 96779 := mixed_join (b:=96764) h24_27 h27_30
private theorem h30_31 : Mixed 96779 96780 := r96779
private theorem h31_32 : Mixed 96780 96787 := g96779
private theorem h32_33 : Mixed 96787 96788 := r96787
private theorem h31_33 : Mixed 96780 96788 := mixed_join (b:=96787) h31_32 h32_33
private theorem h30_33 : Mixed 96779 96788 := mixed_join (b:=96780) h30_31 h31_33
private theorem h33_34 : Mixed 96788 96797 := g96787
private theorem h34_35 : Mixed 96797 96798 := r96797
private theorem h35_36 : Mixed 96798 96799 := g96797
private theorem h34_36 : Mixed 96797 96799 := mixed_join (b:=96798) h34_35 h35_36
private theorem h33_36 : Mixed 96788 96799 := mixed_join (b:=96797) h33_34 h34_36
private theorem h30_36 : Mixed 96779 96799 := mixed_join (b:=96788) h30_33 h33_36
private theorem h24_36 : Mixed 96757 96799 := mixed_join (b:=96779) h24_30 h30_36
private theorem h36_37 : Mixed 96799 96800 := r96799
private theorem h37_38 : Mixed 96800 96821 := g96799
private theorem h38_39 : Mixed 96821 96822 := r96821
private theorem h37_39 : Mixed 96800 96822 := mixed_join (b:=96821) h37_38 h38_39
private theorem h36_39 : Mixed 96799 96822 := mixed_join (b:=96800) h36_37 h37_39
private theorem h39_40 : Mixed 96822 96823 := g96821
private theorem h40_41 : Mixed 96823 96824 := r96823
private theorem h41_42 : Mixed 96824 96827 := g96823
private theorem h40_42 : Mixed 96823 96827 := mixed_join (b:=96824) h40_41 h41_42
private theorem h39_42 : Mixed 96822 96827 := mixed_join (b:=96823) h39_40 h40_42
private theorem h36_42 : Mixed 96799 96827 := mixed_join (b:=96822) h36_39 h39_42
private theorem h42_43 : Mixed 96827 96828 := r96827
private theorem h43_44 : Mixed 96828 96847 := g96827
private theorem h44_45 : Mixed 96847 96848 := r96847
private theorem h43_45 : Mixed 96828 96848 := mixed_join (b:=96847) h43_44 h44_45
private theorem h42_45 : Mixed 96827 96848 := mixed_join (b:=96828) h42_43 h43_45
private theorem h45_46 : Mixed 96848 96851 := g96847
private theorem h46_47 : Mixed 96851 96852 := r96851
private theorem h47_48 : Mixed 96852 96857 := g96851
private theorem h46_48 : Mixed 96851 96857 := mixed_join (b:=96852) h46_47 h47_48
private theorem h45_48 : Mixed 96848 96857 := mixed_join (b:=96851) h45_46 h46_48
private theorem h42_48 : Mixed 96827 96857 := mixed_join (b:=96848) h42_45 h45_48
private theorem h36_48 : Mixed 96799 96857 := mixed_join (b:=96827) h36_42 h42_48
private theorem h24_48 : Mixed 96757 96857 := mixed_join (b:=96799) h24_36 h36_48
private theorem h0_48 : Mixed 96601 96857 := mixed_join (b:=96757) h0_24 h24_48
private theorem h48_49 : Mixed 96857 96858 := r96857
private theorem h49_50 : Mixed 96858 96893 := g96857
private theorem h50_51 : Mixed 96893 96894 := r96893
private theorem h49_51 : Mixed 96858 96894 := mixed_join (b:=96893) h49_50 h50_51
private theorem h48_51 : Mixed 96857 96894 := mixed_join (b:=96858) h48_49 h49_51
private theorem h51_52 : Mixed 96894 96907 := g96893
private theorem h52_53 : Mixed 96907 96908 := r96907
private theorem h53_54 : Mixed 96908 96911 := g96907
private theorem h52_54 : Mixed 96907 96911 := mixed_join (b:=96908) h52_53 h53_54
private theorem h51_54 : Mixed 96894 96911 := mixed_join (b:=96907) h51_52 h52_54
private theorem h48_54 : Mixed 96857 96911 := mixed_join (b:=96894) h48_51 h51_54
private theorem h54_55 : Mixed 96911 96912 := r96911
private theorem h55_56 : Mixed 96912 96931 := g96911
private theorem h56_57 : Mixed 96931 96932 := r96931
private theorem h55_57 : Mixed 96912 96932 := mixed_join (b:=96931) h55_56 h56_57
private theorem h54_57 : Mixed 96911 96932 := mixed_join (b:=96912) h54_55 h55_57
private theorem h57_58 : Mixed 96932 96953 := g96931
private theorem h58_59 : Mixed 96953 96954 := r96953
private theorem h59_60 : Mixed 96954 96959 := g96953
private theorem h58_60 : Mixed 96953 96959 := mixed_join (b:=96954) h58_59 h59_60
private theorem h57_60 : Mixed 96932 96959 := mixed_join (b:=96953) h57_58 h58_60
private theorem h54_60 : Mixed 96911 96959 := mixed_join (b:=96932) h54_57 h57_60
private theorem h48_60 : Mixed 96857 96959 := mixed_join (b:=96911) h48_54 h54_60
private theorem h60_61 : Mixed 96959 96960 := r96959
private theorem h61_62 : Mixed 96960 96973 := g96959
private theorem h62_63 : Mixed 96973 96974 := r96973
private theorem h61_63 : Mixed 96960 96974 := mixed_join (b:=96973) h61_62 h62_63
private theorem h60_63 : Mixed 96959 96974 := mixed_join (b:=96960) h60_61 h61_63
private theorem h63_64 : Mixed 96974 96979 := g96973
private theorem h64_65 : Mixed 96979 96980 := r96979
private theorem h65_66 : Mixed 96980 96989 := g96979
private theorem h64_66 : Mixed 96979 96989 := mixed_join (b:=96980) h64_65 h65_66
private theorem h63_66 : Mixed 96974 96989 := mixed_join (b:=96979) h63_64 h64_66
private theorem h60_66 : Mixed 96959 96989 := mixed_join (b:=96974) h60_63 h63_66
private theorem h66_67 : Mixed 96989 96990 := r96989
private theorem h67_68 : Mixed 96990 96997 := g96989
private theorem h68_69 : Mixed 96997 96998 := r96997
private theorem h67_69 : Mixed 96990 96998 := mixed_join (b:=96997) h67_68 h68_69
private theorem h66_69 : Mixed 96989 96998 := mixed_join (b:=96990) h66_67 h67_69
private theorem h69_70 : Mixed 96998 97001 := g96997
private theorem h70_71 : Mixed 97001 97002 := r97001
private theorem h71_72 : Mixed 97002 97003 := g97001
private theorem h70_72 : Mixed 97001 97003 := mixed_join (b:=97002) h70_71 h71_72
private theorem h69_72 : Mixed 96998 97003 := mixed_join (b:=97001) h69_70 h70_72
private theorem h66_72 : Mixed 96989 97003 := mixed_join (b:=96998) h66_69 h69_72
private theorem h60_72 : Mixed 96959 97003 := mixed_join (b:=96989) h60_66 h66_72
private theorem h48_72 : Mixed 96857 97003 := mixed_join (b:=96959) h48_60 h60_72
private theorem h72_73 : Mixed 97003 97004 := r97003
private theorem h73_74 : Mixed 97004 97007 := g97003
private theorem h74_75 : Mixed 97007 97008 := r97007
private theorem h73_75 : Mixed 97004 97008 := mixed_join (b:=97007) h73_74 h74_75
private theorem h72_75 : Mixed 97003 97008 := mixed_join (b:=97004) h72_73 h73_75
private theorem h75_76 : Mixed 97008 97021 := g97007
private theorem h76_77 : Mixed 97021 97022 := r97021
private theorem h77_78 : Mixed 97022 97039 := g97021
private theorem h76_78 : Mixed 97021 97039 := mixed_join (b:=97022) h76_77 h77_78
private theorem h75_78 : Mixed 97008 97039 := mixed_join (b:=97021) h75_76 h76_78
private theorem h72_78 : Mixed 97003 97039 := mixed_join (b:=97008) h72_75 h75_78
private theorem h78_79 : Mixed 97039 97040 := r97039
private theorem h79_80 : Mixed 97040 97073 := g97039
private theorem h80_81 : Mixed 97073 97074 := r97073
private theorem h79_81 : Mixed 97040 97074 := mixed_join (b:=97073) h79_80 h80_81
private theorem h78_81 : Mixed 97039 97074 := mixed_join (b:=97040) h78_79 h79_81
private theorem h81_82 : Mixed 97074 97081 := g97073
private theorem h82_83 : Mixed 97081 97082 := r97081
private theorem h83_84 : Mixed 97082 97103 := g97081
private theorem h82_84 : Mixed 97081 97103 := mixed_join (b:=97082) h82_83 h83_84
private theorem h81_84 : Mixed 97074 97103 := mixed_join (b:=97081) h81_82 h82_84
private theorem h78_84 : Mixed 97039 97103 := mixed_join (b:=97074) h78_81 h81_84
private theorem h72_84 : Mixed 97003 97103 := mixed_join (b:=97039) h72_78 h78_84
private theorem h84_85 : Mixed 97103 97104 := r97103
private theorem h85_86 : Mixed 97104 97117 := g97103
private theorem h86_87 : Mixed 97117 97118 := r97117
private theorem h85_87 : Mixed 97104 97118 := mixed_join (b:=97117) h85_86 h86_87
private theorem h84_87 : Mixed 97103 97118 := mixed_join (b:=97104) h84_85 h85_87
private theorem h87_88 : Mixed 97118 97127 := g97117
private theorem h88_89 : Mixed 97127 97128 := r97127
private theorem h89_90 : Mixed 97128 97151 := g97127
private theorem h88_90 : Mixed 97127 97151 := mixed_join (b:=97128) h88_89 h89_90
private theorem h87_90 : Mixed 97118 97151 := mixed_join (b:=97127) h87_88 h88_90
private theorem h84_90 : Mixed 97103 97151 := mixed_join (b:=97118) h84_87 h87_90
private theorem h90_91 : Mixed 97151 97152 := r97151
private theorem h91_92 : Mixed 97152 97157 := g97151
private theorem h92_93 : Mixed 97157 97158 := r97157
private theorem h91_93 : Mixed 97152 97158 := mixed_join (b:=97157) h91_92 h92_93
private theorem h90_93 : Mixed 97151 97158 := mixed_join (b:=97152) h90_91 h91_93
private theorem h93_94 : Mixed 97158 97159 := g97157
private theorem h94_95 : Mixed 97159 97160 := r97159
private theorem h95_96 : Mixed 97160 97169 := g97159
private theorem h94_96 : Mixed 97159 97169 := mixed_join (b:=97160) h94_95 h95_96
private theorem h93_96 : Mixed 97158 97169 := mixed_join (b:=97159) h93_94 h94_96
private theorem h90_96 : Mixed 97151 97169 := mixed_join (b:=97158) h90_93 h93_96
private theorem h84_96 : Mixed 97103 97169 := mixed_join (b:=97151) h84_90 h90_96
private theorem h72_96 : Mixed 97003 97169 := mixed_join (b:=97103) h72_84 h84_96
private theorem h48_96 : Mixed 96857 97169 := mixed_join (b:=97003) h48_72 h72_96
private theorem h0_96 : Mixed 96601 97169 := mixed_join (b:=96857) h0_48 h48_96
public theorem rows : Mixed 96601 97169 := h0_96
end ButheNumeric.Rect.RectGroup196
