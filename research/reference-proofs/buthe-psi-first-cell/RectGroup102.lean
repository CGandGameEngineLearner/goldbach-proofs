module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup102
private theorem s46589x0_1 : Sum (candidate 46589) 1 192 494 := checked (by decide +kernel)
private theorem p46589x0_1 : Sum (page 46589) 0 32 19792 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46589x1_2 : Sum (page 46589) 32 32 (-15939) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46589x0_2 : Sum (page 46589) 0 64 3853 := join (a:=0) (n:=32) (m:=32) (z:=19792) (w:=(-15939)) p46589x0_1 p46589x1_2
private theorem p46589x2_3 : Sum (page 46589) 64 32 (-20283) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46589x3_4 : Sum (page 46589) 96 13 19393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46589x2_4 : Sum (page 46589) 64 45 (-890) := join (a:=64) (n:=32) (m:=13) (z:=(-20283)) (w:=19393) p46589x2_3 p46589x3_4
private theorem p46589x0_4 : Sum (page 46589) 0 109 2963 := join (a:=0) (n:=64) (m:=45) (z:=3853) (w:=(-890)) p46589x0_2 p46589x2_4
private theorem r46589 : Mixed 46589 46590 := rect_one (certify (K:=192) (blocks:=109) (s:=494) (t:=2963) (by decide +kernel) s46589x0_1 p46589x0_4 (by decide +kernel))
private theorem g46589 : Mixed 46590 46591 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s46591x0_1 : Sum (candidate 46591) 1 192 471 := checked (by decide +kernel)
private theorem p46591x0_1 : Sum (page 46591) 0 32 19771 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46591x1_2 : Sum (page 46591) 32 32 (-15916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46591x0_2 : Sum (page 46591) 0 64 3855 := join (a:=0) (n:=32) (m:=32) (z:=19771) (w:=(-15916)) p46591x0_1 p46591x1_2
private theorem p46591x2_3 : Sum (page 46591) 64 32 (-20273) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46591x3_4 : Sum (page 46591) 96 13 19404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46591x2_4 : Sum (page 46591) 64 45 (-869) := join (a:=64) (n:=32) (m:=13) (z:=(-20273)) (w:=19404) p46591x2_3 p46591x3_4
private theorem p46591x0_4 : Sum (page 46591) 0 109 2986 := join (a:=0) (n:=64) (m:=45) (z:=3855) (w:=(-869)) p46591x0_2 p46591x2_4
private theorem r46591 : Mixed 46591 46592 := rect_one (certify (K:=192) (blocks:=109) (s:=471) (t:=2986) (by decide +kernel) s46591x0_1 p46591x0_4 (by decide +kernel))
private theorem g46591 : Mixed 46592 46601 := from_sparse (skip_interval (n:=9) (w:=0x801808220402808125b) (by decide +kernel))
private theorem s46601x0_1 : Sum (candidate 46601) 1 192 470 := checked (by decide +kernel)
private theorem p46601x0_1 : Sum (page 46601) 0 32 19753 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46601x1_2 : Sum (page 46601) 32 32 (-15889) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46601x0_2 : Sum (page 46601) 0 64 3864 := join (a:=0) (n:=32) (m:=32) (z:=19753) (w:=(-15889)) p46601x0_1 p46601x1_2
private theorem p46601x2_3 : Sum (page 46601) 64 32 (-20285) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46601x3_4 : Sum (page 46601) 96 13 19408 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46601x2_4 : Sum (page 46601) 64 45 (-877) := join (a:=64) (n:=32) (m:=13) (z:=(-20285)) (w:=19408) p46601x2_3 p46601x3_4
private theorem p46601x0_4 : Sum (page 46601) 0 109 2987 := join (a:=0) (n:=64) (m:=45) (z:=3864) (w:=(-877)) p46601x0_2 p46601x2_4
private theorem r46601 : Mixed 46601 46602 := rect_one (certify (K:=192) (blocks:=109) (s:=470) (t:=2987) (by decide +kernel) s46601x0_1 p46601x0_4 (by decide +kernel))
private theorem g46601 : Mixed 46602 46619 := from_sparse (skip_interval (n:=17) (w:=0x2018200a020381012023f8401602018103a02) (by decide +kernel))
private theorem s46619x0_1 : Sum (candidate 46619) 1 192 582 := checked (by decide +kernel)
private theorem p46619x0_1 : Sum (page 46619) 0 32 19696 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46619x1_2 : Sum (page 46619) 32 32 (-15890) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46619x0_2 : Sum (page 46619) 0 64 3806 := join (a:=0) (n:=32) (m:=32) (z:=19696) (w:=(-15890)) p46619x0_1 p46619x1_2
private theorem p46619x2_3 : Sum (page 46619) 64 32 (-20327) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46619x3_4 : Sum (page 46619) 96 13 19396 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46619x2_4 : Sum (page 46619) 64 45 (-931) := join (a:=64) (n:=32) (m:=13) (z:=(-20327)) (w:=19396) p46619x2_3 p46619x3_4
private theorem p46619x0_4 : Sum (page 46619) 0 109 2875 := join (a:=0) (n:=64) (m:=45) (z:=3806) (w:=(-931)) p46619x0_2 p46619x2_4
private theorem r46619 : Mixed 46619 46620 := rect_one (certify (K:=192) (blocks:=109) (s:=582) (t:=2875) (by decide +kernel) s46619x0_1 p46619x0_4 (by decide +kernel))
private theorem g46619 : Mixed 46620 46633 := from_sparse (skip_interval (n:=13) (w:=0x806808360403808fa20018082e04) (by decide +kernel))
private theorem s46633x0_1 : Sum (candidate 46633) 1 192 562 := checked (by decide +kernel)
private theorem p46633x0_1 : Sum (page 46633) 0 32 19787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46633x1_2 : Sum (page 46633) 32 32 (-15952) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46633x0_2 : Sum (page 46633) 0 64 3835 := join (a:=0) (n:=32) (m:=32) (z:=19787) (w:=(-15952)) p46633x0_1 p46633x1_2
private theorem p46633x2_3 : Sum (page 46633) 64 32 (-20364) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46633x3_4 : Sum (page 46633) 96 13 19424 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46633x2_4 : Sum (page 46633) 64 45 (-940) := join (a:=64) (n:=32) (m:=13) (z:=(-20364)) (w:=19424) p46633x2_3 p46633x3_4
private theorem p46633x0_4 : Sum (page 46633) 0 109 2895 := join (a:=0) (n:=64) (m:=45) (z:=3835) (w:=(-940)) p46633x0_2 p46633x2_4
private theorem r46633 : Mixed 46633 46634 := rect_one (certify (K:=192) (blocks:=109) (s:=562) (t:=2895) (by decide +kernel) s46633x0_1 p46633x0_4 (by decide +kernel))
private theorem g46633 : Mixed 46634 46639 := from_sparse (skip_interval (n:=5) (w:=0x24a8100602) (by decide +kernel))
private theorem s46639x0_1 : Sum (candidate 46639) 1 192 534 := checked (by decide +kernel)
private theorem p46639x0_1 : Sum (page 46639) 0 32 19787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46639x1_2 : Sum (page 46639) 32 32 (-15976) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46639x0_2 : Sum (page 46639) 0 64 3811 := join (a:=0) (n:=32) (m:=32) (z:=19787) (w:=(-15976)) p46639x0_1 p46639x1_2
private theorem p46639x2_3 : Sum (page 46639) 64 32 (-20321) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46639x3_4 : Sum (page 46639) 96 13 19433 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46639x2_4 : Sum (page 46639) 64 45 (-888) := join (a:=64) (n:=32) (m:=13) (z:=(-20321)) (w:=19433) p46639x2_3 p46639x3_4
private theorem p46639x0_4 : Sum (page 46639) 0 109 2923 := join (a:=0) (n:=64) (m:=45) (z:=3811) (w:=(-888)) p46639x0_2 p46639x2_4
private theorem r46639 : Mixed 46639 46640 := rect_one (certify (K:=192) (blocks:=109) (s:=534) (t:=2923) (by decide +kernel) s46639x0_1 p46639x0_4 (by decide +kernel))
private theorem g46639 : Mixed 46640 46643 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s46643x0_1 : Sum (candidate 46643) 1 192 539 := checked (by decide +kernel)
private theorem p46643x0_1 : Sum (page 46643) 0 32 19746 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46643x1_2 : Sum (page 46643) 32 32 (-15927) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46643x0_2 : Sum (page 46643) 0 64 3819 := join (a:=0) (n:=32) (m:=32) (z:=19746) (w:=(-15927)) p46643x0_1 p46643x1_2
private theorem p46643x2_3 : Sum (page 46643) 64 32 (-20332) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46643x3_4 : Sum (page 46643) 96 13 19431 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46643x2_4 : Sum (page 46643) 64 45 (-901) := join (a:=64) (n:=32) (m:=13) (z:=(-20332)) (w:=19431) p46643x2_3 p46643x3_4
private theorem p46643x0_4 : Sum (page 46643) 0 109 2918 := join (a:=0) (n:=64) (m:=45) (z:=3819) (w:=(-901)) p46643x0_2 p46643x2_4
private theorem r46643 : Mixed 46643 46644 := rect_one (certify (K:=192) (blocks:=109) (s:=539) (t:=2918) (by decide +kernel) s46643x0_1 p46643x0_4 (by decide +kernel))
private theorem g46643 : Mixed 46644 46649 := from_sparse (skip_interval (n:=5) (w:=0x8048080a04) (by decide +kernel))
private theorem s46649x0_1 : Sum (candidate 46649) 1 192 521 := checked (by decide +kernel)
private theorem p46649x0_1 : Sum (page 46649) 0 32 19735 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46649x1_2 : Sum (page 46649) 32 32 (-15908) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46649x0_2 : Sum (page 46649) 0 64 3827 := join (a:=0) (n:=32) (m:=32) (z:=19735) (w:=(-15908)) p46649x0_1 p46649x1_2
private theorem p46649x2_3 : Sum (page 46649) 64 32 (-20315) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46649x3_4 : Sum (page 46649) 96 13 19424 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46649x2_4 : Sum (page 46649) 64 45 (-891) := join (a:=64) (n:=32) (m:=13) (z:=(-20315)) (w:=19424) p46649x2_3 p46649x3_4
private theorem p46649x0_4 : Sum (page 46649) 0 109 2936 := join (a:=0) (n:=64) (m:=45) (z:=3827) (w:=(-891)) p46649x0_2 p46649x2_4
private theorem r46649 : Mixed 46649 46650 := rect_one (certify (K:=192) (blocks:=109) (s:=521) (t:=2936) (by decide +kernel) s46649x0_1 p46649x0_4 (by decide +kernel))
private theorem g46649 : Mixed 46650 46663 := from_sparse (skip_interval (n:=13) (w:=0x20e8100602069000a02018101602) (by decide +kernel))
private theorem s46663x0_1 : Sum (candidate 46663) 1 191 533 := checked (by decide +kernel)
private theorem p46663x0_1 : Sum (page 46663) 0 32 19772 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46663x1_2 : Sum (page 46663) 32 32 (-15963) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46663x0_2 : Sum (page 46663) 0 64 3809 := join (a:=0) (n:=32) (m:=32) (z:=19772) (w:=(-15963)) p46663x0_1 p46663x1_2
private theorem p46663x2_3 : Sum (page 46663) 64 32 (-20314) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46663x3_4 : Sum (page 46663) 96 13 19411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46663x2_4 : Sum (page 46663) 64 45 (-903) := join (a:=64) (n:=32) (m:=13) (z:=(-20314)) (w:=19411) p46663x2_3 p46663x3_4
private theorem p46663x0_4 : Sum (page 46663) 0 109 2906 := join (a:=0) (n:=64) (m:=45) (z:=3809) (w:=(-903)) p46663x0_2 p46663x2_4
private theorem r46663 : Mixed 46663 46664 := rect_one (certify (K:=191) (blocks:=109) (s:=533) (t:=2906) (by decide +kernel) s46663x0_1 p46663x0_4 (by decide +kernel))
private theorem g46663 : Mixed 46664 46679 := from_sparse (skip_interval (n:=15) (w:=0x806040c8081610018080e040b8081208) (by decide +kernel))
private theorem s46679x0_1 : Sum (candidate 46679) 1 191 501 := checked (by decide +kernel)
private theorem p46679x0_1 : Sum (page 46679) 0 32 19698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46679x1_2 : Sum (page 46679) 32 32 (-15876) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46679x0_2 : Sum (page 46679) 0 64 3822 := join (a:=0) (n:=32) (m:=32) (z:=19698) (w:=(-15876)) p46679x0_1 p46679x1_2
private theorem p46679x2_3 : Sum (page 46679) 64 32 (-20304) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46679x3_4 : Sum (page 46679) 96 13 19420 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46679x2_4 : Sum (page 46679) 64 45 (-884) := join (a:=64) (n:=32) (m:=13) (z:=(-20304)) (w:=19420) p46679x2_3 p46679x3_4
private theorem p46679x0_4 : Sum (page 46679) 0 109 2938 := join (a:=0) (n:=64) (m:=45) (z:=3822) (w:=(-884)) p46679x0_2 p46679x2_4
private theorem r46679 : Mixed 46679 46680 := rect_one (certify (K:=191) (blocks:=109) (s:=501) (t:=2938) (by decide +kernel) s46679x0_1 p46679x0_4 (by decide +kernel))
private theorem g46679 : Mixed 46680 46681 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s46681x0_1 : Sum (candidate 46681) 1 191 475 := checked (by decide +kernel)
private theorem p46681x0_1 : Sum (page 46681) 0 32 19710 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46681x1_2 : Sum (page 46681) 32 32 (-15881) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46681x0_2 : Sum (page 46681) 0 64 3829 := join (a:=0) (n:=32) (m:=32) (z:=19710) (w:=(-15881)) p46681x0_1 p46681x1_2
private theorem p46681x2_3 : Sum (page 46681) 64 32 (-20280) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46681x3_4 : Sum (page 46681) 96 13 19415 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46681x2_4 : Sum (page 46681) 64 45 (-865) := join (a:=64) (n:=32) (m:=13) (z:=(-20280)) (w:=19415) p46681x2_3 p46681x3_4
private theorem p46681x0_4 : Sum (page 46681) 0 109 2964 := join (a:=0) (n:=64) (m:=45) (z:=3829) (w:=(-865)) p46681x0_2 p46681x2_4
private theorem r46681 : Mixed 46681 46682 := rect_one (certify (K:=191) (blocks:=109) (s:=475) (t:=2964) (by decide +kernel) s46681x0_1 p46681x0_4 (by decide +kernel))
private theorem g46681 : Mixed 46682 46687 := from_sparse (skip_interval (n:=5) (w:=0x2028103602) (by decide +kernel))
private theorem s46687x0_1 : Sum (candidate 46687) 1 191 416 := checked (by decide +kernel)
private theorem p46687x0_1 : Sum (page 46687) 0 32 19752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46687x1_2 : Sum (page 46687) 32 32 (-15904) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46687x0_2 : Sum (page 46687) 0 64 3848 := join (a:=0) (n:=32) (m:=32) (z:=19752) (w:=(-15904)) p46687x0_1 p46687x1_2
private theorem p46687x2_3 : Sum (page 46687) 64 32 (-20257) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46687x3_4 : Sum (page 46687) 96 13 19432 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46687x2_4 : Sum (page 46687) 64 45 (-825) := join (a:=64) (n:=32) (m:=13) (z:=(-20257)) (w:=19432) p46687x2_3 p46687x3_4
private theorem p46687x0_4 : Sum (page 46687) 0 109 3023 := join (a:=0) (n:=64) (m:=45) (z:=3848) (w:=(-825)) p46687x0_2 p46687x2_4
private theorem r46687 : Mixed 46687 46688 := rect_one (certify (K:=191) (blocks:=109) (s:=416) (t:=3023) (by decide +kernel) s46687x0_1 p46687x0_4 (by decide +kernel))
private theorem g46687 : Mixed 46688 46691 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s46691x0_1 : Sum (candidate 46691) 1 191 390 := checked (by decide +kernel)
private theorem p46691x0_1 : Sum (page 46691) 0 32 19753 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46691x1_2 : Sum (page 46691) 32 32 (-15888) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46691x0_2 : Sum (page 46691) 0 64 3865 := join (a:=0) (n:=32) (m:=32) (z:=19753) (w:=(-15888)) p46691x0_1 p46691x1_2
private theorem p46691x2_3 : Sum (page 46691) 64 32 (-20239) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46691x3_4 : Sum (page 46691) 96 13 19423 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46691x2_4 : Sum (page 46691) 64 45 (-816) := join (a:=64) (n:=32) (m:=13) (z:=(-20239)) (w:=19423) p46691x2_3 p46691x3_4
private theorem p46691x0_4 : Sum (page 46691) 0 109 3049 := join (a:=0) (n:=64) (m:=45) (z:=3865) (w:=(-816)) p46691x0_2 p46691x2_4
private theorem r46691 : Mixed 46691 46692 := rect_one (certify (K:=191) (blocks:=109) (s:=390) (t:=3049) (by decide +kernel) s46691x0_1 p46691x0_4 (by decide +kernel))
private theorem g46691 : Mixed 46692 46703 := from_sparse (skip_interval (n:=11) (w:=0x81204088086208018086a04) (by decide +kernel))
private theorem s46703x0_1 : Sum (candidate 46703) 1 191 350 := checked (by decide +kernel)
private theorem p46703x0_1 : Sum (page 46703) 0 32 19753 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46703x1_2 : Sum (page 46703) 32 32 (-15860) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46703x0_2 : Sum (page 46703) 0 64 3893 := join (a:=0) (n:=32) (m:=32) (z:=19753) (w:=(-15860)) p46703x0_1 p46703x1_2
private theorem p46703x2_3 : Sum (page 46703) 64 32 (-20246) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46703x3_4 : Sum (page 46703) 96 13 19442 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46703x2_4 : Sum (page 46703) 64 45 (-804) := join (a:=64) (n:=32) (m:=13) (z:=(-20246)) (w:=19442) p46703x2_3 p46703x3_4
private theorem p46703x0_4 : Sum (page 46703) 0 109 3089 := join (a:=0) (n:=64) (m:=45) (z:=3893) (w:=(-804)) p46703x0_2 p46703x2_4
private theorem r46703 : Mixed 46703 46704 := rect_one (certify (K:=191) (blocks:=109) (s:=350) (t:=3089) (by decide +kernel) s46703x0_1 p46703x0_4 (by decide +kernel))
private theorem g46703 : Mixed 46704 46723 := from_sparse (skip_interval (n:=19) (w:=0x82680048081604028080608038081a04018080a10) (by decide +kernel))
private theorem s46723x0_1 : Sum (candidate 46723) 1 191 453 := checked (by decide +kernel)
private theorem p46723x0_1 : Sum (page 46723) 0 32 19739 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46723x1_2 : Sum (page 46723) 32 32 (-15906) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46723x0_2 : Sum (page 46723) 0 64 3833 := join (a:=0) (n:=32) (m:=32) (z:=19739) (w:=(-15906)) p46723x0_1 p46723x1_2
private theorem p46723x2_3 : Sum (page 46723) 64 32 (-20263) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46723x3_4 : Sum (page 46723) 96 13 19416 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46723x2_4 : Sum (page 46723) 64 45 (-847) := join (a:=64) (n:=32) (m:=13) (z:=(-20263)) (w:=19416) p46723x2_3 p46723x3_4
private theorem p46723x0_4 : Sum (page 46723) 0 109 2986 := join (a:=0) (n:=64) (m:=45) (z:=3833) (w:=(-847)) p46723x0_2 p46723x2_4
private theorem r46723 : Mixed 46723 46724 := rect_one (certify (K:=191) (blocks:=109) (s:=453) (t:=2986) (by decide +kernel) s46723x0_1 p46723x0_4 (by decide +kernel))
private theorem g46723 : Mixed 46724 46727 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s46727x0_1 : Sum (candidate 46727) 1 191 487 := checked (by decide +kernel)
private theorem p46727x0_1 : Sum (page 46727) 0 32 19695 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46727x1_2 : Sum (page 46727) 32 32 (-15882) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46727x0_2 : Sum (page 46727) 0 64 3813 := join (a:=0) (n:=32) (m:=32) (z:=19695) (w:=(-15882)) p46727x0_1 p46727x1_2
private theorem p46727x2_3 : Sum (page 46727) 64 32 (-20269) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46727x3_4 : Sum (page 46727) 96 13 19408 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46727x2_4 : Sum (page 46727) 64 45 (-861) := join (a:=64) (n:=32) (m:=13) (z:=(-20269)) (w:=19408) p46727x2_3 p46727x3_4
private theorem p46727x0_4 : Sum (page 46727) 0 109 2952 := join (a:=0) (n:=64) (m:=45) (z:=3813) (w:=(-861)) p46727x0_2 p46727x2_4
private theorem r46727 : Mixed 46727 46728 := rect_one (certify (K:=191) (blocks:=109) (s:=487) (t:=2952) (by decide +kernel) s46727x0_1 p46727x0_4 (by decide +kernel))
private theorem g46727 : Mixed 46728 46747 := from_sparse (skip_interval (n:=19) (w:=0x80a0801808560403808a21002808220401808a608) (by decide +kernel))
private theorem s46747x0_1 : Sum (candidate 46747) 1 191 444 := checked (by decide +kernel)
private theorem p46747x0_1 : Sum (page 46747) 0 32 19701 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46747x1_2 : Sum (page 46747) 32 32 (-15886) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46747x0_2 : Sum (page 46747) 0 64 3815 := join (a:=0) (n:=32) (m:=32) (z:=19701) (w:=(-15886)) p46747x0_1 p46747x1_2
private theorem p46747x2_3 : Sum (page 46747) 64 32 (-20226) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46747x3_4 : Sum (page 46747) 96 13 19406 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46747x2_4 : Sum (page 46747) 64 45 (-820) := join (a:=64) (n:=32) (m:=13) (z:=(-20226)) (w:=19406) p46747x2_3 p46747x3_4
private theorem p46747x0_4 : Sum (page 46747) 0 109 2995 := join (a:=0) (n:=64) (m:=45) (z:=3815) (w:=(-820)) p46747x0_2 p46747x2_4
private theorem r46747 : Mixed 46747 46748 := rect_one (certify (K:=191) (blocks:=109) (s:=444) (t:=2995) (by decide +kernel) s46747x0_1 p46747x0_4 (by decide +kernel))
private theorem g46747 : Mixed 46748 46751 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s46751x0_1 : Sum (candidate 46751) 1 191 450 := checked (by decide +kernel)
private theorem p46751x0_1 : Sum (page 46751) 0 32 19714 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46751x1_2 : Sum (page 46751) 32 32 (-15905) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46751x0_2 : Sum (page 46751) 0 64 3809 := join (a:=0) (n:=32) (m:=32) (z:=19714) (w:=(-15905)) p46751x0_1 p46751x1_2
private theorem p46751x2_3 : Sum (page 46751) 64 32 (-20231) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46751x3_4 : Sum (page 46751) 96 13 19411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46751x2_4 : Sum (page 46751) 64 45 (-820) := join (a:=64) (n:=32) (m:=13) (z:=(-20231)) (w:=19411) p46751x2_3 p46751x3_4
private theorem p46751x0_4 : Sum (page 46751) 0 109 2989 := join (a:=0) (n:=64) (m:=45) (z:=3809) (w:=(-820)) p46751x0_2 p46751x2_4
private theorem r46751 : Mixed 46751 46752 := rect_one (certify (K:=191) (blocks:=109) (s:=450) (t:=2989) (by decide +kernel) s46751x0_1 p46751x0_4 (by decide +kernel))
private theorem g46751 : Mixed 46752 46757 := from_sparse (skip_interval (n:=5) (w:=0x4048080e20) (by decide +kernel))
private theorem s46757x0_1 : Sum (candidate 46757) 1 191 442 := checked (by decide +kernel)
private theorem p46757x0_1 : Sum (page 46757) 0 32 19669 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46757x1_2 : Sum (page 46757) 32 32 (-15876) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46757x0_2 : Sum (page 46757) 0 64 3793 := join (a:=0) (n:=32) (m:=32) (z:=19669) (w:=(-15876)) p46757x0_1 p46757x1_2
private theorem p46757x2_3 : Sum (page 46757) 64 32 (-20188) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46757x3_4 : Sum (page 46757) 96 13 19392 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46757x2_4 : Sum (page 46757) 64 45 (-796) := join (a:=64) (n:=32) (m:=13) (z:=(-20188)) (w:=19392) p46757x2_3 p46757x3_4
private theorem p46757x0_4 : Sum (page 46757) 0 109 2997 := join (a:=0) (n:=64) (m:=45) (z:=3793) (w:=(-796)) p46757x0_2 p46757x2_4
private theorem r46757 : Mixed 46757 46758 := rect_one (certify (K:=191) (blocks:=109) (s:=442) (t:=2997) (by decide +kernel) s46757x0_1 p46757x0_4 (by decide +kernel))
private theorem g46757 : Mixed 46758 46769 := from_sparse (skip_interval (n:=11) (w:=0x40060202810ca02018202602) (by decide +kernel))
private theorem s46769x0_1 : Sum (candidate 46769) 1 191 439 := checked (by decide +kernel)
private theorem p46769x0_1 : Sum (page 46769) 0 32 19668 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46769x1_2 : Sum (page 46769) 32 32 (-15876) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46769x0_2 : Sum (page 46769) 0 64 3792 := join (a:=0) (n:=32) (m:=32) (z:=19668) (w:=(-15876)) p46769x0_1 p46769x1_2
private theorem p46769x2_3 : Sum (page 46769) 64 32 (-20166) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46769x3_4 : Sum (page 46769) 96 13 19374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46769x2_4 : Sum (page 46769) 64 45 (-792) := join (a:=64) (n:=32) (m:=13) (z:=(-20166)) (w:=19374) p46769x2_3 p46769x3_4
private theorem p46769x0_4 : Sum (page 46769) 0 109 3000 := join (a:=0) (n:=64) (m:=45) (z:=3792) (w:=(-792)) p46769x0_2 p46769x2_4
private theorem r46769 : Mixed 46769 46770 := rect_one (certify (K:=191) (blocks:=109) (s:=439) (t:=3000) (by decide +kernel) s46769x0_1 p46769x0_4 (by decide +kernel))
private theorem g46769 : Mixed 46770 46771 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s46771x0_1 : Sum (candidate 46771) 1 191 461 := checked (by decide +kernel)
private theorem p46771x0_1 : Sum (page 46771) 0 32 19686 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46771x1_2 : Sum (page 46771) 32 32 (-15890) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46771x0_2 : Sum (page 46771) 0 64 3796 := join (a:=0) (n:=32) (m:=32) (z:=19686) (w:=(-15890)) p46771x0_1 p46771x1_2
private theorem p46771x2_3 : Sum (page 46771) 64 32 (-20201) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46771x3_4 : Sum (page 46771) 96 13 19383 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46771x2_4 : Sum (page 46771) 64 45 (-818) := join (a:=64) (n:=32) (m:=13) (z:=(-20201)) (w:=19383) p46771x2_3 p46771x3_4
private theorem p46771x0_4 : Sum (page 46771) 0 109 2978 := join (a:=0) (n:=64) (m:=45) (z:=3796) (w:=(-818)) p46771x0_2 p46771x2_4
private theorem r46771 : Mixed 46771 46772 := rect_one (certify (K:=191) (blocks:=109) (s:=461) (t:=2978) (by decide +kernel) s46771x0_1 p46771x0_4 (by decide +kernel))
private theorem g46771 : Mixed 46772 46807 := from_sparse (skip_interval (n:=35) (w:=0x80a040180822101a80806040280892080d8088e04068080640058080e04018083a080c8081204) (by decide +kernel))
private theorem s46807x0_1 : Sum (candidate 46807) 1 191 534 := checked (by decide +kernel)
private theorem p46807x0_1 : Sum (page 46807) 0 32 19619 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46807x1_2 : Sum (page 46807) 32 32 (-15792) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46807x0_2 : Sum (page 46807) 0 64 3827 := join (a:=0) (n:=32) (m:=32) (z:=19619) (w:=(-15792)) p46807x0_1 p46807x1_2
private theorem p46807x2_3 : Sum (page 46807) 64 32 (-20226) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46807x3_4 : Sum (page 46807) 96 13 19304 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46807x2_4 : Sum (page 46807) 64 45 (-922) := join (a:=64) (n:=32) (m:=13) (z:=(-20226)) (w:=19304) p46807x2_3 p46807x3_4
private theorem p46807x0_4 : Sum (page 46807) 0 109 2905 := join (a:=0) (n:=64) (m:=45) (z:=3827) (w:=(-922)) p46807x0_2 p46807x2_4
private theorem r46807 : Mixed 46807 46808 := rect_one (certify (K:=191) (blocks:=109) (s:=534) (t:=2905) (by decide +kernel) s46807x0_1 p46807x0_4 (by decide +kernel))
private theorem g46807 : Mixed 46808 46811 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s46811x0_1 : Sum (candidate 46811) 1 191 519 := checked (by decide +kernel)
private theorem p46811x0_1 : Sum (page 46811) 0 32 19638 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46811x1_2 : Sum (page 46811) 32 32 (-15807) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46811x0_2 : Sum (page 46811) 0 64 3831 := join (a:=0) (n:=32) (m:=32) (z:=19638) (w:=(-15807)) p46811x0_1 p46811x1_2
private theorem p46811x2_3 : Sum (page 46811) 64 32 (-20208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46811x3_4 : Sum (page 46811) 96 13 19297 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46811x2_4 : Sum (page 46811) 64 45 (-911) := join (a:=64) (n:=32) (m:=13) (z:=(-20208)) (w:=19297) p46811x2_3 p46811x3_4
private theorem p46811x0_4 : Sum (page 46811) 0 109 2920 := join (a:=0) (n:=64) (m:=45) (z:=3831) (w:=(-911)) p46811x0_2 p46811x2_4
private theorem r46811 : Mixed 46811 46812 := rect_one (certify (K:=191) (blocks:=109) (s:=519) (t:=2920) (by decide +kernel) s46811x0_1 p46811x0_4 (by decide +kernel))
private theorem g46811 : Mixed 46812 46817 := from_sparse (skip_interval (n:=5) (w:=0x20018095204) (by decide +kernel))
private theorem s46817x0_1 : Sum (candidate 46817) 1 191 514 := checked (by decide +kernel)
private theorem p46817x0_1 : Sum (page 46817) 0 32 19706 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46817x1_2 : Sum (page 46817) 32 32 (-15841) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46817x0_2 : Sum (page 46817) 0 64 3865 := join (a:=0) (n:=32) (m:=32) (z:=19706) (w:=(-15841)) p46817x0_1 p46817x1_2
private theorem p46817x2_3 : Sum (page 46817) 64 32 (-20229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46817x3_4 : Sum (page 46817) 96 13 19289 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46817x2_4 : Sum (page 46817) 64 45 (-940) := join (a:=64) (n:=32) (m:=13) (z:=(-20229)) (w:=19289) p46817x2_3 p46817x3_4
private theorem p46817x0_4 : Sum (page 46817) 0 109 2925 := join (a:=0) (n:=64) (m:=45) (z:=3865) (w:=(-940)) p46817x0_2 p46817x2_4
private theorem r46817 : Mixed 46817 46818 := rect_one (certify (K:=191) (blocks:=109) (s:=514) (t:=2925) (by decide +kernel) s46817x0_1 p46817x0_4 (by decide +kernel))
private theorem g46817 : Mixed 46818 46819 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s46819x0_1 : Sum (candidate 46819) 1 191 512 := checked (by decide +kernel)
private theorem p46819x0_1 : Sum (page 46819) 0 32 19698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46819x1_2 : Sum (page 46819) 32 32 (-15822) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46819x0_2 : Sum (page 46819) 0 64 3876 := join (a:=0) (n:=32) (m:=32) (z:=19698) (w:=(-15822)) p46819x0_1 p46819x1_2
private theorem p46819x2_3 : Sum (page 46819) 64 32 (-20235) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46819x3_4 : Sum (page 46819) 96 13 19286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46819x2_4 : Sum (page 46819) 64 45 (-949) := join (a:=64) (n:=32) (m:=13) (z:=(-20235)) (w:=19286) p46819x2_3 p46819x3_4
private theorem p46819x0_4 : Sum (page 46819) 0 109 2927 := join (a:=0) (n:=64) (m:=45) (z:=3876) (w:=(-949)) p46819x0_2 p46819x2_4
private theorem r46819 : Mixed 46819 46820 := rect_one (certify (K:=191) (blocks:=109) (s:=512) (t:=2927) (by decide +kernel) s46819x0_1 p46819x0_4 (by decide +kernel))
private theorem g46819 : Mixed 46820 46829 := from_sparse (skip_interval (n:=9) (w:=0x4048083208038080604) (by decide +kernel))
private theorem s46829x0_1 : Sum (candidate 46829) 1 191 531 := checked (by decide +kernel)
private theorem p46829x0_1 : Sum (page 46829) 0 32 19657 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46829x1_2 : Sum (page 46829) 32 32 (-15824) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46829x0_2 : Sum (page 46829) 0 64 3833 := join (a:=0) (n:=32) (m:=32) (z:=19657) (w:=(-15824)) p46829x0_1 p46829x1_2
private theorem p46829x2_3 : Sum (page 46829) 64 32 (-20239) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46829x3_4 : Sum (page 46829) 96 13 19314 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46829x2_4 : Sum (page 46829) 64 45 (-925) := join (a:=64) (n:=32) (m:=13) (z:=(-20239)) (w:=19314) p46829x2_3 p46829x3_4
private theorem p46829x0_4 : Sum (page 46829) 0 109 2908 := join (a:=0) (n:=64) (m:=45) (z:=3833) (w:=(-925)) p46829x0_2 p46829x2_4
private theorem r46829 : Mixed 46829 46830 := rect_one (certify (K:=191) (blocks:=109) (s:=531) (t:=2908) (by decide +kernel) s46829x0_1 p46829x0_4 (by decide +kernel))
private theorem g46829 : Mixed 46830 46831 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s46831x0_1 : Sum (candidate 46831) 1 191 548 := checked (by decide +kernel)
private theorem p46831x0_1 : Sum (page 46831) 0 32 19647 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46831x1_2 : Sum (page 46831) 32 32 (-15834) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46831x0_2 : Sum (page 46831) 0 64 3813 := join (a:=0) (n:=32) (m:=32) (z:=19647) (w:=(-15834)) p46831x0_1 p46831x1_2
private theorem p46831x2_3 : Sum (page 46831) 64 32 (-20235) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46831x3_4 : Sum (page 46831) 96 13 19313 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46831x2_4 : Sum (page 46831) 64 45 (-922) := join (a:=64) (n:=32) (m:=13) (z:=(-20235)) (w:=19313) p46831x2_3 p46831x3_4
private theorem p46831x0_4 : Sum (page 46831) 0 109 2891 := join (a:=0) (n:=64) (m:=45) (z:=3813) (w:=(-922)) p46831x0_2 p46831x2_4
private theorem r46831 : Mixed 46831 46832 := rect_one (certify (K:=191) (blocks:=109) (s:=548) (t:=2891) (by decide +kernel) s46831x0_1 p46831x0_4 (by decide +kernel))
private theorem g46831 : Mixed 46832 46853 := from_sparse (skip_interval (n:=21) (w:=0x40180816b7278083604458083e08018080e04028080610) (by decide +kernel))
private theorem s46853x0_1 : Sum (candidate 46853) 1 191 547 := checked (by decide +kernel)
private theorem p46853x0_1 : Sum (page 46853) 0 32 19651 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46853x1_2 : Sum (page 46853) 32 32 (-15837) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46853x0_2 : Sum (page 46853) 0 64 3814 := join (a:=0) (n:=32) (m:=32) (z:=19651) (w:=(-15837)) p46853x0_1 p46853x1_2
private theorem p46853x2_3 : Sum (page 46853) 64 32 (-20229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46853x3_4 : Sum (page 46853) 96 13 19307 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46853x2_4 : Sum (page 46853) 64 45 (-922) := join (a:=64) (n:=32) (m:=13) (z:=(-20229)) (w:=19307) p46853x2_3 p46853x3_4
private theorem p46853x0_4 : Sum (page 46853) 0 109 2892 := join (a:=0) (n:=64) (m:=45) (z:=3814) (w:=(-922)) p46853x0_2 p46853x2_4
private theorem r46853 : Mixed 46853 46854 := rect_one (certify (K:=191) (blocks:=109) (s:=547) (t:=2892) (by decide +kernel) s46853x0_1 p46853x0_4 (by decide +kernel))
private theorem g46853 : Mixed 46854 46861 := from_sparse (skip_interval (n:=7) (w:=0x105e02018200a02) (by decide +kernel))
private theorem s46861x0_1 : Sum (candidate 46861) 1 191 547 := checked (by decide +kernel)
private theorem p46861x0_1 : Sum (page 46861) 0 32 19626 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46861x1_2 : Sum (page 46861) 32 32 (-15844) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46861x0_2 : Sum (page 46861) 0 64 3782 := join (a:=0) (n:=32) (m:=32) (z:=19626) (w:=(-15844)) p46861x0_1 p46861x1_2
private theorem p46861x2_3 : Sum (page 46861) 64 32 (-20190) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46861x3_4 : Sum (page 46861) 96 13 19300 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46861x2_4 : Sum (page 46861) 64 45 (-890) := join (a:=64) (n:=32) (m:=13) (z:=(-20190)) (w:=19300) p46861x2_3 p46861x3_4
private theorem p46861x0_4 : Sum (page 46861) 0 109 2892 := join (a:=0) (n:=64) (m:=45) (z:=3782) (w:=(-890)) p46861x0_2 p46861x2_4
private theorem r46861 : Mixed 46861 46862 := rect_one (certify (K:=191) (blocks:=109) (s:=547) (t:=2892) (by decide +kernel) s46861x0_1 p46861x0_4 (by decide +kernel))
private theorem g46861 : Mixed 46862 46867 := from_sparse (skip_interval (n:=5) (w:=0x2028401202) (by decide +kernel))
private theorem s46867x0_1 : Sum (candidate 46867) 1 191 529 := checked (by decide +kernel)
private theorem p46867x0_1 : Sum (page 46867) 0 32 19649 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46867x1_2 : Sum (page 46867) 32 32 (-15863) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46867x0_2 : Sum (page 46867) 0 64 3786 := join (a:=0) (n:=32) (m:=32) (z:=19649) (w:=(-15863)) p46867x0_1 p46867x1_2
private theorem p46867x2_3 : Sum (page 46867) 64 32 (-20189) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46867x3_4 : Sum (page 46867) 96 13 19313 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46867x2_4 : Sum (page 46867) 64 45 (-876) := join (a:=64) (n:=32) (m:=13) (z:=(-20189)) (w:=19313) p46867x2_3 p46867x3_4
private theorem p46867x0_4 : Sum (page 46867) 0 109 2910 := join (a:=0) (n:=64) (m:=45) (z:=3786) (w:=(-876)) p46867x0_2 p46867x2_4
private theorem r46867 : Mixed 46867 46868 := rect_one (certify (K:=191) (blocks:=109) (s:=529) (t:=2910) (by decide +kernel) s46867x0_1 p46867x0_4 (by decide +kernel))
private theorem g46867 : Mixed 46868 46877 := from_sparse (skip_interval (n:=9) (w:=0x4018082608058080604) (by decide +kernel))
private theorem s46877x0_1 : Sum (candidate 46877) 1 191 538 := checked (by decide +kernel)
private theorem p46877x0_1 : Sum (page 46877) 0 32 19662 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46877x1_2 : Sum (page 46877) 32 32 (-15868) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46877x0_2 : Sum (page 46877) 0 64 3794 := join (a:=0) (n:=32) (m:=32) (z:=19662) (w:=(-15868)) p46877x0_1 p46877x1_2
private theorem p46877x2_3 : Sum (page 46877) 64 32 (-20216) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46877x3_4 : Sum (page 46877) 96 13 19323 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46877x2_4 : Sum (page 46877) 64 45 (-893) := join (a:=64) (n:=32) (m:=13) (z:=(-20216)) (w:=19323) p46877x2_3 p46877x3_4
private theorem p46877x0_4 : Sum (page 46877) 0 109 2901 := join (a:=0) (n:=64) (m:=45) (z:=3794) (w:=(-893)) p46877x0_2 p46877x2_4
private theorem r46877 : Mixed 46877 46878 := rect_one (certify (K:=191) (blocks:=109) (s:=538) (t:=2901) (by decide +kernel) s46877x0_1 p46877x0_4 (by decide +kernel))
private theorem g46877 : Mixed 46878 46889 := from_sparse (skip_interval (n:=11) (w:=0x200602028115a02048800e02) (by decide +kernel))
private theorem s46889x0_1 : Sum (candidate 46889) 1 191 461 := checked (by decide +kernel)
private theorem p46889x0_1 : Sum (page 46889) 0 32 19615 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46889x1_2 : Sum (page 46889) 32 32 (-15796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46889x0_2 : Sum (page 46889) 0 64 3819 := join (a:=0) (n:=32) (m:=32) (z:=19615) (w:=(-15796)) p46889x0_1 p46889x1_2
private theorem p46889x2_3 : Sum (page 46889) 64 32 (-20165) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46889x3_4 : Sum (page 46889) 96 13 19324 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46889x2_4 : Sum (page 46889) 64 45 (-841) := join (a:=64) (n:=32) (m:=13) (z:=(-20165)) (w:=19324) p46889x2_3 p46889x3_4
private theorem p46889x0_4 : Sum (page 46889) 0 109 2978 := join (a:=0) (n:=64) (m:=45) (z:=3819) (w:=(-841)) p46889x0_2 p46889x2_4
private theorem r46889 : Mixed 46889 46890 := rect_one (certify (K:=191) (blocks:=109) (s:=461) (t:=2978) (by decide +kernel) s46889x0_1 p46889x0_4 (by decide +kernel))
private theorem g46889 : Mixed 46890 46901 := from_sparse (skip_interval (n:=11) (w:=0x1182020b8400a02018101a02) (by decide +kernel))
private theorem s46901x0_1 : Sum (candidate 46901) 1 191 459 := checked (by decide +kernel)
private theorem p46901x0_1 : Sum (page 46901) 0 32 19611 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46901x1_2 : Sum (page 46901) 32 32 (-15834) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46901x0_2 : Sum (page 46901) 0 64 3777 := join (a:=0) (n:=32) (m:=32) (z:=19611) (w:=(-15834)) p46901x0_1 p46901x1_2
private theorem p46901x2_3 : Sum (page 46901) 64 32 (-20113) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46901x3_4 : Sum (page 46901) 96 13 19316 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46901x2_4 : Sum (page 46901) 64 45 (-797) := join (a:=64) (n:=32) (m:=13) (z:=(-20113)) (w:=19316) p46901x2_3 p46901x3_4
private theorem p46901x0_4 : Sum (page 46901) 0 109 2980 := join (a:=0) (n:=64) (m:=45) (z:=3777) (w:=(-797)) p46901x0_2 p46901x2_4
private theorem r46901 : Mixed 46901 46902 := rect_one (certify (K:=191) (blocks:=109) (s:=459) (t:=2980) (by decide +kernel) s46901x0_1 p46901x0_4 (by decide +kernel))
private theorem g46901 : Mixed 46902 46919 := from_sparse (skip_interval (n:=17) (w:=0x2048100a021590006021e8100e02018202202) (by decide +kernel))
private theorem s46919x0_1 : Sum (candidate 46919) 1 190 464 := checked (by decide +kernel)
private theorem p46919x0_1 : Sum (page 46919) 0 32 19624 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46919x1_2 : Sum (page 46919) 32 32 (-15859) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46919x0_2 : Sum (page 46919) 0 64 3765 := join (a:=0) (n:=32) (m:=32) (z:=19624) (w:=(-15859)) p46919x0_1 p46919x1_2
private theorem p46919x2_3 : Sum (page 46919) 64 32 (-20158) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46919x3_4 : Sum (page 46919) 96 13 19350 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46919x2_4 : Sum (page 46919) 64 45 (-808) := join (a:=64) (n:=32) (m:=13) (z:=(-20158)) (w:=19350) p46919x2_3 p46919x3_4
private theorem p46919x0_4 : Sum (page 46919) 0 109 2957 := join (a:=0) (n:=64) (m:=45) (z:=3765) (w:=(-808)) p46919x0_2 p46919x2_4
private theorem r46919 : Mixed 46919 46920 := rect_one (certify (K:=190) (blocks:=109) (s:=464) (t:=2957) (by decide +kernel) s46919x0_1 p46919x0_4 (by decide +kernel))
private theorem g46919 : Mixed 46920 46933 := from_sparse (skip_interval (n:=13) (w:=0x4238080610538083204018080e08) (by decide +kernel))
private theorem s46933x0_1 : Sum (candidate 46933) 1 190 430 := checked (by decide +kernel)
private theorem p46933x0_1 : Sum (page 46933) 0 32 19574 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46933x1_2 : Sum (page 46933) 32 32 (-15734) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46933x0_2 : Sum (page 46933) 0 64 3840 := join (a:=0) (n:=32) (m:=32) (z:=19574) (w:=(-15734)) p46933x0_1 p46933x1_2
private theorem p46933x2_3 : Sum (page 46933) 64 32 (-20193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46933x3_4 : Sum (page 46933) 96 13 19344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46933x2_4 : Sum (page 46933) 64 45 (-849) := join (a:=64) (n:=32) (m:=13) (z:=(-20193)) (w:=19344) p46933x2_3 p46933x3_4
private theorem p46933x0_4 : Sum (page 46933) 0 109 2991 := join (a:=0) (n:=64) (m:=45) (z:=3840) (w:=(-849)) p46933x0_2 p46933x2_4
private theorem r46933 : Mixed 46933 46934 := rect_one (certify (K:=190) (blocks:=109) (s:=430) (t:=2991) (by decide +kernel) s46933x0_1 p46933x0_4 (by decide +kernel))
private theorem g46933 : Mixed 46934 46957 := from_sparse (skip_interval (n:=23) (w:=0x100a020d8203a02038100602028801a02018109202058201202) (by decide +kernel))
private theorem s46957x0_1 : Sum (candidate 46957) 1 190 406 := checked (by decide +kernel)
private theorem p46957x0_1 : Sum (page 46957) 0 32 19620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46957x1_2 : Sum (page 46957) 32 32 (-15775) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46957x0_2 : Sum (page 46957) 0 64 3845 := join (a:=0) (n:=32) (m:=32) (z:=19620) (w:=(-15775)) p46957x0_1 p46957x1_2
private theorem p46957x2_3 : Sum (page 46957) 64 32 (-20136) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46957x3_4 : Sum (page 46957) 96 13 19306 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46957x2_4 : Sum (page 46957) 64 45 (-830) := join (a:=64) (n:=32) (m:=13) (z:=(-20136)) (w:=19306) p46957x2_3 p46957x3_4
private theorem p46957x0_4 : Sum (page 46957) 0 109 3015 := join (a:=0) (n:=64) (m:=45) (z:=3845) (w:=(-830)) p46957x0_2 p46957x2_4
private theorem r46957 : Mixed 46957 46958 := rect_one (certify (K:=190) (blocks:=109) (s:=406) (t:=3015) (by decide +kernel) s46957x0_1 p46957x0_4 (by decide +kernel))
private theorem g46957 : Mixed 46958 46993 := from_sparse (skip_interval (n:=35) (w:=0x41120204810260202820060205810da0201a003202358101202068208602018100e024b8400602) (by decide +kernel))
private theorem s46993x0_1 : Sum (candidate 46993) 1 190 494 := checked (by decide +kernel)
private theorem p46993x0_1 : Sum (page 46993) 0 32 19593 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46993x1_2 : Sum (page 46993) 32 32 (-15810) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46993x0_2 : Sum (page 46993) 0 64 3783 := join (a:=0) (n:=32) (m:=32) (z:=19593) (w:=(-15810)) p46993x0_1 p46993x1_2
private theorem p46993x2_3 : Sum (page 46993) 64 32 (-20159) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46993x3_4 : Sum (page 46993) 96 13 19303 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46993x2_4 : Sum (page 46993) 64 45 (-856) := join (a:=64) (n:=32) (m:=13) (z:=(-20159)) (w:=19303) p46993x2_3 p46993x3_4
private theorem p46993x0_4 : Sum (page 46993) 0 109 2927 := join (a:=0) (n:=64) (m:=45) (z:=3783) (w:=(-856)) p46993x0_2 p46993x2_4
private theorem r46993 : Mixed 46993 46994 := rect_one (certify (K:=190) (blocks:=109) (s:=494) (t:=2927) (by decide +kernel) s46993x0_1 p46993x0_4 (by decide +kernel))
private theorem g46993 : Mixed 46994 46997 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s46997x0_1 : Sum (candidate 46997) 1 190 496 := checked (by decide +kernel)
private theorem p46997x0_1 : Sum (page 46997) 0 32 19580 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46997x1_2 : Sum (page 46997) 32 32 (-15807) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46997x0_2 : Sum (page 46997) 0 64 3773 := join (a:=0) (n:=32) (m:=32) (z:=19580) (w:=(-15807)) p46997x0_1 p46997x1_2
private theorem p46997x2_3 : Sum (page 46997) 64 32 (-20146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46997x3_4 : Sum (page 46997) 96 13 19298 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46997x2_4 : Sum (page 46997) 64 45 (-848) := join (a:=64) (n:=32) (m:=13) (z:=(-20146)) (w:=19298) p46997x2_3 p46997x3_4
private theorem p46997x0_4 : Sum (page 46997) 0 109 2925 := join (a:=0) (n:=64) (m:=45) (z:=3773) (w:=(-848)) p46997x0_2 p46997x2_4
private theorem r46997 : Mixed 46997 46998 := rect_one (certify (K:=190) (blocks:=109) (s:=496) (t:=2925) (by decide +kernel) s46997x0_1 p46997x0_4 (by decide +kernel))
private theorem g46997 : Mixed 46998 47017 := from_sparse (skip_interval (n:=19) (w:=0x200a02018106a020e8803602028101602018205602) (by decide +kernel))
private theorem s47017x0_1 : Sum (candidate 47017) 1 190 496 := checked (by decide +kernel)
private theorem p47017x0_1 : Sum (page 47017) 0 32 19626 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47017x1_2 : Sum (page 47017) 32 32 (-15829) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47017x0_2 : Sum (page 47017) 0 64 3797 := join (a:=0) (n:=32) (m:=32) (z:=19626) (w:=(-15829)) p47017x0_1 p47017x1_2
private theorem p47017x2_3 : Sum (page 47017) 64 32 (-20133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47017x3_4 : Sum (page 47017) 96 13 19261 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47017x2_4 : Sum (page 47017) 64 45 (-872) := join (a:=64) (n:=32) (m:=13) (z:=(-20133)) (w:=19261) p47017x2_3 p47017x3_4
private theorem p47017x0_4 : Sum (page 47017) 0 109 2925 := join (a:=0) (n:=64) (m:=45) (z:=3797) (w:=(-872)) p47017x0_2 p47017x2_4
private theorem r47017 : Mixed 47017 47018 := rect_one (certify (K:=190) (blocks:=109) (s:=496) (t:=2925) (by decide +kernel) s47017x0_1 p47017x0_4 (by decide +kernel))
private theorem g47017 : Mixed 47018 47041 := from_sparse (skip_interval (n:=23) (w:=0x1002202018100a02038200602418103e02048407602068100602) (by decide +kernel))
private theorem s47041x0_1 : Sum (candidate 47041) 1 190 517 := checked (by decide +kernel)
private theorem p47041x0_1 : Sum (page 47041) 0 32 19553 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47041x1_2 : Sum (page 47041) 32 32 (-15720) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47041x0_2 : Sum (page 47041) 0 64 3833 := join (a:=0) (n:=32) (m:=32) (z:=19553) (w:=(-15720)) p47041x0_1 p47041x1_2
private theorem p47041x2_3 : Sum (page 47041) 64 32 (-20149) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47041x3_4 : Sum (page 47041) 96 13 19220 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47041x2_4 : Sum (page 47041) 64 45 (-929) := join (a:=64) (n:=32) (m:=13) (z:=(-20149)) (w:=19220) p47041x2_3 p47041x3_4
private theorem p47041x0_4 : Sum (page 47041) 0 109 2904 := join (a:=0) (n:=64) (m:=45) (z:=3833) (w:=(-929)) p47041x0_2 p47041x2_4
private theorem r47041 : Mixed 47041 47042 := rect_one (certify (K:=190) (blocks:=109) (s:=517) (t:=2904) (by decide +kernel) s47041x0_1 p47041x0_4 (by decide +kernel))
private theorem g47041 : Mixed 47042 47051 := from_sparse (skip_interval (n:=9) (w:=0x2018200e02028101202) (by decide +kernel))
private theorem s47051x0_1 : Sum (candidate 47051) 1 190 557 := checked (by decide +kernel)
private theorem p47051x0_1 : Sum (page 47051) 0 32 19563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47051x1_2 : Sum (page 47051) 32 32 (-15767) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47051x0_2 : Sum (page 47051) 0 64 3796 := join (a:=0) (n:=32) (m:=32) (z:=19563) (w:=(-15767)) p47051x0_1 p47051x1_2
private theorem p47051x2_3 : Sum (page 47051) 64 32 (-20133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47051x3_4 : Sum (page 47051) 96 13 19201 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47051x2_4 : Sum (page 47051) 64 45 (-932) := join (a:=64) (n:=32) (m:=13) (z:=(-20133)) (w:=19201) p47051x2_3 p47051x3_4
private theorem p47051x0_4 : Sum (page 47051) 0 109 2864 := join (a:=0) (n:=64) (m:=45) (z:=3796) (w:=(-932)) p47051x0_2 p47051x2_4
private theorem r47051 : Mixed 47051 47052 := rect_one (certify (K:=190) (blocks:=109) (s:=557) (t:=2864) (by decide +kernel) s47051x0_1 p47051x0_4 (by decide +kernel))
private theorem g47051 : Mixed 47052 47057 := from_sparse (skip_interval (n:=5) (w:=0x1001809a604) (by decide +kernel))
private theorem s47057x0_1 : Sum (candidate 47057) 1 190 619 := checked (by decide +kernel)
private theorem p47057x0_1 : Sum (page 47057) 0 32 19560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47057x1_2 : Sum (page 47057) 32 32 (-15789) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47057x0_2 : Sum (page 47057) 0 64 3771 := join (a:=0) (n:=32) (m:=32) (z:=19560) (w:=(-15789)) p47057x0_1 p47057x1_2
private theorem p47057x2_3 : Sum (page 47057) 64 32 (-20164) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47057x3_4 : Sum (page 47057) 96 13 19195 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47057x2_4 : Sum (page 47057) 64 45 (-969) := join (a:=64) (n:=32) (m:=13) (z:=(-20164)) (w:=19195) p47057x2_3 p47057x3_4
private theorem p47057x0_4 : Sum (page 47057) 0 109 2802 := join (a:=0) (n:=64) (m:=45) (z:=3771) (w:=(-969)) p47057x0_2 p47057x2_4
private theorem r47057 : Mixed 47057 47058 := rect_one (certify (K:=190) (blocks:=109) (s:=619) (t:=2802) (by decide +kernel) s47057x0_1 p47057x0_4 (by decide +kernel))
private theorem g47057 : Mixed 47058 47059 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s47059x0_1 : Sum (candidate 47059) 1 190 608 := checked (by decide +kernel)
private theorem p47059x0_1 : Sum (page 47059) 0 32 19546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47059x1_2 : Sum (page 47059) 32 32 (-15781) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47059x0_2 : Sum (page 47059) 0 64 3765 := join (a:=0) (n:=32) (m:=32) (z:=19546) (w:=(-15781)) p47059x0_1 p47059x1_2
private theorem p47059x2_3 : Sum (page 47059) 64 32 (-20156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47059x3_4 : Sum (page 47059) 96 13 19204 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47059x2_4 : Sum (page 47059) 64 45 (-952) := join (a:=64) (n:=32) (m:=13) (z:=(-20156)) (w:=19204) p47059x2_3 p47059x3_4
private theorem p47059x0_4 : Sum (page 47059) 0 109 2813 := join (a:=0) (n:=64) (m:=45) (z:=3765) (w:=(-952)) p47059x0_2 p47059x2_4
private theorem r47059 : Mixed 47059 47060 := rect_one (certify (K:=190) (blocks:=109) (s:=608) (t:=2813) (by decide +kernel) s47059x0_1 p47059x0_4 (by decide +kernel))
private theorem g47059 : Mixed 47060 47087 := from_sparse (skip_interval (n:=27) (w:=0x8060462808b2080480966040c808062033808f204018080a0809808a204) (by decide +kernel))
private theorem s47087x0_1 : Sum (candidate 47087) 1 192 477 := checked (by decide +kernel)
private theorem p47087x0_1 : Sum (page 47087) 0 32 19549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47087x1_2 : Sum (page 47087) 32 32 (-15712) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47087x0_2 : Sum (page 47087) 0 64 3837 := join (a:=0) (n:=32) (m:=32) (z:=19549) (w:=(-15712)) p47087x0_1 p47087x1_2
private theorem p47087x2_3 : Sum (page 47087) 64 32 (-20112) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47087x3_4 : Sum (page 47087) 96 12 16567 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47087x2_4 : Sum (page 47087) 64 44 (-3545) := join (a:=64) (n:=32) (m:=12) (z:=(-20112)) (w:=16567) p47087x2_3 p47087x3_4
private theorem p47087x0_4 : Sum (page 47087) 0 108 292 := join (a:=0) (n:=64) (m:=44) (z:=3837) (w:=(-3545)) p47087x0_2 p47087x2_4
private theorem r47087 : Mixed 47087 47088 := rect_one (certify (K:=192) (blocks:=108) (s:=477) (t:=292) (by decide +kernel) s47087x0_1 p47087x0_4 (by decide +kernel))
private theorem g47087 : Mixed 47088 47093 := from_sparse (skip_interval (n:=5) (w:=0x4018086210) (by decide +kernel))
private theorem s47093x0_1 : Sum (candidate 47093) 1 192 470 := checked (by decide +kernel)
private theorem p47093x0_1 : Sum (page 47093) 0 32 19591 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47093x1_2 : Sum (page 47093) 32 32 (-15752) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47093x0_2 : Sum (page 47093) 0 64 3839 := join (a:=0) (n:=32) (m:=32) (z:=19591) (w:=(-15752)) p47093x0_1 p47093x1_2
private theorem p47093x2_3 : Sum (page 47093) 64 32 (-20100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47093x3_4 : Sum (page 47093) 96 12 16560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47093x2_4 : Sum (page 47093) 64 44 (-3540) := join (a:=64) (n:=32) (m:=12) (z:=(-20100)) (w:=16560) p47093x2_3 p47093x3_4
private theorem p47093x0_4 : Sum (page 47093) 0 108 299 := join (a:=0) (n:=64) (m:=44) (z:=3839) (w:=(-3540)) p47093x0_2 p47093x2_4
private theorem r47093 : Mixed 47093 47094 := rect_one (certify (K:=192) (blocks:=108) (s:=470) (t:=299) (by decide +kernel) s47093x0_1 p47093x0_4 (by decide +kernel))
private theorem g47093 : Mixed 47094 47111 := from_sparse (skip_interval (n:=17) (w:=0x20181146020285c0602098101a02048200a02) (by decide +kernel))
private theorem s47111x0_1 : Sum (candidate 47111) 1 191 435 := checked (by decide +kernel)
private theorem p47111x0_1 : Sum (page 47111) 0 32 19544 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47111x1_2 : Sum (page 47111) 32 32 (-15711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47111x0_2 : Sum (page 47111) 0 64 3833 := join (a:=0) (n:=32) (m:=32) (z:=19544) (w:=(-15711)) p47111x0_1 p47111x1_2
private theorem p47111x2_3 : Sum (page 47111) 64 32 (-20056) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47111x3_4 : Sum (page 47111) 96 12 16553 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47111x2_4 : Sum (page 47111) 64 44 (-3503) := join (a:=64) (n:=32) (m:=12) (z:=(-20056)) (w:=16553) p47111x2_3 p47111x3_4
private theorem p47111x0_4 : Sum (page 47111) 0 108 330 := join (a:=0) (n:=64) (m:=44) (z:=3833) (w:=(-3503)) p47111x0_2 p47111x2_4
private theorem r47111 : Mixed 47111 47112 := rect_one (certify (K:=191) (blocks:=108) (s:=435) (t:=330) (by decide +kernel) s47111x0_1 p47111x0_4 (by decide +kernel))
private theorem g47111 : Mixed 47112 47119 := from_sparse (skip_interval (n:=7) (w:=0x80e040d8081608) (by decide +kernel))
private theorem s47119x0_1 : Sum (candidate 47119) 1 191 496 := checked (by decide +kernel)
private theorem p47119x0_1 : Sum (page 47119) 0 32 19548 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47119x1_2 : Sum (page 47119) 32 32 (-15746) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47119x0_2 : Sum (page 47119) 0 64 3802 := join (a:=0) (n:=32) (m:=32) (z:=19548) (w:=(-15746)) p47119x0_1 p47119x1_2
private theorem p47119x2_3 : Sum (page 47119) 64 32 (-20104) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47119x3_4 : Sum (page 47119) 96 12 16571 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47119x2_4 : Sum (page 47119) 64 44 (-3533) := join (a:=64) (n:=32) (m:=12) (z:=(-20104)) (w:=16571) p47119x2_3 p47119x3_4
private theorem p47119x0_4 : Sum (page 47119) 0 108 269 := join (a:=0) (n:=64) (m:=44) (z:=3802) (w:=(-3533)) p47119x0_2 p47119x2_4
private theorem r47119 : Mixed 47119 47120 := rect_one (certify (K:=191) (blocks:=108) (s:=496) (t:=269) (by decide +kernel) s47119x0_1 p47119x0_4 (by decide +kernel))
private theorem g47119 : Mixed 47120 47123 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s47123x0_1 : Sum (candidate 47123) 1 191 516 := checked (by decide +kernel)
private theorem p47123x0_1 : Sum (page 47123) 0 32 19529 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47123x1_2 : Sum (page 47123) 32 32 (-15767) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47123x0_2 : Sum (page 47123) 0 64 3762 := join (a:=0) (n:=32) (m:=32) (z:=19529) (w:=(-15767)) p47123x0_1 p47123x1_2
private theorem p47123x2_3 : Sum (page 47123) 64 32 (-20091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47123x3_4 : Sum (page 47123) 96 12 16578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47123x2_4 : Sum (page 47123) 64 44 (-3513) := join (a:=64) (n:=32) (m:=12) (z:=(-20091)) (w:=16578) p47123x2_3 p47123x3_4
private theorem p47123x0_4 : Sum (page 47123) 0 108 249 := join (a:=0) (n:=64) (m:=44) (z:=3762) (w:=(-3513)) p47123x0_2 p47123x2_4
private theorem r47123 : Mixed 47123 47124 := rect_one (certify (K:=191) (blocks:=108) (s:=516) (t:=249) (by decide +kernel) s47123x0_1 p47123x0_4 (by decide +kernel))
private theorem g47123 : Mixed 47124 47129 := from_sparse (skip_interval (n:=5) (w:=0x801808fa04) (by decide +kernel))
private theorem h0_1 : Mixed 46589 46590 := r46589
private theorem h1_2 : Mixed 46590 46591 := g46589
private theorem h2_3 : Mixed 46591 46592 := r46591
private theorem h1_3 : Mixed 46590 46592 := mixed_join (b:=46591) h1_2 h2_3
private theorem h0_3 : Mixed 46589 46592 := mixed_join (b:=46590) h0_1 h1_3
private theorem h3_4 : Mixed 46592 46601 := g46591
private theorem h4_5 : Mixed 46601 46602 := r46601
private theorem h5_6 : Mixed 46602 46619 := g46601
private theorem h4_6 : Mixed 46601 46619 := mixed_join (b:=46602) h4_5 h5_6
private theorem h3_6 : Mixed 46592 46619 := mixed_join (b:=46601) h3_4 h4_6
private theorem h0_6 : Mixed 46589 46619 := mixed_join (b:=46592) h0_3 h3_6
private theorem h6_7 : Mixed 46619 46620 := r46619
private theorem h7_8 : Mixed 46620 46633 := g46619
private theorem h8_9 : Mixed 46633 46634 := r46633
private theorem h7_9 : Mixed 46620 46634 := mixed_join (b:=46633) h7_8 h8_9
private theorem h6_9 : Mixed 46619 46634 := mixed_join (b:=46620) h6_7 h7_9
private theorem h9_10 : Mixed 46634 46639 := g46633
private theorem h10_11 : Mixed 46639 46640 := r46639
private theorem h11_12 : Mixed 46640 46643 := g46639
private theorem h10_12 : Mixed 46639 46643 := mixed_join (b:=46640) h10_11 h11_12
private theorem h9_12 : Mixed 46634 46643 := mixed_join (b:=46639) h9_10 h10_12
private theorem h6_12 : Mixed 46619 46643 := mixed_join (b:=46634) h6_9 h9_12
private theorem h0_12 : Mixed 46589 46643 := mixed_join (b:=46619) h0_6 h6_12
private theorem h12_13 : Mixed 46643 46644 := r46643
private theorem h13_14 : Mixed 46644 46649 := g46643
private theorem h14_15 : Mixed 46649 46650 := r46649
private theorem h13_15 : Mixed 46644 46650 := mixed_join (b:=46649) h13_14 h14_15
private theorem h12_15 : Mixed 46643 46650 := mixed_join (b:=46644) h12_13 h13_15
private theorem h15_16 : Mixed 46650 46663 := g46649
private theorem h16_17 : Mixed 46663 46664 := r46663
private theorem h17_18 : Mixed 46664 46679 := g46663
private theorem h16_18 : Mixed 46663 46679 := mixed_join (b:=46664) h16_17 h17_18
private theorem h15_18 : Mixed 46650 46679 := mixed_join (b:=46663) h15_16 h16_18
private theorem h12_18 : Mixed 46643 46679 := mixed_join (b:=46650) h12_15 h15_18
private theorem h18_19 : Mixed 46679 46680 := r46679
private theorem h19_20 : Mixed 46680 46681 := g46679
private theorem h20_21 : Mixed 46681 46682 := r46681
private theorem h19_21 : Mixed 46680 46682 := mixed_join (b:=46681) h19_20 h20_21
private theorem h18_21 : Mixed 46679 46682 := mixed_join (b:=46680) h18_19 h19_21
private theorem h21_22 : Mixed 46682 46687 := g46681
private theorem h22_23 : Mixed 46687 46688 := r46687
private theorem h23_24 : Mixed 46688 46691 := g46687
private theorem h22_24 : Mixed 46687 46691 := mixed_join (b:=46688) h22_23 h23_24
private theorem h21_24 : Mixed 46682 46691 := mixed_join (b:=46687) h21_22 h22_24
private theorem h18_24 : Mixed 46679 46691 := mixed_join (b:=46682) h18_21 h21_24
private theorem h12_24 : Mixed 46643 46691 := mixed_join (b:=46679) h12_18 h18_24
private theorem h0_24 : Mixed 46589 46691 := mixed_join (b:=46643) h0_12 h12_24
private theorem h24_25 : Mixed 46691 46692 := r46691
private theorem h25_26 : Mixed 46692 46703 := g46691
private theorem h26_27 : Mixed 46703 46704 := r46703
private theorem h25_27 : Mixed 46692 46704 := mixed_join (b:=46703) h25_26 h26_27
private theorem h24_27 : Mixed 46691 46704 := mixed_join (b:=46692) h24_25 h25_27
private theorem h27_28 : Mixed 46704 46723 := g46703
private theorem h28_29 : Mixed 46723 46724 := r46723
private theorem h29_30 : Mixed 46724 46727 := g46723
private theorem h28_30 : Mixed 46723 46727 := mixed_join (b:=46724) h28_29 h29_30
private theorem h27_30 : Mixed 46704 46727 := mixed_join (b:=46723) h27_28 h28_30
private theorem h24_30 : Mixed 46691 46727 := mixed_join (b:=46704) h24_27 h27_30
private theorem h30_31 : Mixed 46727 46728 := r46727
private theorem h31_32 : Mixed 46728 46747 := g46727
private theorem h32_33 : Mixed 46747 46748 := r46747
private theorem h31_33 : Mixed 46728 46748 := mixed_join (b:=46747) h31_32 h32_33
private theorem h30_33 : Mixed 46727 46748 := mixed_join (b:=46728) h30_31 h31_33
private theorem h33_34 : Mixed 46748 46751 := g46747
private theorem h34_35 : Mixed 46751 46752 := r46751
private theorem h35_36 : Mixed 46752 46757 := g46751
private theorem h34_36 : Mixed 46751 46757 := mixed_join (b:=46752) h34_35 h35_36
private theorem h33_36 : Mixed 46748 46757 := mixed_join (b:=46751) h33_34 h34_36
private theorem h30_36 : Mixed 46727 46757 := mixed_join (b:=46748) h30_33 h33_36
private theorem h24_36 : Mixed 46691 46757 := mixed_join (b:=46727) h24_30 h30_36
private theorem h36_37 : Mixed 46757 46758 := r46757
private theorem h37_38 : Mixed 46758 46769 := g46757
private theorem h38_39 : Mixed 46769 46770 := r46769
private theorem h37_39 : Mixed 46758 46770 := mixed_join (b:=46769) h37_38 h38_39
private theorem h36_39 : Mixed 46757 46770 := mixed_join (b:=46758) h36_37 h37_39
private theorem h39_40 : Mixed 46770 46771 := g46769
private theorem h40_41 : Mixed 46771 46772 := r46771
private theorem h41_42 : Mixed 46772 46807 := g46771
private theorem h40_42 : Mixed 46771 46807 := mixed_join (b:=46772) h40_41 h41_42
private theorem h39_42 : Mixed 46770 46807 := mixed_join (b:=46771) h39_40 h40_42
private theorem h36_42 : Mixed 46757 46807 := mixed_join (b:=46770) h36_39 h39_42
private theorem h42_43 : Mixed 46807 46808 := r46807
private theorem h43_44 : Mixed 46808 46811 := g46807
private theorem h44_45 : Mixed 46811 46812 := r46811
private theorem h43_45 : Mixed 46808 46812 := mixed_join (b:=46811) h43_44 h44_45
private theorem h42_45 : Mixed 46807 46812 := mixed_join (b:=46808) h42_43 h43_45
private theorem h45_46 : Mixed 46812 46817 := g46811
private theorem h46_47 : Mixed 46817 46818 := r46817
private theorem h47_48 : Mixed 46818 46819 := g46817
private theorem h46_48 : Mixed 46817 46819 := mixed_join (b:=46818) h46_47 h47_48
private theorem h45_48 : Mixed 46812 46819 := mixed_join (b:=46817) h45_46 h46_48
private theorem h42_48 : Mixed 46807 46819 := mixed_join (b:=46812) h42_45 h45_48
private theorem h36_48 : Mixed 46757 46819 := mixed_join (b:=46807) h36_42 h42_48
private theorem h24_48 : Mixed 46691 46819 := mixed_join (b:=46757) h24_36 h36_48
private theorem h0_48 : Mixed 46589 46819 := mixed_join (b:=46691) h0_24 h24_48
private theorem h48_49 : Mixed 46819 46820 := r46819
private theorem h49_50 : Mixed 46820 46829 := g46819
private theorem h50_51 : Mixed 46829 46830 := r46829
private theorem h49_51 : Mixed 46820 46830 := mixed_join (b:=46829) h49_50 h50_51
private theorem h48_51 : Mixed 46819 46830 := mixed_join (b:=46820) h48_49 h49_51
private theorem h51_52 : Mixed 46830 46831 := g46829
private theorem h52_53 : Mixed 46831 46832 := r46831
private theorem h53_54 : Mixed 46832 46853 := g46831
private theorem h52_54 : Mixed 46831 46853 := mixed_join (b:=46832) h52_53 h53_54
private theorem h51_54 : Mixed 46830 46853 := mixed_join (b:=46831) h51_52 h52_54
private theorem h48_54 : Mixed 46819 46853 := mixed_join (b:=46830) h48_51 h51_54
private theorem h54_55 : Mixed 46853 46854 := r46853
private theorem h55_56 : Mixed 46854 46861 := g46853
private theorem h56_57 : Mixed 46861 46862 := r46861
private theorem h55_57 : Mixed 46854 46862 := mixed_join (b:=46861) h55_56 h56_57
private theorem h54_57 : Mixed 46853 46862 := mixed_join (b:=46854) h54_55 h55_57
private theorem h57_58 : Mixed 46862 46867 := g46861
private theorem h58_59 : Mixed 46867 46868 := r46867
private theorem h59_60 : Mixed 46868 46877 := g46867
private theorem h58_60 : Mixed 46867 46877 := mixed_join (b:=46868) h58_59 h59_60
private theorem h57_60 : Mixed 46862 46877 := mixed_join (b:=46867) h57_58 h58_60
private theorem h54_60 : Mixed 46853 46877 := mixed_join (b:=46862) h54_57 h57_60
private theorem h48_60 : Mixed 46819 46877 := mixed_join (b:=46853) h48_54 h54_60
private theorem h60_61 : Mixed 46877 46878 := r46877
private theorem h61_62 : Mixed 46878 46889 := g46877
private theorem h62_63 : Mixed 46889 46890 := r46889
private theorem h61_63 : Mixed 46878 46890 := mixed_join (b:=46889) h61_62 h62_63
private theorem h60_63 : Mixed 46877 46890 := mixed_join (b:=46878) h60_61 h61_63
private theorem h63_64 : Mixed 46890 46901 := g46889
private theorem h64_65 : Mixed 46901 46902 := r46901
private theorem h65_66 : Mixed 46902 46919 := g46901
private theorem h64_66 : Mixed 46901 46919 := mixed_join (b:=46902) h64_65 h65_66
private theorem h63_66 : Mixed 46890 46919 := mixed_join (b:=46901) h63_64 h64_66
private theorem h60_66 : Mixed 46877 46919 := mixed_join (b:=46890) h60_63 h63_66
private theorem h66_67 : Mixed 46919 46920 := r46919
private theorem h67_68 : Mixed 46920 46933 := g46919
private theorem h68_69 : Mixed 46933 46934 := r46933
private theorem h67_69 : Mixed 46920 46934 := mixed_join (b:=46933) h67_68 h68_69
private theorem h66_69 : Mixed 46919 46934 := mixed_join (b:=46920) h66_67 h67_69
private theorem h69_70 : Mixed 46934 46957 := g46933
private theorem h70_71 : Mixed 46957 46958 := r46957
private theorem h71_72 : Mixed 46958 46993 := g46957
private theorem h70_72 : Mixed 46957 46993 := mixed_join (b:=46958) h70_71 h71_72
private theorem h69_72 : Mixed 46934 46993 := mixed_join (b:=46957) h69_70 h70_72
private theorem h66_72 : Mixed 46919 46993 := mixed_join (b:=46934) h66_69 h69_72
private theorem h60_72 : Mixed 46877 46993 := mixed_join (b:=46919) h60_66 h66_72
private theorem h48_72 : Mixed 46819 46993 := mixed_join (b:=46877) h48_60 h60_72
private theorem h72_73 : Mixed 46993 46994 := r46993
private theorem h73_74 : Mixed 46994 46997 := g46993
private theorem h74_75 : Mixed 46997 46998 := r46997
private theorem h73_75 : Mixed 46994 46998 := mixed_join (b:=46997) h73_74 h74_75
private theorem h72_75 : Mixed 46993 46998 := mixed_join (b:=46994) h72_73 h73_75
private theorem h75_76 : Mixed 46998 47017 := g46997
private theorem h76_77 : Mixed 47017 47018 := r47017
private theorem h77_78 : Mixed 47018 47041 := g47017
private theorem h76_78 : Mixed 47017 47041 := mixed_join (b:=47018) h76_77 h77_78
private theorem h75_78 : Mixed 46998 47041 := mixed_join (b:=47017) h75_76 h76_78
private theorem h72_78 : Mixed 46993 47041 := mixed_join (b:=46998) h72_75 h75_78
private theorem h78_79 : Mixed 47041 47042 := r47041
private theorem h79_80 : Mixed 47042 47051 := g47041
private theorem h80_81 : Mixed 47051 47052 := r47051
private theorem h79_81 : Mixed 47042 47052 := mixed_join (b:=47051) h79_80 h80_81
private theorem h78_81 : Mixed 47041 47052 := mixed_join (b:=47042) h78_79 h79_81
private theorem h81_82 : Mixed 47052 47057 := g47051
private theorem h82_83 : Mixed 47057 47058 := r47057
private theorem h83_84 : Mixed 47058 47059 := g47057
private theorem h82_84 : Mixed 47057 47059 := mixed_join (b:=47058) h82_83 h83_84
private theorem h81_84 : Mixed 47052 47059 := mixed_join (b:=47057) h81_82 h82_84
private theorem h78_84 : Mixed 47041 47059 := mixed_join (b:=47052) h78_81 h81_84
private theorem h72_84 : Mixed 46993 47059 := mixed_join (b:=47041) h72_78 h78_84
private theorem h84_85 : Mixed 47059 47060 := r47059
private theorem h85_86 : Mixed 47060 47087 := g47059
private theorem h86_87 : Mixed 47087 47088 := r47087
private theorem h85_87 : Mixed 47060 47088 := mixed_join (b:=47087) h85_86 h86_87
private theorem h84_87 : Mixed 47059 47088 := mixed_join (b:=47060) h84_85 h85_87
private theorem h87_88 : Mixed 47088 47093 := g47087
private theorem h88_89 : Mixed 47093 47094 := r47093
private theorem h89_90 : Mixed 47094 47111 := g47093
private theorem h88_90 : Mixed 47093 47111 := mixed_join (b:=47094) h88_89 h89_90
private theorem h87_90 : Mixed 47088 47111 := mixed_join (b:=47093) h87_88 h88_90
private theorem h84_90 : Mixed 47059 47111 := mixed_join (b:=47088) h84_87 h87_90
private theorem h90_91 : Mixed 47111 47112 := r47111
private theorem h91_92 : Mixed 47112 47119 := g47111
private theorem h92_93 : Mixed 47119 47120 := r47119
private theorem h91_93 : Mixed 47112 47120 := mixed_join (b:=47119) h91_92 h92_93
private theorem h90_93 : Mixed 47111 47120 := mixed_join (b:=47112) h90_91 h91_93
private theorem h93_94 : Mixed 47120 47123 := g47119
private theorem h94_95 : Mixed 47123 47124 := r47123
private theorem h95_96 : Mixed 47124 47129 := g47123
private theorem h94_96 : Mixed 47123 47129 := mixed_join (b:=47124) h94_95 h95_96
private theorem h93_96 : Mixed 47120 47129 := mixed_join (b:=47123) h93_94 h94_96
private theorem h90_96 : Mixed 47111 47129 := mixed_join (b:=47120) h90_93 h93_96
private theorem h84_96 : Mixed 47059 47129 := mixed_join (b:=47111) h84_90 h90_96
private theorem h72_96 : Mixed 46993 47129 := mixed_join (b:=47059) h72_84 h84_96
private theorem h48_96 : Mixed 46819 47129 := mixed_join (b:=46993) h48_72 h72_96
private theorem h0_96 : Mixed 46589 47129 := mixed_join (b:=46819) h0_48 h48_96
public theorem rows : Mixed 46589 47129 := h0_96
end ButheNumeric.Rect.RectGroup102
