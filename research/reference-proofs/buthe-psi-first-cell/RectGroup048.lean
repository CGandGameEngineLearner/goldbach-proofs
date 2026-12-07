module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup048
private theorem s19777x0_1 : Sum (candidate 19777) 1 192 507 := checked (by decide +kernel)
private theorem s19777x1_2 : Sum (candidate 19777) 193 103 100 := checked (by decide +kernel)
private theorem s19777x0_2 : Sum (candidate 19777) 1 295 607 := join (a:=1) (n:=192) (m:=103) (z:=507) (w:=100) s19777x0_1 s19777x1_2
private theorem p19777x0_1 : Sum (page 19777) 0 32 46555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19777x1_2 : Sum (page 19777) 32 32 (-37532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19777x2_3 : Sum (page 19777) 64 32 (-47941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19777x1_3 : Sum (page 19777) 32 64 (-85473) := join (a:=32) (n:=32) (m:=32) (z:=(-37532)) (w:=(-47941)) p19777x1_2 p19777x2_3
private theorem p19777x0_3 : Sum (page 19777) 0 96 (-38918) := join (a:=0) (n:=32) (m:=64) (z:=46555) (w:=(-85473)) p19777x0_1 p19777x1_3
private theorem p19777x3_4 : Sum (page 19777) 96 32 33981 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19777x4_5 : Sum (page 19777) 128 32 5071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19777x5_6 : Sum (page 19777) 160 7 29055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19777x4_6 : Sum (page 19777) 128 39 34126 := join (a:=128) (n:=32) (m:=7) (z:=5071) (w:=29055) p19777x4_5 p19777x5_6
private theorem p19777x3_6 : Sum (page 19777) 96 71 68107 := join (a:=96) (n:=32) (m:=39) (z:=33981) (w:=34126) p19777x3_4 p19777x4_6
private theorem p19777x0_6 : Sum (page 19777) 0 167 29189 := join (a:=0) (n:=96) (m:=71) (z:=(-38918)) (w:=68107) p19777x0_3 p19777x3_6
private theorem r19777 : Mixed 19777 19778 := rect_one (certify (K:=295) (blocks:=167) (s:=607) (t:=29189) (by decide +kernel) s19777x0_2 p19777x0_6 (by decide +kernel))
private theorem g19777 : Mixed 19778 19793 := from_sparse (skip_interval (n:=15) (w:=0x403602038105e02018209202418100602) (by decide +kernel))
private theorem s19793x0_1 : Sum (candidate 19793) 1 192 612 := checked (by decide +kernel)
private theorem s19793x1_2 : Sum (candidate 19793) 193 103 (-3) := checked (by decide +kernel)
private theorem s19793x0_2 : Sum (candidate 19793) 1 295 609 := join (a:=1) (n:=192) (m:=103) (z:=612) (w:=(-3)) s19793x0_1 s19793x1_2
private theorem p19793x0_1 : Sum (page 19793) 0 32 46522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19793x1_2 : Sum (page 19793) 32 32 (-37522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19793x2_3 : Sum (page 19793) 64 32 (-47841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19793x1_3 : Sum (page 19793) 32 64 (-85363) := join (a:=32) (n:=32) (m:=32) (z:=(-37522)) (w:=(-47841)) p19793x1_2 p19793x2_3
private theorem p19793x0_3 : Sum (page 19793) 0 96 (-38841) := join (a:=0) (n:=32) (m:=64) (z:=46522) (w:=(-85363)) p19793x0_1 p19793x1_3
private theorem p19793x3_4 : Sum (page 19793) 96 32 33967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19793x4_5 : Sum (page 19793) 128 32 5019 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19793x5_6 : Sum (page 19793) 160 7 29042 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19793x4_6 : Sum (page 19793) 128 39 34061 := join (a:=128) (n:=32) (m:=7) (z:=5019) (w:=29042) p19793x4_5 p19793x5_6
private theorem p19793x3_6 : Sum (page 19793) 96 71 68028 := join (a:=96) (n:=32) (m:=39) (z:=33967) (w:=34061) p19793x3_4 p19793x4_6
private theorem p19793x0_6 : Sum (page 19793) 0 167 29187 := join (a:=0) (n:=96) (m:=71) (z:=(-38841)) (w:=68028) p19793x0_3 p19793x3_6
private theorem r19793 : Mixed 19793 19794 := rect_one (certify (K:=295) (blocks:=167) (s:=609) (t:=29187) (by decide +kernel) s19793x0_2 p19793x0_6 (by decide +kernel))
private theorem g19793 : Mixed 19794 19801 := from_sparse (skip_interval (n:=7) (w:=0x201a02018100a02) (by decide +kernel))
private theorem s19801x0_1 : Sum (candidate 19801) 1 192 731 := checked (by decide +kernel)
private theorem s19801x1_2 : Sum (candidate 19801) 193 103 (-12) := checked (by decide +kernel)
private theorem s19801x0_2 : Sum (candidate 19801) 1 295 719 := join (a:=1) (n:=192) (m:=103) (z:=731) (w:=(-12)) s19801x0_1 s19801x1_2
private theorem p19801x0_1 : Sum (page 19801) 0 32 46514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19801x1_2 : Sum (page 19801) 32 32 (-37467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19801x2_3 : Sum (page 19801) 64 32 (-47909) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19801x1_3 : Sum (page 19801) 32 64 (-85376) := join (a:=32) (n:=32) (m:=32) (z:=(-37467)) (w:=(-47909)) p19801x1_2 p19801x2_3
private theorem p19801x0_3 : Sum (page 19801) 0 96 (-38862) := join (a:=0) (n:=32) (m:=64) (z:=46514) (w:=(-85376)) p19801x0_1 p19801x1_3
private theorem p19801x3_4 : Sum (page 19801) 96 32 33943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19801x4_5 : Sum (page 19801) 128 32 5006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19801x5_6 : Sum (page 19801) 160 7 28990 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19801x4_6 : Sum (page 19801) 128 39 33996 := join (a:=128) (n:=32) (m:=7) (z:=5006) (w:=28990) p19801x4_5 p19801x5_6
private theorem p19801x3_6 : Sum (page 19801) 96 71 67939 := join (a:=96) (n:=32) (m:=39) (z:=33943) (w:=33996) p19801x3_4 p19801x4_6
private theorem p19801x0_6 : Sum (page 19801) 0 167 29077 := join (a:=0) (n:=96) (m:=71) (z:=(-38862)) (w:=67939) p19801x0_3 p19801x3_6
private theorem r19801 : Mixed 19801 19802 := rect_one (certify (K:=295) (blocks:=167) (s:=719) (t:=29077) (by decide +kernel) s19801x0_2 p19801x0_6 (by decide +kernel))
private theorem g19801 : Mixed 19802 19813 := from_sparse (skip_interval (n:=11) (w:=0x101602048803a02028100602) (by decide +kernel))
private theorem s19813x0_1 : Sum (candidate 19813) 1 192 538 := checked (by decide +kernel)
private theorem s19813x1_2 : Sum (candidate 19813) 193 103 149 := checked (by decide +kernel)
private theorem s19813x0_2 : Sum (candidate 19813) 1 295 687 := join (a:=1) (n:=192) (m:=103) (z:=538) (w:=149) s19813x0_1 s19813x1_2
private theorem p19813x0_1 : Sum (page 19813) 0 32 46525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19813x1_2 : Sum (page 19813) 32 32 (-37513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19813x2_3 : Sum (page 19813) 64 32 (-47832) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19813x1_3 : Sum (page 19813) 32 64 (-85345) := join (a:=32) (n:=32) (m:=32) (z:=(-37513)) (w:=(-47832)) p19813x1_2 p19813x2_3
private theorem p19813x0_3 : Sum (page 19813) 0 96 (-38820) := join (a:=0) (n:=32) (m:=64) (z:=46525) (w:=(-85345)) p19813x0_1 p19813x1_3
private theorem p19813x3_4 : Sum (page 19813) 96 32 33962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19813x4_5 : Sum (page 19813) 128 32 5003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19813x5_6 : Sum (page 19813) 160 7 28964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19813x4_6 : Sum (page 19813) 128 39 33967 := join (a:=128) (n:=32) (m:=7) (z:=5003) (w:=28964) p19813x4_5 p19813x5_6
private theorem p19813x3_6 : Sum (page 19813) 96 71 67929 := join (a:=96) (n:=32) (m:=39) (z:=33962) (w:=33967) p19813x3_4 p19813x4_6
private theorem p19813x0_6 : Sum (page 19813) 0 167 29109 := join (a:=0) (n:=96) (m:=71) (z:=(-38820)) (w:=67929) p19813x0_3 p19813x3_6
private theorem r19813 : Mixed 19813 19814 := rect_one (certify (K:=295) (blocks:=167) (s:=687) (t:=29109) (by decide +kernel) s19813x0_2 p19813x0_6 (by decide +kernel))
private theorem g19813 : Mixed 19814 19819 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s19819x0_1 : Sum (candidate 19819) 1 192 428 := checked (by decide +kernel)
private theorem s19819x1_2 : Sum (candidate 19819) 193 103 212 := checked (by decide +kernel)
private theorem s19819x0_2 : Sum (candidate 19819) 1 295 640 := join (a:=1) (n:=192) (m:=103) (z:=428) (w:=212) s19819x0_1 s19819x1_2
private theorem p19819x0_1 : Sum (page 19819) 0 32 46448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19819x1_2 : Sum (page 19819) 32 32 (-37423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19819x2_3 : Sum (page 19819) 64 32 (-47769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19819x1_3 : Sum (page 19819) 32 64 (-85192) := join (a:=32) (n:=32) (m:=32) (z:=(-37423)) (w:=(-47769)) p19819x1_2 p19819x2_3
private theorem p19819x0_3 : Sum (page 19819) 0 96 (-38744) := join (a:=0) (n:=32) (m:=64) (z:=46448) (w:=(-85192)) p19819x0_1 p19819x1_3
private theorem p19819x3_4 : Sum (page 19819) 96 32 33906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19819x4_5 : Sum (page 19819) 128 32 5022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19819x5_6 : Sum (page 19819) 160 7 28972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19819x4_6 : Sum (page 19819) 128 39 33994 := join (a:=128) (n:=32) (m:=7) (z:=5022) (w:=28972) p19819x4_5 p19819x5_6
private theorem p19819x3_6 : Sum (page 19819) 96 71 67900 := join (a:=96) (n:=32) (m:=39) (z:=33906) (w:=33994) p19819x3_4 p19819x4_6
private theorem p19819x0_6 : Sum (page 19819) 0 167 29156 := join (a:=0) (n:=96) (m:=71) (z:=(-38744)) (w:=67900) p19819x0_3 p19819x3_6
private theorem r19819 : Mixed 19819 19820 := rect_one (certify (K:=295) (blocks:=167) (s:=640) (t:=29156) (by decide +kernel) s19819x0_2 p19819x0_6 (by decide +kernel))
private theorem g19819 : Mixed 19820 19841 := from_sparse (skip_interval (n:=21) (w:=0x8001808a604028080608038089e04048083210158080604) (by decide +kernel))
private theorem s19841x0_1 : Sum (candidate 19841) 1 192 476 := checked (by decide +kernel)
private theorem s19841x1_2 : Sum (candidate 19841) 193 102 147 := checked (by decide +kernel)
private theorem s19841x0_2 : Sum (candidate 19841) 1 294 623 := join (a:=1) (n:=192) (m:=102) (z:=476) (w:=147) s19841x0_1 s19841x1_2
private theorem p19841x0_1 : Sum (page 19841) 0 32 46466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19841x1_2 : Sum (page 19841) 32 32 (-37405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19841x2_3 : Sum (page 19841) 64 32 (-47753) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19841x1_3 : Sum (page 19841) 32 64 (-85158) := join (a:=32) (n:=32) (m:=32) (z:=(-37405)) (w:=(-47753)) p19841x1_2 p19841x2_3
private theorem p19841x0_3 : Sum (page 19841) 0 96 (-38692) := join (a:=0) (n:=32) (m:=64) (z:=46466) (w:=(-85158)) p19841x0_1 p19841x1_3
private theorem p19841x3_4 : Sum (page 19841) 96 32 33821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19841x4_5 : Sum (page 19841) 128 32 4986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19841x5_6 : Sum (page 19841) 160 7 28957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19841x4_6 : Sum (page 19841) 128 39 33943 := join (a:=128) (n:=32) (m:=7) (z:=4986) (w:=28957) p19841x4_5 p19841x5_6
private theorem p19841x3_6 : Sum (page 19841) 96 71 67764 := join (a:=96) (n:=32) (m:=39) (z:=33821) (w:=33943) p19841x3_4 p19841x4_6
private theorem p19841x0_6 : Sum (page 19841) 0 167 29072 := join (a:=0) (n:=96) (m:=71) (z:=(-38692)) (w:=67764) p19841x0_3 p19841x3_6
private theorem r19841 : Mixed 19841 19842 := rect_one (certify (K:=294) (blocks:=167) (s:=623) (t:=29072) (by decide +kernel) s19841x0_2 p19841x0_6 (by decide +kernel))
private theorem g19841 : Mixed 19842 19843 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s19843x0_1 : Sum (candidate 19843) 1 192 416 := checked (by decide +kernel)
private theorem s19843x1_2 : Sum (candidate 19843) 193 102 84 := checked (by decide +kernel)
private theorem s19843x0_2 : Sum (candidate 19843) 1 294 500 := join (a:=1) (n:=192) (m:=102) (z:=416) (w:=84) s19843x0_1 s19843x1_2
private theorem p19843x0_1 : Sum (page 19843) 0 32 46435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19843x1_2 : Sum (page 19843) 32 32 (-37319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19843x2_3 : Sum (page 19843) 64 32 (-47757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19843x1_3 : Sum (page 19843) 32 64 (-85076) := join (a:=32) (n:=32) (m:=32) (z:=(-37319)) (w:=(-47757)) p19843x1_2 p19843x2_3
private theorem p19843x0_3 : Sum (page 19843) 0 96 (-38641) := join (a:=0) (n:=32) (m:=64) (z:=46435) (w:=(-85076)) p19843x0_1 p19843x1_3
private theorem p19843x3_4 : Sum (page 19843) 96 32 33871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19843x4_5 : Sum (page 19843) 128 32 5017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19843x5_6 : Sum (page 19843) 160 7 28948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19843x4_6 : Sum (page 19843) 128 39 33965 := join (a:=128) (n:=32) (m:=7) (z:=5017) (w:=28948) p19843x4_5 p19843x5_6
private theorem p19843x3_6 : Sum (page 19843) 96 71 67836 := join (a:=96) (n:=32) (m:=39) (z:=33871) (w:=33965) p19843x3_4 p19843x4_6
private theorem p19843x0_6 : Sum (page 19843) 0 167 29195 := join (a:=0) (n:=96) (m:=71) (z:=(-38641)) (w:=67836) p19843x0_3 p19843x3_6
private theorem r19843 : Mixed 19843 19844 := rect_one (certify (K:=294) (blocks:=167) (s:=500) (t:=29195) (by decide +kernel) s19843x0_2 p19843x0_6 (by decide +kernel))
private theorem g19843 : Mixed 19844 19853 := from_sparse (skip_interval (n:=9) (w:=0x4018082e082c808a204) (by decide +kernel))
private theorem s19853x0_1 : Sum (candidate 19853) 1 192 504 := checked (by decide +kernel)
private theorem s19853x1_2 : Sum (candidate 19853) 193 102 140 := checked (by decide +kernel)
private theorem s19853x0_2 : Sum (candidate 19853) 1 294 644 := join (a:=1) (n:=192) (m:=102) (z:=504) (w:=140) s19853x0_1 s19853x1_2
private theorem p19853x0_1 : Sum (page 19853) 0 32 46432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19853x1_2 : Sum (page 19853) 32 32 (-37464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19853x2_3 : Sum (page 19853) 64 32 (-47781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19853x1_3 : Sum (page 19853) 32 64 (-85245) := join (a:=32) (n:=32) (m:=32) (z:=(-37464)) (w:=(-47781)) p19853x1_2 p19853x2_3
private theorem p19853x0_3 : Sum (page 19853) 0 96 (-38813) := join (a:=0) (n:=32) (m:=64) (z:=46432) (w:=(-85245)) p19853x0_1 p19853x1_3
private theorem p19853x3_4 : Sum (page 19853) 96 32 33885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19853x4_5 : Sum (page 19853) 128 32 5026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19853x5_6 : Sum (page 19853) 160 7 28953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19853x4_6 : Sum (page 19853) 128 39 33979 := join (a:=128) (n:=32) (m:=7) (z:=5026) (w:=28953) p19853x4_5 p19853x5_6
private theorem p19853x3_6 : Sum (page 19853) 96 71 67864 := join (a:=96) (n:=32) (m:=39) (z:=33885) (w:=33979) p19853x3_4 p19853x4_6
private theorem p19853x0_6 : Sum (page 19853) 0 167 29051 := join (a:=0) (n:=96) (m:=71) (z:=(-38813)) (w:=67864) p19853x0_3 p19853x3_6
private theorem r19853 : Mixed 19853 19854 := rect_one (certify (K:=294) (blocks:=167) (s:=644) (t:=29051) (by decide +kernel) s19853x0_2 p19853x0_6 (by decide +kernel))
private theorem g19853 : Mixed 19854 19861 := from_sparse (skip_interval (n:=7) (w:=0x100e02018400a02) (by decide +kernel))
private theorem s19861x0_1 : Sum (candidate 19861) 1 192 459 := checked (by decide +kernel)
private theorem s19861x1_2 : Sum (candidate 19861) 193 102 93 := checked (by decide +kernel)
private theorem s19861x0_2 : Sum (candidate 19861) 1 294 552 := join (a:=1) (n:=192) (m:=102) (z:=459) (w:=93) s19861x0_1 s19861x1_2
private theorem p19861x0_1 : Sum (page 19861) 0 32 46369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19861x1_2 : Sum (page 19861) 32 32 (-37312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19861x2_3 : Sum (page 19861) 64 32 (-47699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19861x1_3 : Sum (page 19861) 32 64 (-85011) := join (a:=32) (n:=32) (m:=32) (z:=(-37312)) (w:=(-47699)) p19861x1_2 p19861x2_3
private theorem p19861x0_3 : Sum (page 19861) 0 96 (-38642) := join (a:=0) (n:=32) (m:=64) (z:=46369) (w:=(-85011)) p19861x0_1 p19861x1_3
private theorem p19861x3_4 : Sum (page 19861) 96 32 33830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19861x4_5 : Sum (page 19861) 128 32 5037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19861x5_6 : Sum (page 19861) 160 7 28918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19861x4_6 : Sum (page 19861) 128 39 33955 := join (a:=128) (n:=32) (m:=7) (z:=5037) (w:=28918) p19861x4_5 p19861x5_6
private theorem p19861x3_6 : Sum (page 19861) 96 71 67785 := join (a:=96) (n:=32) (m:=39) (z:=33830) (w:=33955) p19861x3_4 p19861x4_6
private theorem p19861x0_6 : Sum (page 19861) 0 167 29143 := join (a:=0) (n:=96) (m:=71) (z:=(-38642)) (w:=67785) p19861x0_3 p19861x3_6
private theorem r19861 : Mixed 19861 19862 := rect_one (certify (K:=294) (blocks:=167) (s:=552) (t:=29143) (by decide +kernel) s19861x0_2 p19861x0_6 (by decide +kernel))
private theorem g19861 : Mixed 19862 19867 := from_sparse (skip_interval (n:=5) (w:=0x2028201202) (by decide +kernel))
private theorem s19867x0_1 : Sum (candidate 19867) 1 192 576 := checked (by decide +kernel)
private theorem s19867x1_2 : Sum (candidate 19867) 193 102 34 := checked (by decide +kernel)
private theorem s19867x0_2 : Sum (candidate 19867) 1 294 610 := join (a:=1) (n:=192) (m:=102) (z:=576) (w:=34) s19867x0_1 s19867x1_2
private theorem p19867x0_1 : Sum (page 19867) 0 32 46376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19867x1_2 : Sum (page 19867) 32 32 (-37383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19867x2_3 : Sum (page 19867) 64 32 (-47688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19867x1_3 : Sum (page 19867) 32 64 (-85071) := join (a:=32) (n:=32) (m:=32) (z:=(-37383)) (w:=(-47688)) p19867x1_2 p19867x2_3
private theorem p19867x0_3 : Sum (page 19867) 0 96 (-38695) := join (a:=0) (n:=32) (m:=64) (z:=46376) (w:=(-85071)) p19867x0_1 p19867x1_3
private theorem p19867x3_4 : Sum (page 19867) 96 32 33861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19867x4_5 : Sum (page 19867) 128 32 5023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19867x5_6 : Sum (page 19867) 160 7 28896 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19867x4_6 : Sum (page 19867) 128 39 33919 := join (a:=128) (n:=32) (m:=7) (z:=5023) (w:=28896) p19867x4_5 p19867x5_6
private theorem p19867x3_6 : Sum (page 19867) 96 71 67780 := join (a:=96) (n:=32) (m:=39) (z:=33861) (w:=33919) p19867x3_4 p19867x4_6
private theorem p19867x0_6 : Sum (page 19867) 0 167 29085 := join (a:=0) (n:=96) (m:=71) (z:=(-38695)) (w:=67780) p19867x0_3 p19867x3_6
private theorem r19867 : Mixed 19867 19868 := rect_one (certify (K:=294) (blocks:=167) (s:=610) (t:=29085) (by decide +kernel) s19867x0_2 p19867x0_6 (by decide +kernel))
private theorem g19867 : Mixed 19868 19889 := from_sparse (skip_interval (n:=21) (w:=0x10018080a041d8081208338081604018080e200f8080604) (by decide +kernel))
private theorem s19889x0_1 : Sum (candidate 19889) 1 192 579 := checked (by decide +kernel)
private theorem s19889x1_2 : Sum (candidate 19889) 193 102 62 := checked (by decide +kernel)
private theorem s19889x0_2 : Sum (candidate 19889) 1 294 641 := join (a:=1) (n:=192) (m:=102) (z:=579) (w:=62) s19889x0_1 s19889x1_2
private theorem p19889x0_1 : Sum (page 19889) 0 32 46345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19889x1_2 : Sum (page 19889) 32 32 (-37338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19889x2_3 : Sum (page 19889) 64 32 (-47662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19889x1_3 : Sum (page 19889) 32 64 (-85000) := join (a:=32) (n:=32) (m:=32) (z:=(-37338)) (w:=(-47662)) p19889x1_2 p19889x2_3
private theorem p19889x0_3 : Sum (page 19889) 0 96 (-38655) := join (a:=0) (n:=32) (m:=64) (z:=46345) (w:=(-85000)) p19889x0_1 p19889x1_3
private theorem p19889x3_4 : Sum (page 19889) 96 32 33826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19889x4_5 : Sum (page 19889) 128 32 5011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19889x5_6 : Sum (page 19889) 160 7 28872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19889x4_6 : Sum (page 19889) 128 39 33883 := join (a:=128) (n:=32) (m:=7) (z:=5011) (w:=28872) p19889x4_5 p19889x5_6
private theorem p19889x3_6 : Sum (page 19889) 96 71 67709 := join (a:=96) (n:=32) (m:=39) (z:=33826) (w:=33883) p19889x3_4 p19889x4_6
private theorem p19889x0_6 : Sum (page 19889) 0 167 29054 := join (a:=0) (n:=96) (m:=71) (z:=(-38655)) (w:=67709) p19889x0_3 p19889x3_6
private theorem r19889 : Mixed 19889 19890 := rect_one (certify (K:=294) (blocks:=167) (s:=641) (t:=29054) (by decide +kernel) s19889x0_2 p19889x0_6 (by decide +kernel))
private theorem g19889 : Mixed 19890 19891 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s19891x0_1 : Sum (candidate 19891) 1 192 634 := checked (by decide +kernel)
private theorem s19891x1_2 : Sum (candidate 19891) 193 101 (-61) := checked (by decide +kernel)
private theorem s19891x0_2 : Sum (candidate 19891) 1 293 573 := join (a:=1) (n:=192) (m:=101) (z:=634) (w:=(-61)) s19891x0_1 s19891x1_2
private theorem p19891x0_1 : Sum (page 19891) 0 32 46237 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19891x1_2 : Sum (page 19891) 32 32 (-37261) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19891x2_3 : Sum (page 19891) 64 32 (-47676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19891x1_3 : Sum (page 19891) 32 64 (-84937) := join (a:=32) (n:=32) (m:=32) (z:=(-37261)) (w:=(-47676)) p19891x1_2 p19891x2_3
private theorem p19891x0_3 : Sum (page 19891) 0 96 (-38700) := join (a:=0) (n:=32) (m:=64) (z:=46237) (w:=(-84937)) p19891x0_1 p19891x1_3
private theorem p19891x3_4 : Sum (page 19891) 96 32 33827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19891x4_5 : Sum (page 19891) 128 32 5018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19891x5_6 : Sum (page 19891) 160 7 28876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19891x4_6 : Sum (page 19891) 128 39 33894 := join (a:=128) (n:=32) (m:=7) (z:=5018) (w:=28876) p19891x4_5 p19891x5_6
private theorem p19891x3_6 : Sum (page 19891) 96 71 67721 := join (a:=96) (n:=32) (m:=39) (z:=33827) (w:=33894) p19891x3_4 p19891x4_6
private theorem p19891x0_6 : Sum (page 19891) 0 167 29021 := join (a:=0) (n:=96) (m:=71) (z:=(-38700)) (w:=67721) p19891x0_3 p19891x3_6
private theorem r19891 : Mixed 19891 19892 := rect_one (certify (K:=293) (blocks:=167) (s:=573) (t:=29021) (by decide +kernel) s19891x0_2 p19891x0_6 (by decide +kernel))
private theorem g19891 : Mixed 19892 19913 := from_sparse (skip_interval (n:=21) (w:=0x8018085604088080640068080e040d808ca08028080604) (by decide +kernel))
private theorem s19913x0_1 : Sum (candidate 19913) 1 192 528 := checked (by decide +kernel)
private theorem s19913x1_2 : Sum (candidate 19913) 193 101 83 := checked (by decide +kernel)
private theorem s19913x0_2 : Sum (candidate 19913) 1 293 611 := join (a:=1) (n:=192) (m:=101) (z:=528) (w:=83) s19913x0_1 s19913x1_2
private theorem p19913x0_1 : Sum (page 19913) 0 32 46245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19913x1_2 : Sum (page 19913) 32 32 (-37266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19913x2_3 : Sum (page 19913) 64 32 (-47635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19913x1_3 : Sum (page 19913) 32 64 (-84901) := join (a:=32) (n:=32) (m:=32) (z:=(-37266)) (w:=(-47635)) p19913x1_2 p19913x2_3
private theorem p19913x0_3 : Sum (page 19913) 0 96 (-38656) := join (a:=0) (n:=32) (m:=64) (z:=46245) (w:=(-84901)) p19913x0_1 p19913x1_3
private theorem p19913x3_4 : Sum (page 19913) 96 32 33741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19913x4_5 : Sum (page 19913) 128 32 5015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19913x5_6 : Sum (page 19913) 160 7 28883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19913x4_6 : Sum (page 19913) 128 39 33898 := join (a:=128) (n:=32) (m:=7) (z:=5015) (w:=28883) p19913x4_5 p19913x5_6
private theorem p19913x3_6 : Sum (page 19913) 96 71 67639 := join (a:=96) (n:=32) (m:=39) (z:=33741) (w:=33898) p19913x3_4 p19913x4_6
private theorem p19913x0_6 : Sum (page 19913) 0 167 28983 := join (a:=0) (n:=96) (m:=71) (z:=(-38656)) (w:=67639) p19913x0_3 p19913x3_6
private theorem r19913 : Mixed 19913 19914 := rect_one (certify (K:=293) (blocks:=167) (s:=611) (t:=28983) (by decide +kernel) s19913x0_2 p19913x0_6 (by decide +kernel))
private theorem g19913 : Mixed 19914 19919 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s19919x0_1 : Sum (candidate 19919) 1 192 516 := checked (by decide +kernel)
private theorem s19919x1_2 : Sum (candidate 19919) 193 101 88 := checked (by decide +kernel)
private theorem s19919x0_2 : Sum (candidate 19919) 1 293 604 := join (a:=1) (n:=192) (m:=101) (z:=516) (w:=88) s19919x0_1 s19919x1_2
private theorem p19919x0_1 : Sum (page 19919) 0 32 46219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19919x1_2 : Sum (page 19919) 32 32 (-37216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19919x2_3 : Sum (page 19919) 64 32 (-47552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19919x1_3 : Sum (page 19919) 32 64 (-84768) := join (a:=32) (n:=32) (m:=32) (z:=(-37216)) (w:=(-47552)) p19919x1_2 p19919x2_3
private theorem p19919x0_3 : Sum (page 19919) 0 96 (-38549) := join (a:=0) (n:=32) (m:=64) (z:=46219) (w:=(-84768)) p19919x0_1 p19919x1_3
private theorem p19919x3_4 : Sum (page 19919) 96 32 33699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19919x4_5 : Sum (page 19919) 128 32 4974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19919x5_6 : Sum (page 19919) 160 7 28866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19919x4_6 : Sum (page 19919) 128 39 33840 := join (a:=128) (n:=32) (m:=7) (z:=4974) (w:=28866) p19919x4_5 p19919x5_6
private theorem p19919x3_6 : Sum (page 19919) 96 71 67539 := join (a:=96) (n:=32) (m:=39) (z:=33699) (w:=33840) p19919x3_4 p19919x4_6
private theorem p19919x0_6 : Sum (page 19919) 0 167 28990 := join (a:=0) (n:=96) (m:=71) (z:=(-38549)) (w:=67539) p19919x0_3 p19919x3_6
private theorem r19919 : Mixed 19919 19920 := rect_one (certify (K:=293) (blocks:=167) (s:=604) (t:=28990) (by decide +kernel) s19919x0_2 p19919x0_6 (by decide +kernel))
private theorem g19919 : Mixed 19920 19927 := from_sparse (skip_interval (n:=7) (w:=0x83204018081610) (by decide +kernel))
private theorem s19927x0_1 : Sum (candidate 19927) 1 192 587 := checked (by decide +kernel)
private theorem s19927x1_2 : Sum (candidate 19927) 193 101 140 := checked (by decide +kernel)
private theorem s19927x0_2 : Sum (candidate 19927) 1 293 727 := join (a:=1) (n:=192) (m:=101) (z:=587) (w:=140) s19927x0_1 s19927x1_2
private theorem p19927x0_1 : Sum (page 19927) 0 32 46254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19927x1_2 : Sum (page 19927) 32 32 (-37333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19927x2_3 : Sum (page 19927) 64 32 (-47589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19927x1_3 : Sum (page 19927) 32 64 (-84922) := join (a:=32) (n:=32) (m:=32) (z:=(-37333)) (w:=(-47589)) p19927x1_2 p19927x2_3
private theorem p19927x0_3 : Sum (page 19927) 0 96 (-38668) := join (a:=0) (n:=32) (m:=64) (z:=46254) (w:=(-84922)) p19927x0_1 p19927x1_3
private theorem p19927x3_4 : Sum (page 19927) 96 32 33720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19927x4_5 : Sum (page 19927) 128 32 5000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19927x5_6 : Sum (page 19927) 160 7 28815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19927x4_6 : Sum (page 19927) 128 39 33815 := join (a:=128) (n:=32) (m:=7) (z:=5000) (w:=28815) p19927x4_5 p19927x5_6
private theorem p19927x3_6 : Sum (page 19927) 96 71 67535 := join (a:=96) (n:=32) (m:=39) (z:=33720) (w:=33815) p19927x3_4 p19927x4_6
private theorem p19927x0_6 : Sum (page 19927) 0 167 28867 := join (a:=0) (n:=96) (m:=71) (z:=(-38668)) (w:=67535) p19927x0_3 p19927x3_6
private theorem r19927 : Mixed 19927 19928 := rect_one (certify (K:=293) (blocks:=167) (s:=727) (t:=28867) (by decide +kernel) s19927x0_2 p19927x0_6 (by decide +kernel))
private theorem g19927 : Mixed 19928 19937 := from_sparse (skip_interval (n:=9) (w:=0x20048083e04098080608) (by decide +kernel))
private theorem s19937x0_1 : Sum (candidate 19937) 1 192 492 := checked (by decide +kernel)
private theorem s19937x1_2 : Sum (candidate 19937) 193 103 292 := checked (by decide +kernel)
private theorem s19937x0_2 : Sum (candidate 19937) 1 295 784 := join (a:=1) (n:=192) (m:=103) (z:=492) (w:=292) s19937x0_1 s19937x1_2
private theorem p19937x0_1 : Sum (page 19937) 0 32 46229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19937x1_2 : Sum (page 19937) 32 32 (-37219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19937x2_3 : Sum (page 19937) 64 32 (-47486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19937x1_3 : Sum (page 19937) 32 64 (-84705) := join (a:=32) (n:=32) (m:=32) (z:=(-37219)) (w:=(-47486)) p19937x1_2 p19937x2_3
private theorem p19937x0_3 : Sum (page 19937) 0 96 (-38476) := join (a:=0) (n:=32) (m:=64) (z:=46229) (w:=(-84705)) p19937x0_1 p19937x1_3
private theorem p19937x3_4 : Sum (page 19937) 96 32 33697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19937x4_5 : Sum (page 19937) 128 32 4985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19937x5_6 : Sum (page 19937) 160 6 26741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19937x4_6 : Sum (page 19937) 128 38 31726 := join (a:=128) (n:=32) (m:=6) (z:=4985) (w:=26741) p19937x4_5 p19937x5_6
private theorem p19937x3_6 : Sum (page 19937) 96 70 65423 := join (a:=96) (n:=32) (m:=38) (z:=33697) (w:=31726) p19937x3_4 p19937x4_6
private theorem p19937x0_6 : Sum (page 19937) 0 166 26947 := join (a:=0) (n:=96) (m:=70) (z:=(-38476)) (w:=65423) p19937x0_3 p19937x3_6
private theorem r19937 : Mixed 19937 19938 := rect_one (certify (K:=295) (blocks:=166) (s:=784) (t:=26947) (by decide +kernel) s19937x0_2 p19937x0_6 (by decide +kernel))
private theorem g19937 : Mixed 19938 19949 := from_sparse (skip_interval (n:=11) (w:=0x10060202820620201810fe02) (by decide +kernel))
private theorem s19949x0_1 : Sum (candidate 19949) 1 192 567 := checked (by decide +kernel)
private theorem s19949x1_2 : Sum (candidate 19949) 193 102 175 := checked (by decide +kernel)
private theorem s19949x0_2 : Sum (candidate 19949) 1 294 742 := join (a:=1) (n:=192) (m:=102) (z:=567) (w:=175) s19949x0_1 s19949x1_2
private theorem p19949x0_1 : Sum (page 19949) 0 32 46174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19949x1_2 : Sum (page 19949) 32 32 (-37196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19949x2_3 : Sum (page 19949) 64 32 (-47514) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19949x1_3 : Sum (page 19949) 32 64 (-84710) := join (a:=32) (n:=32) (m:=32) (z:=(-37196)) (w:=(-47514)) p19949x1_2 p19949x2_3
private theorem p19949x0_3 : Sum (page 19949) 0 96 (-38536) := join (a:=0) (n:=32) (m:=64) (z:=46174) (w:=(-84710)) p19949x0_1 p19949x1_3
private theorem p19949x3_4 : Sum (page 19949) 96 32 33719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19949x4_5 : Sum (page 19949) 128 32 4999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19949x5_6 : Sum (page 19949) 160 6 26713 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19949x4_6 : Sum (page 19949) 128 38 31712 := join (a:=128) (n:=32) (m:=6) (z:=4999) (w:=26713) p19949x4_5 p19949x5_6
private theorem p19949x3_6 : Sum (page 19949) 96 70 65431 := join (a:=96) (n:=32) (m:=38) (z:=33719) (w:=31712) p19949x3_4 p19949x4_6
private theorem p19949x0_6 : Sum (page 19949) 0 166 26895 := join (a:=0) (n:=96) (m:=70) (z:=(-38536)) (w:=65431) p19949x0_3 p19949x3_6
private theorem r19949 : Mixed 19949 19950 := rect_one (certify (K:=294) (blocks:=166) (s:=742) (t:=26895) (by decide +kernel) s19949x0_2 p19949x0_6 (by decide +kernel))
private theorem g19949 : Mixed 19950 19961 := from_sparse (skip_interval (n:=11) (w:=0x200602038100a020d8408e02) (by decide +kernel))
private theorem s19961x0_1 : Sum (candidate 19961) 1 192 651 := checked (by decide +kernel)
private theorem s19961x1_2 : Sum (candidate 19961) 193 102 135 := checked (by decide +kernel)
private theorem s19961x0_2 : Sum (candidate 19961) 1 294 786 := join (a:=1) (n:=192) (m:=102) (z:=651) (w:=135) s19961x0_1 s19961x1_2
private theorem p19961x0_1 : Sum (page 19961) 0 32 46140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19961x1_2 : Sum (page 19961) 32 32 (-37142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19961x2_3 : Sum (page 19961) 64 32 (-47466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19961x1_3 : Sum (page 19961) 32 64 (-84608) := join (a:=32) (n:=32) (m:=32) (z:=(-37142)) (w:=(-47466)) p19961x1_2 p19961x2_3
private theorem p19961x0_3 : Sum (page 19961) 0 96 (-38468) := join (a:=0) (n:=32) (m:=64) (z:=46140) (w:=(-84608)) p19961x0_1 p19961x1_3
private theorem p19961x3_4 : Sum (page 19961) 96 32 33614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19961x4_5 : Sum (page 19961) 128 32 4990 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19961x5_6 : Sum (page 19961) 160 6 26715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19961x4_6 : Sum (page 19961) 128 38 31705 := join (a:=128) (n:=32) (m:=6) (z:=4990) (w:=26715) p19961x4_5 p19961x5_6
private theorem p19961x3_6 : Sum (page 19961) 96 70 65319 := join (a:=96) (n:=32) (m:=38) (z:=33614) (w:=31705) p19961x3_4 p19961x4_6
private theorem p19961x0_6 : Sum (page 19961) 0 166 26851 := join (a:=0) (n:=96) (m:=70) (z:=(-38468)) (w:=65319) p19961x0_3 p19961x3_6
private theorem r19961 : Mixed 19961 19962 := rect_one (certify (K:=294) (blocks:=166) (s:=786) (t:=26851) (by decide +kernel) s19961x0_2 p19961x0_6 (by decide +kernel))
private theorem g19961 : Mixed 19962 19963 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s19963x0_1 : Sum (candidate 19963) 1 192 671 := checked (by decide +kernel)
private theorem s19963x1_2 : Sum (candidate 19963) 193 102 101 := checked (by decide +kernel)
private theorem s19963x0_2 : Sum (candidate 19963) 1 294 772 := join (a:=1) (n:=192) (m:=102) (z:=671) (w:=101) s19963x0_1 s19963x1_2
private theorem p19963x0_1 : Sum (page 19963) 0 32 46108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19963x1_2 : Sum (page 19963) 32 32 (-37108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19963x2_3 : Sum (page 19963) 64 32 (-47488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19963x1_3 : Sum (page 19963) 32 64 (-84596) := join (a:=32) (n:=32) (m:=32) (z:=(-37108)) (w:=(-47488)) p19963x1_2 p19963x2_3
private theorem p19963x0_3 : Sum (page 19963) 0 96 (-38488) := join (a:=0) (n:=32) (m:=64) (z:=46108) (w:=(-84596)) p19963x0_1 p19963x1_3
private theorem p19963x3_4 : Sum (page 19963) 96 32 33628 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19963x4_5 : Sum (page 19963) 128 32 4998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19963x5_6 : Sum (page 19963) 160 6 26727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19963x4_6 : Sum (page 19963) 128 38 31725 := join (a:=128) (n:=32) (m:=6) (z:=4998) (w:=26727) p19963x4_5 p19963x5_6
private theorem p19963x3_6 : Sum (page 19963) 96 70 65353 := join (a:=96) (n:=32) (m:=38) (z:=33628) (w:=31725) p19963x3_4 p19963x4_6
private theorem p19963x0_6 : Sum (page 19963) 0 166 26865 := join (a:=0) (n:=96) (m:=70) (z:=(-38488)) (w:=65353) p19963x0_3 p19963x3_6
private theorem r19963 : Mixed 19963 19964 := rect_one (certify (K:=294) (blocks:=166) (s:=772) (t:=26865) (by decide +kernel) s19963x0_2 p19963x0_6 (by decide +kernel))
private theorem g19963 : Mixed 19964 19973 := from_sparse (skip_interval (n:=9) (w:=0x4048082627148080604) (by decide +kernel))
private theorem s19973x0_1 : Sum (candidate 19973) 1 192 559 := checked (by decide +kernel)
private theorem s19973x1_2 : Sum (candidate 19973) 193 102 185 := checked (by decide +kernel)
private theorem s19973x0_2 : Sum (candidate 19973) 1 294 744 := join (a:=1) (n:=192) (m:=102) (z:=559) (w:=185) s19973x0_1 s19973x1_2
private theorem p19973x0_1 : Sum (page 19973) 0 32 46094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19973x1_2 : Sum (page 19973) 32 32 (-37233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19973x2_3 : Sum (page 19973) 64 32 (-47385) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19973x1_3 : Sum (page 19973) 32 64 (-84618) := join (a:=32) (n:=32) (m:=32) (z:=(-37233)) (w:=(-47385)) p19973x1_2 p19973x2_3
private theorem p19973x0_3 : Sum (page 19973) 0 96 (-38524) := join (a:=0) (n:=32) (m:=64) (z:=46094) (w:=(-84618)) p19973x0_1 p19973x1_3
private theorem p19973x3_4 : Sum (page 19973) 96 32 33663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19973x4_5 : Sum (page 19973) 128 32 5022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19973x5_6 : Sum (page 19973) 160 6 26732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19973x4_6 : Sum (page 19973) 128 38 31754 := join (a:=128) (n:=32) (m:=6) (z:=5022) (w:=26732) p19973x4_5 p19973x5_6
private theorem p19973x3_6 : Sum (page 19973) 96 70 65417 := join (a:=96) (n:=32) (m:=38) (z:=33663) (w:=31754) p19973x3_4 p19973x4_6
private theorem p19973x0_6 : Sum (page 19973) 0 166 26893 := join (a:=0) (n:=96) (m:=70) (z:=(-38524)) (w:=65417) p19973x0_3 p19973x3_6
private theorem r19973 : Mixed 19973 19974 := rect_one (certify (K:=294) (blocks:=166) (s:=744) (t:=26893) (by decide +kernel) s19973x0_2 p19973x0_6 (by decide +kernel))
private theorem g19973 : Mixed 19974 19979 := from_sparse (skip_interval (n:=5) (w:=0x2018203202) (by decide +kernel))
private theorem s19979x0_1 : Sum (candidate 19979) 1 192 557 := checked (by decide +kernel)
private theorem s19979x1_2 : Sum (candidate 19979) 193 102 180 := checked (by decide +kernel)
private theorem s19979x0_2 : Sum (candidate 19979) 1 294 737 := join (a:=1) (n:=192) (m:=102) (z:=557) (w:=180) s19979x0_1 s19979x1_2
private theorem p19979x0_1 : Sum (page 19979) 0 32 46145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19979x1_2 : Sum (page 19979) 32 32 (-37159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19979x2_3 : Sum (page 19979) 64 32 (-47448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19979x1_3 : Sum (page 19979) 32 64 (-84607) := join (a:=32) (n:=32) (m:=32) (z:=(-37159)) (w:=(-47448)) p19979x1_2 p19979x2_3
private theorem p19979x0_3 : Sum (page 19979) 0 96 (-38462) := join (a:=0) (n:=32) (m:=64) (z:=46145) (w:=(-84607)) p19979x0_1 p19979x1_3
private theorem p19979x3_4 : Sum (page 19979) 96 32 33663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19979x4_5 : Sum (page 19979) 128 32 4975 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19979x5_6 : Sum (page 19979) 160 6 26724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19979x4_6 : Sum (page 19979) 128 38 31699 := join (a:=128) (n:=32) (m:=6) (z:=4975) (w:=26724) p19979x4_5 p19979x5_6
private theorem p19979x3_6 : Sum (page 19979) 96 70 65362 := join (a:=96) (n:=32) (m:=38) (z:=33663) (w:=31699) p19979x3_4 p19979x4_6
private theorem p19979x0_6 : Sum (page 19979) 0 166 26900 := join (a:=0) (n:=96) (m:=70) (z:=(-38462)) (w:=65362) p19979x0_3 p19979x3_6
private theorem r19979 : Mixed 19979 19980 := rect_one (certify (K:=294) (blocks:=166) (s:=737) (t:=26900) (by decide +kernel) s19979x0_2 p19979x0_6 (by decide +kernel))
private theorem g19979 : Mixed 19980 19991 := from_sparse (skip_interval (n:=11) (w:=0x81204058080a10018081a04) (by decide +kernel))
private theorem s19991x0_1 : Sum (candidate 19991) 1 192 495 := checked (by decide +kernel)
private theorem s19991x1_2 : Sum (candidate 19991) 193 102 205 := checked (by decide +kernel)
private theorem s19991x0_2 : Sum (candidate 19991) 1 294 700 := join (a:=1) (n:=192) (m:=102) (z:=495) (w:=205) s19991x0_1 s19991x1_2
private theorem p19991x0_1 : Sum (page 19991) 0 32 46041 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19991x1_2 : Sum (page 19991) 32 32 (-37105) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19991x2_3 : Sum (page 19991) 64 32 (-47371) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19991x1_3 : Sum (page 19991) 32 64 (-84476) := join (a:=32) (n:=32) (m:=32) (z:=(-37105)) (w:=(-47371)) p19991x1_2 p19991x2_3
private theorem p19991x0_3 : Sum (page 19991) 0 96 (-38435) := join (a:=0) (n:=32) (m:=64) (z:=46041) (w:=(-84476)) p19991x0_1 p19991x1_3
private theorem p19991x3_4 : Sum (page 19991) 96 32 33696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19991x4_5 : Sum (page 19991) 128 32 4985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19991x5_6 : Sum (page 19991) 160 6 26691 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19991x4_6 : Sum (page 19991) 128 38 31676 := join (a:=128) (n:=32) (m:=6) (z:=4985) (w:=26691) p19991x4_5 p19991x5_6
private theorem p19991x3_6 : Sum (page 19991) 96 70 65372 := join (a:=96) (n:=32) (m:=38) (z:=33696) (w:=31676) p19991x3_4 p19991x4_6
private theorem p19991x0_6 : Sum (page 19991) 0 166 26937 := join (a:=0) (n:=96) (m:=70) (z:=(-38435)) (w:=65372) p19991x0_3 p19991x3_6
private theorem r19991 : Mixed 19991 19992 := rect_one (certify (K:=294) (blocks:=166) (s:=700) (t:=26937) (by decide +kernel) s19991x0_2 p19991x0_6 (by decide +kernel))
private theorem g19991 : Mixed 19992 19993 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s19993x0_1 : Sum (candidate 19993) 1 192 610 := checked (by decide +kernel)
private theorem s19993x1_2 : Sum (candidate 19993) 193 102 204 := checked (by decide +kernel)
private theorem s19993x0_2 : Sum (candidate 19993) 1 294 814 := join (a:=1) (n:=192) (m:=102) (z:=610) (w:=204) s19993x0_1 s19993x1_2
private theorem p19993x0_1 : Sum (page 19993) 0 32 46087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19993x1_2 : Sum (page 19993) 32 32 (-37136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19993x2_3 : Sum (page 19993) 64 32 (-47395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19993x1_3 : Sum (page 19993) 32 64 (-84531) := join (a:=32) (n:=32) (m:=32) (z:=(-37136)) (w:=(-47395)) p19993x1_2 p19993x2_3
private theorem p19993x0_3 : Sum (page 19993) 0 96 (-38444) := join (a:=0) (n:=32) (m:=64) (z:=46087) (w:=(-84531)) p19993x0_1 p19993x1_3
private theorem p19993x3_4 : Sum (page 19993) 96 32 33654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19993x4_5 : Sum (page 19993) 128 32 4925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19993x5_6 : Sum (page 19993) 160 6 26688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19993x4_6 : Sum (page 19993) 128 38 31613 := join (a:=128) (n:=32) (m:=6) (z:=4925) (w:=26688) p19993x4_5 p19993x5_6
private theorem p19993x3_6 : Sum (page 19993) 96 70 65267 := join (a:=96) (n:=32) (m:=38) (z:=33654) (w:=31613) p19993x3_4 p19993x4_6
private theorem p19993x0_6 : Sum (page 19993) 0 166 26823 := join (a:=0) (n:=96) (m:=70) (z:=(-38444)) (w:=65267) p19993x0_3 p19993x3_6
private theorem r19993 : Mixed 19993 19994 := rect_one (certify (K:=294) (blocks:=166) (s:=814) (t:=26823) (by decide +kernel) s19993x0_2 p19993x0_6 (by decide +kernel))
private theorem g19993 : Mixed 19994 19997 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s19997x0_1 : Sum (candidate 19997) 1 192 631 := checked (by decide +kernel)
private theorem s19997x1_2 : Sum (candidate 19997) 193 102 293 := checked (by decide +kernel)
private theorem s19997x0_2 : Sum (candidate 19997) 1 294 924 := join (a:=1) (n:=192) (m:=102) (z:=631) (w:=293) s19997x0_1 s19997x1_2
private theorem p19997x0_1 : Sum (page 19997) 0 32 46046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19997x1_2 : Sum (page 19997) 32 32 (-37174) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19997x2_3 : Sum (page 19997) 64 32 (-47401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19997x1_3 : Sum (page 19997) 32 64 (-84575) := join (a:=32) (n:=32) (m:=32) (z:=(-37174)) (w:=(-47401)) p19997x1_2 p19997x2_3
private theorem p19997x0_3 : Sum (page 19997) 0 96 (-38529) := join (a:=0) (n:=32) (m:=64) (z:=46046) (w:=(-84575)) p19997x0_1 p19997x1_3
private theorem p19997x3_4 : Sum (page 19997) 96 32 33625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19997x4_5 : Sum (page 19997) 128 32 4951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19997x5_6 : Sum (page 19997) 160 6 26666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19997x4_6 : Sum (page 19997) 128 38 31617 := join (a:=128) (n:=32) (m:=6) (z:=4951) (w:=26666) p19997x4_5 p19997x5_6
private theorem p19997x3_6 : Sum (page 19997) 96 70 65242 := join (a:=96) (n:=32) (m:=38) (z:=33625) (w:=31617) p19997x3_4 p19997x4_6
private theorem p19997x0_6 : Sum (page 19997) 0 166 26713 := join (a:=0) (n:=96) (m:=70) (z:=(-38529)) (w:=65242) p19997x0_3 p19997x3_6
private theorem r19997 : Mixed 19997 19998 := rect_one (certify (K:=294) (blocks:=166) (s:=924) (t:=26713) (by decide +kernel) s19997x0_2 p19997x0_6 (by decide +kernel))
private theorem g19997 : Mixed 19998 20011 := from_sparse (skip_interval (n:=13) (w:=0x205820a20202810a602018800e02) (by decide +kernel))
private theorem s20011x0_1 : Sum (candidate 20011) 1 192 491 := checked (by decide +kernel)
private theorem s20011x1_2 : Sum (candidate 20011) 193 101 208 := checked (by decide +kernel)
private theorem s20011x0_2 : Sum (candidate 20011) 1 293 699 := join (a:=1) (n:=192) (m:=101) (z:=491) (w:=208) s20011x0_1 s20011x1_2
private theorem p20011x0_1 : Sum (page 20011) 0 32 46013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20011x1_2 : Sum (page 20011) 32 32 (-37087) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20011x2_3 : Sum (page 20011) 64 32 (-47328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20011x1_3 : Sum (page 20011) 32 64 (-84415) := join (a:=32) (n:=32) (m:=32) (z:=(-37087)) (w:=(-47328)) p20011x1_2 p20011x2_3
private theorem p20011x0_3 : Sum (page 20011) 0 96 (-38402) := join (a:=0) (n:=32) (m:=64) (z:=46013) (w:=(-84415)) p20011x0_1 p20011x1_3
private theorem p20011x3_4 : Sum (page 20011) 96 32 33593 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20011x4_5 : Sum (page 20011) 128 32 5015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20011x5_6 : Sum (page 20011) 160 6 26638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20011x4_6 : Sum (page 20011) 128 38 31653 := join (a:=128) (n:=32) (m:=6) (z:=5015) (w:=26638) p20011x4_5 p20011x5_6
private theorem p20011x3_6 : Sum (page 20011) 96 70 65246 := join (a:=96) (n:=32) (m:=38) (z:=33593) (w:=31653) p20011x3_4 p20011x4_6
private theorem p20011x0_6 : Sum (page 20011) 0 166 26844 := join (a:=0) (n:=96) (m:=70) (z:=(-38402)) (w:=65246) p20011x0_3 p20011x3_6
private theorem r20011 : Mixed 20011 20012 := rect_one (certify (K:=293) (blocks:=166) (s:=699) (t:=26844) (by decide +kernel) s20011x0_2 p20011x0_6 (by decide +kernel))
private theorem g20011 : Mixed 20012 20021 := from_sparse (skip_interval (n:=9) (w:=0x4018084a10028080604) (by decide +kernel))
private theorem s20021x0_1 : Sum (candidate 20021) 1 192 544 := checked (by decide +kernel)
private theorem s20021x1_2 : Sum (candidate 20021) 193 101 230 := checked (by decide +kernel)
private theorem s20021x0_2 : Sum (candidate 20021) 1 293 774 := join (a:=1) (n:=192) (m:=101) (z:=544) (w:=230) s20021x0_1 s20021x1_2
private theorem p20021x0_1 : Sum (page 20021) 0 32 45970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20021x1_2 : Sum (page 20021) 32 32 (-37061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20021x2_3 : Sum (page 20021) 64 32 (-47336) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20021x1_3 : Sum (page 20021) 32 64 (-84397) := join (a:=32) (n:=32) (m:=32) (z:=(-37061)) (w:=(-47336)) p20021x1_2 p20021x2_3
private theorem p20021x0_3 : Sum (page 20021) 0 96 (-38427) := join (a:=0) (n:=32) (m:=64) (z:=45970) (w:=(-84397)) p20021x0_1 p20021x1_3
private theorem p20021x3_4 : Sum (page 20021) 96 32 33570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20021x4_5 : Sum (page 20021) 128 32 4991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20021x5_6 : Sum (page 20021) 160 6 26635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20021x4_6 : Sum (page 20021) 128 38 31626 := join (a:=128) (n:=32) (m:=6) (z:=4991) (w:=26635) p20021x4_5 p20021x5_6
private theorem p20021x3_6 : Sum (page 20021) 96 70 65196 := join (a:=96) (n:=32) (m:=38) (z:=33570) (w:=31626) p20021x3_4 p20021x4_6
private theorem p20021x0_6 : Sum (page 20021) 0 166 26769 := join (a:=0) (n:=96) (m:=70) (z:=(-38427)) (w:=65196) p20021x0_3 p20021x3_6
private theorem r20021 : Mixed 20021 20022 := rect_one (certify (K:=293) (blocks:=166) (s:=774) (t:=26769) (by decide +kernel) s20021x0_2 p20021x0_6 (by decide +kernel))
private theorem g20021 : Mixed 20022 20023 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s20023x0_1 : Sum (candidate 20023) 1 192 504 := checked (by decide +kernel)
private theorem s20023x1_2 : Sum (candidate 20023) 193 101 217 := checked (by decide +kernel)
private theorem s20023x0_2 : Sum (candidate 20023) 1 293 721 := join (a:=1) (n:=192) (m:=101) (z:=504) (w:=217) s20023x0_1 s20023x1_2
private theorem p20023x0_1 : Sum (page 20023) 0 32 45979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20023x1_2 : Sum (page 20023) 32 32 (-37063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20023x2_3 : Sum (page 20023) 64 32 (-47292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20023x1_3 : Sum (page 20023) 32 64 (-84355) := join (a:=32) (n:=32) (m:=32) (z:=(-37063)) (w:=(-47292)) p20023x1_2 p20023x2_3
private theorem p20023x0_3 : Sum (page 20023) 0 96 (-38376) := join (a:=0) (n:=32) (m:=64) (z:=45979) (w:=(-84355)) p20023x0_1 p20023x1_3
private theorem p20023x3_4 : Sum (page 20023) 96 32 33610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20023x4_5 : Sum (page 20023) 128 32 4956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20023x5_6 : Sum (page 20023) 160 6 26632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20023x4_6 : Sum (page 20023) 128 38 31588 := join (a:=128) (n:=32) (m:=6) (z:=4956) (w:=26632) p20023x4_5 p20023x5_6
private theorem p20023x3_6 : Sum (page 20023) 96 70 65198 := join (a:=96) (n:=32) (m:=38) (z:=33610) (w:=31588) p20023x3_4 p20023x4_6
private theorem p20023x0_6 : Sum (page 20023) 0 166 26822 := join (a:=0) (n:=96) (m:=70) (z:=(-38376)) (w:=65198) p20023x0_3 p20023x3_6
private theorem r20023 : Mixed 20023 20024 := rect_one (certify (K:=293) (blocks:=166) (s:=721) (t:=26822) (by decide +kernel) s20023x0_2 p20023x0_6 (by decide +kernel))
private theorem g20023 : Mixed 20024 20029 := from_sparse (skip_interval (n:=5) (w:=0x4038081208) (by decide +kernel))
private theorem s20029x0_1 : Sum (candidate 20029) 1 192 516 := checked (by decide +kernel)
private theorem s20029x1_2 : Sum (candidate 20029) 193 101 245 := checked (by decide +kernel)
private theorem s20029x0_2 : Sum (candidate 20029) 1 293 761 := join (a:=1) (n:=192) (m:=101) (z:=516) (w:=245) s20029x0_1 s20029x1_2
private theorem p20029x0_1 : Sum (page 20029) 0 32 45964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20029x1_2 : Sum (page 20029) 32 32 (-37092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20029x2_3 : Sum (page 20029) 64 32 (-47298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20029x1_3 : Sum (page 20029) 32 64 (-84390) := join (a:=32) (n:=32) (m:=32) (z:=(-37092)) (w:=(-47298)) p20029x1_2 p20029x2_3
private theorem p20029x0_3 : Sum (page 20029) 0 96 (-38426) := join (a:=0) (n:=32) (m:=64) (z:=45964) (w:=(-84390)) p20029x0_1 p20029x1_3
private theorem p20029x3_4 : Sum (page 20029) 96 32 33585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20029x4_5 : Sum (page 20029) 128 32 4991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20029x5_6 : Sum (page 20029) 160 6 26632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20029x4_6 : Sum (page 20029) 128 38 31623 := join (a:=128) (n:=32) (m:=6) (z:=4991) (w:=26632) p20029x4_5 p20029x5_6
private theorem p20029x3_6 : Sum (page 20029) 96 70 65208 := join (a:=96) (n:=32) (m:=38) (z:=33585) (w:=31623) p20029x3_4 p20029x4_6
private theorem p20029x0_6 : Sum (page 20029) 0 166 26782 := join (a:=0) (n:=96) (m:=70) (z:=(-38426)) (w:=65208) p20029x0_3 p20029x3_6
private theorem r20029 : Mixed 20029 20030 := rect_one (certify (K:=293) (blocks:=166) (s:=761) (t:=26782) (by decide +kernel) s20029x0_2 p20029x0_6 (by decide +kernel))
private theorem g20029 : Mixed 20030 20047 := from_sparse (skip_interval (n:=17) (w:=0x2028101202188203a02018100a02069000602) (by decide +kernel))
private theorem s20047x0_1 : Sum (candidate 20047) 1 192 571 := checked (by decide +kernel)
private theorem s20047x1_2 : Sum (candidate 20047) 193 101 224 := checked (by decide +kernel)
private theorem s20047x0_2 : Sum (candidate 20047) 1 293 795 := join (a:=1) (n:=192) (m:=101) (z:=571) (w:=224) s20047x0_1 s20047x1_2
private theorem p20047x0_1 : Sum (page 20047) 0 32 45971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20047x1_2 : Sum (page 20047) 32 32 (-37085) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20047x2_3 : Sum (page 20047) 64 32 (-47292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20047x1_3 : Sum (page 20047) 32 64 (-84377) := join (a:=32) (n:=32) (m:=32) (z:=(-37085)) (w:=(-47292)) p20047x1_2 p20047x2_3
private theorem p20047x0_3 : Sum (page 20047) 0 96 (-38406) := join (a:=0) (n:=32) (m:=64) (z:=45971) (w:=(-84377)) p20047x0_1 p20047x1_3
private theorem p20047x3_4 : Sum (page 20047) 96 32 33566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20047x4_5 : Sum (page 20047) 128 32 4954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20047x5_6 : Sum (page 20047) 160 6 26634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20047x4_6 : Sum (page 20047) 128 38 31588 := join (a:=128) (n:=32) (m:=6) (z:=4954) (w:=26634) p20047x4_5 p20047x5_6
private theorem p20047x3_6 : Sum (page 20047) 96 70 65154 := join (a:=96) (n:=32) (m:=38) (z:=33566) (w:=31588) p20047x3_4 p20047x4_6
private theorem p20047x0_6 : Sum (page 20047) 0 166 26748 := join (a:=0) (n:=96) (m:=70) (z:=(-38406)) (w:=65154) p20047x0_3 p20047x3_6
private theorem r20047 : Mixed 20047 20048 := rect_one (certify (K:=293) (blocks:=166) (s:=795) (t:=26748) (by decide +kernel) s20047x0_2 p20047x0_6 (by decide +kernel))
private theorem g20047 : Mixed 20048 20051 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s20051x0_1 : Sum (candidate 20051) 1 192 596 := checked (by decide +kernel)
private theorem s20051x1_2 : Sum (candidate 20051) 193 101 214 := checked (by decide +kernel)
private theorem s20051x0_2 : Sum (candidate 20051) 1 293 810 := join (a:=1) (n:=192) (m:=101) (z:=596) (w:=214) s20051x0_1 s20051x1_2
private theorem p20051x0_1 : Sum (page 20051) 0 32 45947 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20051x1_2 : Sum (page 20051) 32 32 (-37049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20051x2_3 : Sum (page 20051) 64 32 (-47274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20051x1_3 : Sum (page 20051) 32 64 (-84323) := join (a:=32) (n:=32) (m:=32) (z:=(-37049)) (w:=(-47274)) p20051x1_2 p20051x2_3
private theorem p20051x0_3 : Sum (page 20051) 0 96 (-38376) := join (a:=0) (n:=32) (m:=64) (z:=45947) (w:=(-84323)) p20051x0_1 p20051x1_3
private theorem p20051x3_4 : Sum (page 20051) 96 32 33535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20051x4_5 : Sum (page 20051) 128 32 4944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20051x5_6 : Sum (page 20051) 160 6 26630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20051x4_6 : Sum (page 20051) 128 38 31574 := join (a:=128) (n:=32) (m:=6) (z:=4944) (w:=26630) p20051x4_5 p20051x5_6
private theorem p20051x3_6 : Sum (page 20051) 96 70 65109 := join (a:=96) (n:=32) (m:=38) (z:=33535) (w:=31574) p20051x3_4 p20051x4_6
private theorem p20051x0_6 : Sum (page 20051) 0 166 26733 := join (a:=0) (n:=96) (m:=70) (z:=(-38376)) (w:=65109) p20051x0_3 p20051x3_6
private theorem r20051 : Mixed 20051 20052 := rect_one (certify (K:=293) (blocks:=166) (s:=810) (t:=26733) (by decide +kernel) s20051x0_2 p20051x0_6 (by decide +kernel))
private theorem g20051 : Mixed 20052 20063 := from_sparse (skip_interval (n:=11) (w:=0x83604068083e08018081604) (by decide +kernel))
private theorem s20063x0_1 : Sum (candidate 20063) 1 192 587 := checked (by decide +kernel)
private theorem s20063x1_2 : Sum (candidate 20063) 193 101 235 := checked (by decide +kernel)
private theorem s20063x0_2 : Sum (candidate 20063) 1 293 822 := join (a:=1) (n:=192) (m:=101) (z:=587) (w:=235) s20063x0_1 s20063x1_2
private theorem p20063x0_1 : Sum (page 20063) 0 32 45853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20063x1_2 : Sum (page 20063) 32 32 (-36966) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20063x2_3 : Sum (page 20063) 64 32 (-47219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20063x1_3 : Sum (page 20063) 32 64 (-84185) := join (a:=32) (n:=32) (m:=32) (z:=(-36966)) (w:=(-47219)) p20063x1_2 p20063x2_3
private theorem p20063x0_3 : Sum (page 20063) 0 96 (-38332) := join (a:=0) (n:=32) (m:=64) (z:=45853) (w:=(-84185)) p20063x0_1 p20063x1_3
private theorem p20063x3_4 : Sum (page 20063) 96 32 33516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20063x4_5 : Sum (page 20063) 128 32 4947 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20063x5_6 : Sum (page 20063) 160 6 26590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20063x4_6 : Sum (page 20063) 128 38 31537 := join (a:=128) (n:=32) (m:=6) (z:=4947) (w:=26590) p20063x4_5 p20063x5_6
private theorem p20063x3_6 : Sum (page 20063) 96 70 65053 := join (a:=96) (n:=32) (m:=38) (z:=33516) (w:=31537) p20063x3_4 p20063x4_6
private theorem p20063x0_6 : Sum (page 20063) 0 166 26721 := join (a:=0) (n:=96) (m:=70) (z:=(-38332)) (w:=65053) p20063x0_3 p20063x3_6
private theorem r20063 : Mixed 20063 20064 := rect_one (certify (K:=293) (blocks:=166) (s:=822) (t:=26721) (by decide +kernel) s20063x0_2 p20063x0_6 (by decide +kernel))
private theorem g20063 : Mixed 20064 20071 := from_sparse (skip_interval (n:=7) (w:=0x80e04018080a20) (by decide +kernel))
private theorem s20071x0_1 : Sum (candidate 20071) 1 192 549 := checked (by decide +kernel)
private theorem s20071x1_2 : Sum (candidate 20071) 193 101 284 := checked (by decide +kernel)
private theorem s20071x0_2 : Sum (candidate 20071) 1 293 833 := join (a:=1) (n:=192) (m:=101) (z:=549) (w:=284) s20071x0_1 s20071x1_2
private theorem p20071x0_1 : Sum (page 20071) 0 32 45850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20071x1_2 : Sum (page 20071) 32 32 (-36987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20071x2_3 : Sum (page 20071) 64 32 (-47223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20071x1_3 : Sum (page 20071) 32 64 (-84210) := join (a:=32) (n:=32) (m:=32) (z:=(-36987)) (w:=(-47223)) p20071x1_2 p20071x2_3
private theorem p20071x0_3 : Sum (page 20071) 0 96 (-38360) := join (a:=0) (n:=32) (m:=64) (z:=45850) (w:=(-84210)) p20071x0_1 p20071x1_3
private theorem p20071x3_4 : Sum (page 20071) 96 32 33519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20071x4_5 : Sum (page 20071) 128 32 4999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20071x5_6 : Sum (page 20071) 160 6 26552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20071x4_6 : Sum (page 20071) 128 38 31551 := join (a:=128) (n:=32) (m:=6) (z:=4999) (w:=26552) p20071x4_5 p20071x5_6
private theorem p20071x3_6 : Sum (page 20071) 96 70 65070 := join (a:=96) (n:=32) (m:=38) (z:=33519) (w:=31551) p20071x3_4 p20071x4_6
private theorem p20071x0_6 : Sum (page 20071) 0 166 26710 := join (a:=0) (n:=96) (m:=70) (z:=(-38360)) (w:=65070) p20071x0_3 p20071x3_6
private theorem r20071 : Mixed 20071 20072 := rect_one (certify (K:=293) (blocks:=166) (s:=833) (t:=26710) (by decide +kernel) s20071x0_2 p20071x0_6 (by decide +kernel))
private theorem g20071 : Mixed 20072 20089 := from_sparse (skip_interval (n:=17) (w:=0x81a80806040380856100480822040c8080608) (by decide +kernel))
private theorem s20089x0_1 : Sum (candidate 20089) 1 192 583 := checked (by decide +kernel)
private theorem s20089x1_2 : Sum (candidate 20089) 193 100 169 := checked (by decide +kernel)
private theorem s20089x0_2 : Sum (candidate 20089) 1 292 752 := join (a:=1) (n:=192) (m:=100) (z:=583) (w:=169) s20089x0_1 s20089x1_2
private theorem p20089x0_1 : Sum (page 20089) 0 32 45847 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20089x1_2 : Sum (page 20089) 32 32 (-36927) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20089x2_3 : Sum (page 20089) 64 32 (-47143) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20089x1_3 : Sum (page 20089) 32 64 (-84070) := join (a:=32) (n:=32) (m:=32) (z:=(-36927)) (w:=(-47143)) p20089x1_2 p20089x2_3
private theorem p20089x0_3 : Sum (page 20089) 0 96 (-38223) := join (a:=0) (n:=32) (m:=64) (z:=45847) (w:=(-84070)) p20089x0_1 p20089x1_3
private theorem p20089x3_4 : Sum (page 20089) 96 32 33418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20089x4_5 : Sum (page 20089) 128 32 4964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20089x5_6 : Sum (page 20089) 160 6 26538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20089x4_6 : Sum (page 20089) 128 38 31502 := join (a:=128) (n:=32) (m:=6) (z:=4964) (w:=26538) p20089x4_5 p20089x5_6
private theorem p20089x3_6 : Sum (page 20089) 96 70 64920 := join (a:=96) (n:=32) (m:=38) (z:=33418) (w:=31502) p20089x3_4 p20089x4_6
private theorem p20089x0_6 : Sum (page 20089) 0 166 26697 := join (a:=0) (n:=96) (m:=70) (z:=(-38223)) (w:=64920) p20089x0_3 p20089x3_6
private theorem r20089 : Mixed 20089 20090 := rect_one (certify (K:=292) (blocks:=166) (s:=752) (t:=26697) (by decide +kernel) s20089x0_2 p20089x0_6 (by decide +kernel))
private theorem g20089 : Mixed 20090 20101 := from_sparse (skip_interval (n:=11) (w:=0x10ca0204a000a02238100602) (by decide +kernel))
private theorem s20101x0_1 : Sum (candidate 20101) 1 192 511 := checked (by decide +kernel)
private theorem s20101x1_2 : Sum (candidate 20101) 193 100 159 := checked (by decide +kernel)
private theorem s20101x0_2 : Sum (candidate 20101) 1 292 670 := join (a:=1) (n:=192) (m:=100) (z:=511) (w:=159) s20101x0_1 s20101x1_2
private theorem p20101x0_1 : Sum (page 20101) 0 32 45826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20101x1_2 : Sum (page 20101) 32 32 (-36982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20101x2_3 : Sum (page 20101) 64 32 (-47125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20101x1_3 : Sum (page 20101) 32 64 (-84107) := join (a:=32) (n:=32) (m:=32) (z:=(-36982)) (w:=(-47125)) p20101x1_2 p20101x2_3
private theorem p20101x0_3 : Sum (page 20101) 0 96 (-38281) := join (a:=0) (n:=32) (m:=64) (z:=45826) (w:=(-84107)) p20101x0_1 p20101x1_3
private theorem p20101x3_4 : Sum (page 20101) 96 32 33504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20101x4_5 : Sum (page 20101) 128 32 4988 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20101x5_6 : Sum (page 20101) 160 6 26568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20101x4_6 : Sum (page 20101) 128 38 31556 := join (a:=128) (n:=32) (m:=6) (z:=4988) (w:=26568) p20101x4_5 p20101x5_6
private theorem p20101x3_6 : Sum (page 20101) 96 70 65060 := join (a:=96) (n:=32) (m:=38) (z:=33504) (w:=31556) p20101x3_4 p20101x4_6
private theorem p20101x0_6 : Sum (page 20101) 0 166 26779 := join (a:=0) (n:=96) (m:=70) (z:=(-38281)) (w:=65060) p20101x0_3 p20101x3_6
private theorem r20101 : Mixed 20101 20102 := rect_one (certify (K:=292) (blocks:=166) (s:=670) (t:=26779) (by decide +kernel) s20101x0_2 p20101x0_6 (by decide +kernel))
private theorem g20101 : Mixed 20102 20107 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s20107x0_1 : Sum (candidate 20107) 1 192 504 := checked (by decide +kernel)
private theorem s20107x1_2 : Sum (candidate 20107) 193 100 220 := checked (by decide +kernel)
private theorem s20107x0_2 : Sum (candidate 20107) 1 292 724 := join (a:=1) (n:=192) (m:=100) (z:=504) (w:=220) s20107x0_1 s20107x1_2
private theorem p20107x0_1 : Sum (page 20107) 0 32 45800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20107x1_2 : Sum (page 20107) 32 32 (-36928) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20107x2_3 : Sum (page 20107) 64 32 (-47141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20107x1_3 : Sum (page 20107) 32 64 (-84069) := join (a:=32) (n:=32) (m:=32) (z:=(-36928)) (w:=(-47141)) p20107x1_2 p20107x2_3
private theorem p20107x0_3 : Sum (page 20107) 0 96 (-38269) := join (a:=0) (n:=32) (m:=64) (z:=45800) (w:=(-84069)) p20107x0_1 p20107x1_3
private theorem p20107x3_4 : Sum (page 20107) 96 32 33499 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20107x4_5 : Sum (page 20107) 128 32 4940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20107x5_6 : Sum (page 20107) 160 6 26555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20107x4_6 : Sum (page 20107) 128 38 31495 := join (a:=128) (n:=32) (m:=6) (z:=4940) (w:=26555) p20107x4_5 p20107x5_6
private theorem p20107x3_6 : Sum (page 20107) 96 70 64994 := join (a:=96) (n:=32) (m:=38) (z:=33499) (w:=31495) p20107x3_4 p20107x4_6
private theorem p20107x0_6 : Sum (page 20107) 0 166 26725 := join (a:=0) (n:=96) (m:=70) (z:=(-38269)) (w:=64994) p20107x0_3 p20107x3_6
private theorem r20107 : Mixed 20107 20108 := rect_one (certify (K:=292) (blocks:=166) (s:=724) (t:=26725) (by decide +kernel) s20107x0_2 p20107x0_6 (by decide +kernel))
private theorem g20107 : Mixed 20108 20113 := from_sparse (skip_interval (n:=5) (w:=0x10038080604) (by decide +kernel))
private theorem s20113x0_1 : Sum (candidate 20113) 1 192 450 := checked (by decide +kernel)
private theorem s20113x1_2 : Sum (candidate 20113) 193 100 279 := checked (by decide +kernel)
private theorem s20113x0_2 : Sum (candidate 20113) 1 292 729 := join (a:=1) (n:=192) (m:=100) (z:=450) (w:=279) s20113x0_1 s20113x1_2
private theorem p20113x0_1 : Sum (page 20113) 0 32 45783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20113x1_2 : Sum (page 20113) 32 32 (-36847) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20113x2_3 : Sum (page 20113) 64 32 (-47131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20113x1_3 : Sum (page 20113) 32 64 (-83978) := join (a:=32) (n:=32) (m:=32) (z:=(-36847)) (w:=(-47131)) p20113x1_2 p20113x2_3
private theorem p20113x0_3 : Sum (page 20113) 0 96 (-38195) := join (a:=0) (n:=32) (m:=64) (z:=45783) (w:=(-83978)) p20113x0_1 p20113x1_3
private theorem p20113x3_4 : Sum (page 20113) 96 32 33437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20113x4_5 : Sum (page 20113) 128 32 4934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20113x5_6 : Sum (page 20113) 160 6 26544 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20113x4_6 : Sum (page 20113) 128 38 31478 := join (a:=128) (n:=32) (m:=6) (z:=4934) (w:=26544) p20113x4_5 p20113x5_6
private theorem p20113x3_6 : Sum (page 20113) 96 70 64915 := join (a:=96) (n:=32) (m:=38) (z:=33437) (w:=31478) p20113x3_4 p20113x4_6
private theorem p20113x0_6 : Sum (page 20113) 0 166 26720 := join (a:=0) (n:=96) (m:=70) (z:=(-38195)) (w:=64915) p20113x0_3 p20113x3_6
private theorem r20113 : Mixed 20113 20114 := rect_one (certify (K:=292) (blocks:=166) (s:=729) (t:=26720) (by decide +kernel) s20113x0_2 p20113x0_6 (by decide +kernel))
private theorem g20113 : Mixed 20114 20117 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s20117x0_1 : Sum (candidate 20117) 1 192 505 := checked (by decide +kernel)
private theorem s20117x1_2 : Sum (candidate 20117) 193 100 303 := checked (by decide +kernel)
private theorem s20117x0_2 : Sum (candidate 20117) 1 292 808 := join (a:=1) (n:=192) (m:=100) (z:=505) (w:=303) s20117x0_1 s20117x1_2
private theorem p20117x0_1 : Sum (page 20117) 0 32 45829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20117x1_2 : Sum (page 20117) 32 32 (-36987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20117x2_3 : Sum (page 20117) 64 32 (-47132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20117x1_3 : Sum (page 20117) 32 64 (-84119) := join (a:=32) (n:=32) (m:=32) (z:=(-36987)) (w:=(-47132)) p20117x1_2 p20117x2_3
private theorem p20117x0_3 : Sum (page 20117) 0 96 (-38290) := join (a:=0) (n:=32) (m:=64) (z:=45829) (w:=(-84119)) p20117x0_1 p20117x1_3
private theorem p20117x3_4 : Sum (page 20117) 96 32 33420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20117x4_5 : Sum (page 20117) 128 32 4955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20117x5_6 : Sum (page 20117) 160 6 26556 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20117x4_6 : Sum (page 20117) 128 38 31511 := join (a:=128) (n:=32) (m:=6) (z:=4955) (w:=26556) p20117x4_5 p20117x5_6
private theorem p20117x3_6 : Sum (page 20117) 96 70 64931 := join (a:=96) (n:=32) (m:=38) (z:=33420) (w:=31511) p20117x3_4 p20117x4_6
private theorem p20117x0_6 : Sum (page 20117) 0 166 26641 := join (a:=0) (n:=96) (m:=70) (z:=(-38290)) (w:=64931) p20117x0_3 p20117x3_6
private theorem r20117 : Mixed 20117 20118 := rect_one (certify (K:=292) (blocks:=166) (s:=808) (t:=26641) (by decide +kernel) s20117x0_2 p20117x0_6 (by decide +kernel))
private theorem g20117 : Mixed 20118 20123 := from_sparse (skip_interval (n:=5) (w:=0x2018201602) (by decide +kernel))
private theorem s20123x0_1 : Sum (candidate 20123) 1 192 537 := checked (by decide +kernel)
private theorem s20123x1_2 : Sum (candidate 20123) 193 100 323 := checked (by decide +kernel)
private theorem s20123x0_2 : Sum (candidate 20123) 1 292 860 := join (a:=1) (n:=192) (m:=100) (z:=537) (w:=323) s20123x0_1 s20123x1_2
private theorem p20123x0_1 : Sum (page 20123) 0 32 45715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20123x1_2 : Sum (page 20123) 32 32 (-36890) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20123x2_3 : Sum (page 20123) 64 32 (-47079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20123x1_3 : Sum (page 20123) 32 64 (-83969) := join (a:=32) (n:=32) (m:=32) (z:=(-36890)) (w:=(-47079)) p20123x1_2 p20123x2_3
private theorem p20123x0_3 : Sum (page 20123) 0 96 (-38254) := join (a:=0) (n:=32) (m:=64) (z:=45715) (w:=(-83969)) p20123x0_1 p20123x1_3
private theorem p20123x3_4 : Sum (page 20123) 96 32 33371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20123x4_5 : Sum (page 20123) 128 32 4949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20123x5_6 : Sum (page 20123) 160 6 26523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20123x4_6 : Sum (page 20123) 128 38 31472 := join (a:=128) (n:=32) (m:=6) (z:=4949) (w:=26523) p20123x4_5 p20123x5_6
private theorem p20123x3_6 : Sum (page 20123) 96 70 64843 := join (a:=96) (n:=32) (m:=38) (z:=33371) (w:=31472) p20123x3_4 p20123x4_6
private theorem p20123x0_6 : Sum (page 20123) 0 166 26589 := join (a:=0) (n:=96) (m:=70) (z:=(-38254)) (w:=64843) p20123x0_3 p20123x3_6
private theorem r20123 : Mixed 20123 20124 := rect_one (certify (K:=292) (blocks:=166) (s:=860) (t:=26589) (by decide +kernel) s20123x0_2 p20123x0_6 (by decide +kernel))
private theorem g20123 : Mixed 20124 20129 := from_sparse (skip_interval (n:=5) (w:=0x2001808fa04) (by decide +kernel))
private theorem s20129x0_1 : Sum (candidate 20129) 1 192 577 := checked (by decide +kernel)
private theorem s20129x1_2 : Sum (candidate 20129) 193 100 253 := checked (by decide +kernel)
private theorem s20129x0_2 : Sum (candidate 20129) 1 292 830 := join (a:=1) (n:=192) (m:=100) (z:=577) (w:=253) s20129x0_1 s20129x1_2
private theorem p20129x0_1 : Sum (page 20129) 0 32 45772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20129x1_2 : Sum (page 20129) 32 32 (-36891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20129x2_3 : Sum (page 20129) 64 32 (-47076) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20129x1_3 : Sum (page 20129) 32 64 (-83967) := join (a:=32) (n:=32) (m:=32) (z:=(-36891)) (w:=(-47076)) p20129x1_2 p20129x2_3
private theorem p20129x0_3 : Sum (page 20129) 0 96 (-38195) := join (a:=0) (n:=32) (m:=64) (z:=45772) (w:=(-83967)) p20129x0_1 p20129x1_3
private theorem p20129x3_4 : Sum (page 20129) 96 32 33357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20129x4_5 : Sum (page 20129) 128 32 4954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20129x5_6 : Sum (page 20129) 160 6 26503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20129x4_6 : Sum (page 20129) 128 38 31457 := join (a:=128) (n:=32) (m:=6) (z:=4954) (w:=26503) p20129x4_5 p20129x5_6
private theorem p20129x3_6 : Sum (page 20129) 96 70 64814 := join (a:=96) (n:=32) (m:=38) (z:=33357) (w:=31457) p20129x3_4 p20129x4_6
private theorem p20129x0_6 : Sum (page 20129) 0 166 26619 := join (a:=0) (n:=96) (m:=70) (z:=(-38195)) (w:=64814) p20129x0_3 p20129x3_6
private theorem r20129 : Mixed 20129 20130 := rect_one (certify (K:=292) (blocks:=166) (s:=830) (t:=26619) (by decide +kernel) s20129x0_2 p20129x0_6 (by decide +kernel))
private theorem g20129 : Mixed 20130 20143 := from_sparse (skip_interval (n:=13) (w:=0x2058100602068200a02048105202) (by decide +kernel))
private theorem s20143x0_1 : Sum (candidate 20143) 1 192 473 := checked (by decide +kernel)
private theorem s20143x1_2 : Sum (candidate 20143) 193 100 268 := checked (by decide +kernel)
private theorem s20143x0_2 : Sum (candidate 20143) 1 292 741 := join (a:=1) (n:=192) (m:=100) (z:=473) (w:=268) s20143x0_1 s20143x1_2
private theorem p20143x0_1 : Sum (page 20143) 0 32 45717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20143x1_2 : Sum (page 20143) 32 32 (-36861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20143x2_3 : Sum (page 20143) 64 32 (-47034) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20143x1_3 : Sum (page 20143) 32 64 (-83895) := join (a:=32) (n:=32) (m:=32) (z:=(-36861)) (w:=(-47034)) p20143x1_2 p20143x2_3
private theorem p20143x0_3 : Sum (page 20143) 0 96 (-38178) := join (a:=0) (n:=32) (m:=64) (z:=45717) (w:=(-83895)) p20143x0_1 p20143x1_3
private theorem p20143x3_4 : Sum (page 20143) 96 32 33442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20143x4_5 : Sum (page 20143) 128 32 4974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20143x5_6 : Sum (page 20143) 160 6 26470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20143x4_6 : Sum (page 20143) 128 38 31444 := join (a:=128) (n:=32) (m:=6) (z:=4974) (w:=26470) p20143x4_5 p20143x5_6
private theorem p20143x3_6 : Sum (page 20143) 96 70 64886 := join (a:=96) (n:=32) (m:=38) (z:=33442) (w:=31444) p20143x3_4 p20143x4_6
private theorem p20143x0_6 : Sum (page 20143) 0 166 26708 := join (a:=0) (n:=96) (m:=70) (z:=(-38178)) (w:=64886) p20143x0_3 p20143x3_6
private theorem r20143 : Mixed 20143 20144 := rect_one (certify (K:=292) (blocks:=166) (s:=741) (t:=26708) (by decide +kernel) s20143x0_2 p20143x0_6 (by decide +kernel))
private theorem g20143 : Mixed 20144 20147 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s20147x0_1 : Sum (candidate 20147) 1 192 447 := checked (by decide +kernel)
private theorem s20147x1_2 : Sum (candidate 20147) 193 99 200 := checked (by decide +kernel)
private theorem s20147x0_2 : Sum (candidate 20147) 1 291 647 := join (a:=1) (n:=192) (m:=99) (z:=447) (w:=200) s20147x0_1 s20147x1_2
private theorem p20147x0_1 : Sum (page 20147) 0 32 45702 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20147x1_2 : Sum (page 20147) 32 32 (-36816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20147x2_3 : Sum (page 20147) 64 32 (-47052) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20147x1_3 : Sum (page 20147) 32 64 (-83868) := join (a:=32) (n:=32) (m:=32) (z:=(-36816)) (w:=(-47052)) p20147x1_2 p20147x2_3
private theorem p20147x0_3 : Sum (page 20147) 0 96 (-38166) := join (a:=0) (n:=32) (m:=64) (z:=45702) (w:=(-83868)) p20147x0_1 p20147x1_3
private theorem p20147x3_4 : Sum (page 20147) 96 32 33453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20147x4_5 : Sum (page 20147) 128 32 4963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20147x5_6 : Sum (page 20147) 160 6 26458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20147x4_6 : Sum (page 20147) 128 38 31421 := join (a:=128) (n:=32) (m:=6) (z:=4963) (w:=26458) p20147x4_5 p20147x5_6
private theorem p20147x3_6 : Sum (page 20147) 96 70 64874 := join (a:=96) (n:=32) (m:=38) (z:=33453) (w:=31421) p20147x3_4 p20147x4_6
private theorem p20147x0_6 : Sum (page 20147) 0 166 26708 := join (a:=0) (n:=96) (m:=70) (z:=(-38166)) (w:=64874) p20147x0_3 p20147x3_6
private theorem r20147 : Mixed 20147 20148 := rect_one (certify (K:=291) (blocks:=166) (s:=647) (t:=26708) (by decide +kernel) s20147x0_2 p20147x0_6 (by decide +kernel))
private theorem g20147 : Mixed 20148 20149 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s20149x0_1 : Sum (candidate 20149) 1 192 442 := checked (by decide +kernel)
private theorem s20149x1_2 : Sum (candidate 20149) 193 99 241 := checked (by decide +kernel)
private theorem s20149x0_2 : Sum (candidate 20149) 1 291 683 := join (a:=1) (n:=192) (m:=99) (z:=442) (w:=241) s20149x0_1 s20149x1_2
private theorem p20149x0_1 : Sum (page 20149) 0 32 45700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20149x1_2 : Sum (page 20149) 32 32 (-36830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20149x2_3 : Sum (page 20149) 64 32 (-47030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20149x1_3 : Sum (page 20149) 32 64 (-83860) := join (a:=32) (n:=32) (m:=32) (z:=(-36830)) (w:=(-47030)) p20149x1_2 p20149x2_3
private theorem p20149x0_3 : Sum (page 20149) 0 96 (-38160) := join (a:=0) (n:=32) (m:=64) (z:=45700) (w:=(-83860)) p20149x0_1 p20149x1_3
private theorem p20149x3_4 : Sum (page 20149) 96 32 33446 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20149x4_5 : Sum (page 20149) 128 32 4944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20149x5_6 : Sum (page 20149) 160 6 26442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20149x4_6 : Sum (page 20149) 128 38 31386 := join (a:=128) (n:=32) (m:=6) (z:=4944) (w:=26442) p20149x4_5 p20149x5_6
private theorem p20149x3_6 : Sum (page 20149) 96 70 64832 := join (a:=96) (n:=32) (m:=38) (z:=33446) (w:=31386) p20149x3_4 p20149x4_6
private theorem p20149x0_6 : Sum (page 20149) 0 166 26672 := join (a:=0) (n:=96) (m:=70) (z:=(-38160)) (w:=64832) p20149x0_3 p20149x3_6
private theorem r20149 : Mixed 20149 20150 := rect_one (certify (K:=291) (blocks:=166) (s:=683) (t:=26672) (by decide +kernel) s20149x0_2 p20149x0_6 (by decide +kernel))
private theorem g20149 : Mixed 20150 20161 := from_sparse (skip_interval (n:=11) (w:=0x1002602018100a02038201202) (by decide +kernel))
private theorem s20161x0_1 : Sum (candidate 20161) 1 192 395 := checked (by decide +kernel)
private theorem s20161x1_2 : Sum (candidate 20161) 193 99 314 := checked (by decide +kernel)
private theorem s20161x0_2 : Sum (candidate 20161) 1 291 709 := join (a:=1) (n:=192) (m:=99) (z:=395) (w:=314) s20161x0_1 s20161x1_2
private theorem p20161x0_1 : Sum (page 20161) 0 32 45666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20161x1_2 : Sum (page 20161) 32 32 (-36823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20161x2_3 : Sum (page 20161) 64 32 (-47024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20161x1_3 : Sum (page 20161) 32 64 (-83847) := join (a:=32) (n:=32) (m:=32) (z:=(-36823)) (w:=(-47024)) p20161x1_2 p20161x2_3
private theorem p20161x0_3 : Sum (page 20161) 0 96 (-38181) := join (a:=0) (n:=32) (m:=64) (z:=45666) (w:=(-83847)) p20161x0_1 p20161x1_3
private theorem p20161x3_4 : Sum (page 20161) 96 32 33352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20161x4_5 : Sum (page 20161) 128 32 4997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20161x5_6 : Sum (page 20161) 160 6 26478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20161x4_6 : Sum (page 20161) 128 38 31475 := join (a:=128) (n:=32) (m:=6) (z:=4997) (w:=26478) p20161x4_5 p20161x5_6
private theorem p20161x3_6 : Sum (page 20161) 96 70 64827 := join (a:=96) (n:=32) (m:=38) (z:=33352) (w:=31475) p20161x3_4 p20161x4_6
private theorem p20161x0_6 : Sum (page 20161) 0 166 26646 := join (a:=0) (n:=96) (m:=70) (z:=(-38181)) (w:=64827) p20161x0_3 p20161x3_6
private theorem r20161 : Mixed 20161 20162 := rect_one (certify (K:=291) (blocks:=166) (s:=709) (t:=26646) (by decide +kernel) s20161x0_2 p20161x0_6 (by decide +kernel))
private theorem g20161 : Mixed 20162 20173 := from_sparse (skip_interval (n:=11) (w:=0x102e02298200e02028100602) (by decide +kernel))
private theorem s20173x0_1 : Sum (candidate 20173) 1 192 595 := checked (by decide +kernel)
private theorem s20173x1_2 : Sum (candidate 20173) 193 101 454 := checked (by decide +kernel)
private theorem s20173x0_2 : Sum (candidate 20173) 1 293 1049 := join (a:=1) (n:=192) (m:=101) (z:=595) (w:=454) s20173x0_1 s20173x1_2
private theorem p20173x0_1 : Sum (page 20173) 0 32 45647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20173x1_2 : Sum (page 20173) 32 32 (-36783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20173x2_3 : Sum (page 20173) 64 32 (-46957) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20173x1_3 : Sum (page 20173) 32 64 (-83740) := join (a:=32) (n:=32) (m:=32) (z:=(-36783)) (w:=(-46957)) p20173x1_2 p20173x2_3
private theorem p20173x0_3 : Sum (page 20173) 0 96 (-38093) := join (a:=0) (n:=32) (m:=64) (z:=45647) (w:=(-83740)) p20173x0_1 p20173x1_3
private theorem p20173x3_4 : Sum (page 20173) 96 32 33247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20173x4_5 : Sum (page 20173) 128 32 4928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20173x5_6 : Sum (page 20173) 160 5 31979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20173x4_6 : Sum (page 20173) 128 37 36907 := join (a:=128) (n:=32) (m:=5) (z:=4928) (w:=31979) p20173x4_5 p20173x5_6
private theorem p20173x3_6 : Sum (page 20173) 96 69 70154 := join (a:=96) (n:=32) (m:=37) (z:=33247) (w:=36907) p20173x3_4 p20173x4_6
private theorem p20173x0_6 : Sum (page 20173) 0 165 32061 := join (a:=0) (n:=96) (m:=69) (z:=(-38093)) (w:=70154) p20173x0_3 p20173x3_6
private theorem r20173 : Mixed 20173 20174 := rect_one (certify (K:=293) (blocks:=165) (s:=1049) (t:=32061) (by decide +kernel) s20173x0_2 p20173x0_6 (by decide +kernel))
private theorem g20173 : Mixed 20174 20177 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s20177x0_1 : Sum (candidate 20177) 1 192 546 := checked (by decide +kernel)
private theorem s20177x1_2 : Sum (candidate 20177) 193 101 529 := checked (by decide +kernel)
private theorem s20177x0_2 : Sum (candidate 20177) 1 293 1075 := join (a:=1) (n:=192) (m:=101) (z:=546) (w:=529) s20177x0_1 s20177x1_2
private theorem p20177x0_1 : Sum (page 20177) 0 32 45599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20177x1_2 : Sum (page 20177) 32 32 (-36700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20177x2_3 : Sum (page 20177) 64 32 (-46987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20177x1_3 : Sum (page 20177) 32 64 (-83687) := join (a:=32) (n:=32) (m:=32) (z:=(-36700)) (w:=(-46987)) p20177x1_2 p20177x2_3
private theorem p20177x0_3 : Sum (page 20177) 0 96 (-38088) := join (a:=0) (n:=32) (m:=64) (z:=45599) (w:=(-83687)) p20177x0_1 p20177x1_3
private theorem p20177x3_4 : Sum (page 20177) 96 32 33229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20177x4_5 : Sum (page 20177) 128 32 4932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20177x5_6 : Sum (page 20177) 160 5 31962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20177x4_6 : Sum (page 20177) 128 37 36894 := join (a:=128) (n:=32) (m:=5) (z:=4932) (w:=31962) p20177x4_5 p20177x5_6
private theorem p20177x3_6 : Sum (page 20177) 96 69 70123 := join (a:=96) (n:=32) (m:=37) (z:=33229) (w:=36894) p20177x3_4 p20177x4_6
private theorem p20177x0_6 : Sum (page 20177) 0 165 32035 := join (a:=0) (n:=96) (m:=69) (z:=(-38088)) (w:=70123) p20177x0_3 p20177x3_6
private theorem r20177 : Mixed 20177 20178 := rect_one (certify (K:=293) (blocks:=165) (s:=1075) (t:=32035) (by decide +kernel) s20177x0_2 p20177x0_6 (by decide +kernel))
private theorem g20177 : Mixed 20178 20183 := from_sparse (skip_interval (n:=5) (w:=0x2018102202) (by decide +kernel))
private theorem s20183x0_1 : Sum (candidate 20183) 1 192 444 := checked (by decide +kernel)
private theorem s20183x1_2 : Sum (candidate 20183) 193 101 513 := checked (by decide +kernel)
private theorem s20183x0_2 : Sum (candidate 20183) 1 293 957 := join (a:=1) (n:=192) (m:=101) (z:=444) (w:=513) s20183x0_1 s20183x1_2
private theorem p20183x0_1 : Sum (page 20183) 0 32 45688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20183x1_2 : Sum (page 20183) 32 32 (-36819) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20183x2_3 : Sum (page 20183) 64 32 (-46935) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20183x1_3 : Sum (page 20183) 32 64 (-83754) := join (a:=32) (n:=32) (m:=32) (z:=(-36819)) (w:=(-46935)) p20183x1_2 p20183x2_3
private theorem p20183x0_3 : Sum (page 20183) 0 96 (-38066) := join (a:=0) (n:=32) (m:=64) (z:=45688) (w:=(-83754)) p20183x0_1 p20183x1_3
private theorem p20183x3_4 : Sum (page 20183) 96 32 33304 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20183x4_5 : Sum (page 20183) 128 32 4935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20183x5_6 : Sum (page 20183) 160 5 31980 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20183x4_6 : Sum (page 20183) 128 37 36915 := join (a:=128) (n:=32) (m:=5) (z:=4935) (w:=31980) p20183x4_5 p20183x5_6
private theorem p20183x3_6 : Sum (page 20183) 96 69 70219 := join (a:=96) (n:=32) (m:=37) (z:=33304) (w:=36915) p20183x3_4 p20183x4_6
private theorem p20183x0_6 : Sum (page 20183) 0 165 32153 := join (a:=0) (n:=96) (m:=69) (z:=(-38066)) (w:=70219) p20183x0_3 p20183x3_6
private theorem r20183 : Mixed 20183 20184 := rect_one (certify (K:=293) (blocks:=165) (s:=957) (t:=32153) (by decide +kernel) s20183x0_2 p20183x0_6 (by decide +kernel))
private theorem g20183 : Mixed 20184 20201 := from_sparse (skip_interval (n:=17) (w:=0x80180826040280806201e8081a04048080a08) (by decide +kernel))
private theorem s20201x0_1 : Sum (candidate 20201) 1 192 478 := checked (by decide +kernel)
private theorem s20201x1_2 : Sum (candidate 20201) 193 100 428 := checked (by decide +kernel)
private theorem s20201x0_2 : Sum (candidate 20201) 1 292 906 := join (a:=1) (n:=192) (m:=100) (z:=478) (w:=428) s20201x0_1 s20201x1_2
private theorem p20201x0_1 : Sum (page 20201) 0 32 45572 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20201x1_2 : Sum (page 20201) 32 32 (-36697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20201x2_3 : Sum (page 20201) 64 32 (-46901) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20201x1_3 : Sum (page 20201) 32 64 (-83598) := join (a:=32) (n:=32) (m:=32) (z:=(-36697)) (w:=(-46901)) p20201x1_2 p20201x2_3
private theorem p20201x0_3 : Sum (page 20201) 0 96 (-38026) := join (a:=0) (n:=32) (m:=64) (z:=45572) (w:=(-83598)) p20201x0_1 p20201x1_3
private theorem p20201x3_4 : Sum (page 20201) 96 32 33270 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20201x4_5 : Sum (page 20201) 128 32 4940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20201x5_6 : Sum (page 20201) 160 5 31907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20201x4_6 : Sum (page 20201) 128 37 36847 := join (a:=128) (n:=32) (m:=5) (z:=4940) (w:=31907) p20201x4_5 p20201x5_6
private theorem p20201x3_6 : Sum (page 20201) 96 69 70117 := join (a:=96) (n:=32) (m:=37) (z:=33270) (w:=36847) p20201x3_4 p20201x4_6
private theorem p20201x0_6 : Sum (page 20201) 0 165 32091 := join (a:=0) (n:=96) (m:=69) (z:=(-38026)) (w:=70117) p20201x0_3 p20201x3_6
private theorem r20201 : Mixed 20201 20202 := rect_one (certify (K:=292) (blocks:=165) (s:=906) (t:=32091) (by decide +kernel) s20201x0_2 p20201x0_6 (by decide +kernel))
private theorem g20201 : Mixed 20202 20219 := from_sparse (skip_interval (n:=17) (w:=0x2018200a0208810060203840f20204810b202) (by decide +kernel))
private theorem s20219x0_1 : Sum (candidate 20219) 1 192 495 := checked (by decide +kernel)
private theorem s20219x1_2 : Sum (candidate 20219) 193 100 438 := checked (by decide +kernel)
private theorem s20219x0_2 : Sum (candidate 20219) 1 292 933 := join (a:=1) (n:=192) (m:=100) (z:=495) (w:=438) s20219x0_1 s20219x1_2
private theorem p20219x0_1 : Sum (page 20219) 0 32 45525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20219x1_2 : Sum (page 20219) 32 32 (-36614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20219x2_3 : Sum (page 20219) 64 32 (-46867) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20219x1_3 : Sum (page 20219) 32 64 (-83481) := join (a:=32) (n:=32) (m:=32) (z:=(-36614)) (w:=(-46867)) p20219x1_2 p20219x2_3
private theorem p20219x0_3 : Sum (page 20219) 0 96 (-37956) := join (a:=0) (n:=32) (m:=64) (z:=45525) (w:=(-83481)) p20219x0_1 p20219x1_3
private theorem p20219x3_4 : Sum (page 20219) 96 32 33163 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20219x4_5 : Sum (page 20219) 128 32 4971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20219x5_6 : Sum (page 20219) 160 5 31886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20219x4_6 : Sum (page 20219) 128 37 36857 := join (a:=128) (n:=32) (m:=5) (z:=4971) (w:=31886) p20219x4_5 p20219x5_6
private theorem p20219x3_6 : Sum (page 20219) 96 69 70020 := join (a:=96) (n:=32) (m:=37) (z:=33163) (w:=36857) p20219x3_4 p20219x4_6
private theorem p20219x0_6 : Sum (page 20219) 0 165 32064 := join (a:=0) (n:=96) (m:=69) (z:=(-37956)) (w:=70020) p20219x0_3 p20219x3_6
private theorem r20219 : Mixed 20219 20220 := rect_one (certify (K:=292) (blocks:=165) (s:=933) (t:=32064) (by decide +kernel) s20219x0_2 p20219x0_6 (by decide +kernel))
private theorem g20219 : Mixed 20220 20231 := from_sparse (skip_interval (n:=11) (w:=0x8060438808324f0d8089204) (by decide +kernel))
private theorem h0_1 : Mixed 19777 19778 := r19777
private theorem h1_2 : Mixed 19778 19793 := g19777
private theorem h2_3 : Mixed 19793 19794 := r19793
private theorem h1_3 : Mixed 19778 19794 := mixed_join (b:=19793) h1_2 h2_3
private theorem h0_3 : Mixed 19777 19794 := mixed_join (b:=19778) h0_1 h1_3
private theorem h3_4 : Mixed 19794 19801 := g19793
private theorem h4_5 : Mixed 19801 19802 := r19801
private theorem h5_6 : Mixed 19802 19813 := g19801
private theorem h4_6 : Mixed 19801 19813 := mixed_join (b:=19802) h4_5 h5_6
private theorem h3_6 : Mixed 19794 19813 := mixed_join (b:=19801) h3_4 h4_6
private theorem h0_6 : Mixed 19777 19813 := mixed_join (b:=19794) h0_3 h3_6
private theorem h6_7 : Mixed 19813 19814 := r19813
private theorem h7_8 : Mixed 19814 19819 := g19813
private theorem h8_9 : Mixed 19819 19820 := r19819
private theorem h7_9 : Mixed 19814 19820 := mixed_join (b:=19819) h7_8 h8_9
private theorem h6_9 : Mixed 19813 19820 := mixed_join (b:=19814) h6_7 h7_9
private theorem h9_10 : Mixed 19820 19841 := g19819
private theorem h10_11 : Mixed 19841 19842 := r19841
private theorem h11_12 : Mixed 19842 19843 := g19841
private theorem h10_12 : Mixed 19841 19843 := mixed_join (b:=19842) h10_11 h11_12
private theorem h9_12 : Mixed 19820 19843 := mixed_join (b:=19841) h9_10 h10_12
private theorem h6_12 : Mixed 19813 19843 := mixed_join (b:=19820) h6_9 h9_12
private theorem h0_12 : Mixed 19777 19843 := mixed_join (b:=19813) h0_6 h6_12
private theorem h12_13 : Mixed 19843 19844 := r19843
private theorem h13_14 : Mixed 19844 19853 := g19843
private theorem h14_15 : Mixed 19853 19854 := r19853
private theorem h13_15 : Mixed 19844 19854 := mixed_join (b:=19853) h13_14 h14_15
private theorem h12_15 : Mixed 19843 19854 := mixed_join (b:=19844) h12_13 h13_15
private theorem h15_16 : Mixed 19854 19861 := g19853
private theorem h16_17 : Mixed 19861 19862 := r19861
private theorem h17_18 : Mixed 19862 19867 := g19861
private theorem h16_18 : Mixed 19861 19867 := mixed_join (b:=19862) h16_17 h17_18
private theorem h15_18 : Mixed 19854 19867 := mixed_join (b:=19861) h15_16 h16_18
private theorem h12_18 : Mixed 19843 19867 := mixed_join (b:=19854) h12_15 h15_18
private theorem h18_19 : Mixed 19867 19868 := r19867
private theorem h19_20 : Mixed 19868 19889 := g19867
private theorem h20_21 : Mixed 19889 19890 := r19889
private theorem h19_21 : Mixed 19868 19890 := mixed_join (b:=19889) h19_20 h20_21
private theorem h18_21 : Mixed 19867 19890 := mixed_join (b:=19868) h18_19 h19_21
private theorem h21_22 : Mixed 19890 19891 := g19889
private theorem h22_23 : Mixed 19891 19892 := r19891
private theorem h23_24 : Mixed 19892 19913 := g19891
private theorem h22_24 : Mixed 19891 19913 := mixed_join (b:=19892) h22_23 h23_24
private theorem h21_24 : Mixed 19890 19913 := mixed_join (b:=19891) h21_22 h22_24
private theorem h18_24 : Mixed 19867 19913 := mixed_join (b:=19890) h18_21 h21_24
private theorem h12_24 : Mixed 19843 19913 := mixed_join (b:=19867) h12_18 h18_24
private theorem h0_24 : Mixed 19777 19913 := mixed_join (b:=19843) h0_12 h12_24
private theorem h24_25 : Mixed 19913 19914 := r19913
private theorem h25_26 : Mixed 19914 19919 := g19913
private theorem h26_27 : Mixed 19919 19920 := r19919
private theorem h25_27 : Mixed 19914 19920 := mixed_join (b:=19919) h25_26 h26_27
private theorem h24_27 : Mixed 19913 19920 := mixed_join (b:=19914) h24_25 h25_27
private theorem h27_28 : Mixed 19920 19927 := g19919
private theorem h28_29 : Mixed 19927 19928 := r19927
private theorem h29_30 : Mixed 19928 19937 := g19927
private theorem h28_30 : Mixed 19927 19937 := mixed_join (b:=19928) h28_29 h29_30
private theorem h27_30 : Mixed 19920 19937 := mixed_join (b:=19927) h27_28 h28_30
private theorem h24_30 : Mixed 19913 19937 := mixed_join (b:=19920) h24_27 h27_30
private theorem h30_31 : Mixed 19937 19938 := r19937
private theorem h31_32 : Mixed 19938 19949 := g19937
private theorem h32_33 : Mixed 19949 19950 := r19949
private theorem h31_33 : Mixed 19938 19950 := mixed_join (b:=19949) h31_32 h32_33
private theorem h30_33 : Mixed 19937 19950 := mixed_join (b:=19938) h30_31 h31_33
private theorem h33_34 : Mixed 19950 19961 := g19949
private theorem h34_35 : Mixed 19961 19962 := r19961
private theorem h35_36 : Mixed 19962 19963 := g19961
private theorem h34_36 : Mixed 19961 19963 := mixed_join (b:=19962) h34_35 h35_36
private theorem h33_36 : Mixed 19950 19963 := mixed_join (b:=19961) h33_34 h34_36
private theorem h30_36 : Mixed 19937 19963 := mixed_join (b:=19950) h30_33 h33_36
private theorem h24_36 : Mixed 19913 19963 := mixed_join (b:=19937) h24_30 h30_36
private theorem h36_37 : Mixed 19963 19964 := r19963
private theorem h37_38 : Mixed 19964 19973 := g19963
private theorem h38_39 : Mixed 19973 19974 := r19973
private theorem h37_39 : Mixed 19964 19974 := mixed_join (b:=19973) h37_38 h38_39
private theorem h36_39 : Mixed 19963 19974 := mixed_join (b:=19964) h36_37 h37_39
private theorem h39_40 : Mixed 19974 19979 := g19973
private theorem h40_41 : Mixed 19979 19980 := r19979
private theorem h41_42 : Mixed 19980 19991 := g19979
private theorem h40_42 : Mixed 19979 19991 := mixed_join (b:=19980) h40_41 h41_42
private theorem h39_42 : Mixed 19974 19991 := mixed_join (b:=19979) h39_40 h40_42
private theorem h36_42 : Mixed 19963 19991 := mixed_join (b:=19974) h36_39 h39_42
private theorem h42_43 : Mixed 19991 19992 := r19991
private theorem h43_44 : Mixed 19992 19993 := g19991
private theorem h44_45 : Mixed 19993 19994 := r19993
private theorem h43_45 : Mixed 19992 19994 := mixed_join (b:=19993) h43_44 h44_45
private theorem h42_45 : Mixed 19991 19994 := mixed_join (b:=19992) h42_43 h43_45
private theorem h45_46 : Mixed 19994 19997 := g19993
private theorem h46_47 : Mixed 19997 19998 := r19997
private theorem h47_48 : Mixed 19998 20011 := g19997
private theorem h46_48 : Mixed 19997 20011 := mixed_join (b:=19998) h46_47 h47_48
private theorem h45_48 : Mixed 19994 20011 := mixed_join (b:=19997) h45_46 h46_48
private theorem h42_48 : Mixed 19991 20011 := mixed_join (b:=19994) h42_45 h45_48
private theorem h36_48 : Mixed 19963 20011 := mixed_join (b:=19991) h36_42 h42_48
private theorem h24_48 : Mixed 19913 20011 := mixed_join (b:=19963) h24_36 h36_48
private theorem h0_48 : Mixed 19777 20011 := mixed_join (b:=19913) h0_24 h24_48
private theorem h48_49 : Mixed 20011 20012 := r20011
private theorem h49_50 : Mixed 20012 20021 := g20011
private theorem h50_51 : Mixed 20021 20022 := r20021
private theorem h49_51 : Mixed 20012 20022 := mixed_join (b:=20021) h49_50 h50_51
private theorem h48_51 : Mixed 20011 20022 := mixed_join (b:=20012) h48_49 h49_51
private theorem h51_52 : Mixed 20022 20023 := g20021
private theorem h52_53 : Mixed 20023 20024 := r20023
private theorem h53_54 : Mixed 20024 20029 := g20023
private theorem h52_54 : Mixed 20023 20029 := mixed_join (b:=20024) h52_53 h53_54
private theorem h51_54 : Mixed 20022 20029 := mixed_join (b:=20023) h51_52 h52_54
private theorem h48_54 : Mixed 20011 20029 := mixed_join (b:=20022) h48_51 h51_54
private theorem h54_55 : Mixed 20029 20030 := r20029
private theorem h55_56 : Mixed 20030 20047 := g20029
private theorem h56_57 : Mixed 20047 20048 := r20047
private theorem h55_57 : Mixed 20030 20048 := mixed_join (b:=20047) h55_56 h56_57
private theorem h54_57 : Mixed 20029 20048 := mixed_join (b:=20030) h54_55 h55_57
private theorem h57_58 : Mixed 20048 20051 := g20047
private theorem h58_59 : Mixed 20051 20052 := r20051
private theorem h59_60 : Mixed 20052 20063 := g20051
private theorem h58_60 : Mixed 20051 20063 := mixed_join (b:=20052) h58_59 h59_60
private theorem h57_60 : Mixed 20048 20063 := mixed_join (b:=20051) h57_58 h58_60
private theorem h54_60 : Mixed 20029 20063 := mixed_join (b:=20048) h54_57 h57_60
private theorem h48_60 : Mixed 20011 20063 := mixed_join (b:=20029) h48_54 h54_60
private theorem h60_61 : Mixed 20063 20064 := r20063
private theorem h61_62 : Mixed 20064 20071 := g20063
private theorem h62_63 : Mixed 20071 20072 := r20071
private theorem h61_63 : Mixed 20064 20072 := mixed_join (b:=20071) h61_62 h62_63
private theorem h60_63 : Mixed 20063 20072 := mixed_join (b:=20064) h60_61 h61_63
private theorem h63_64 : Mixed 20072 20089 := g20071
private theorem h64_65 : Mixed 20089 20090 := r20089
private theorem h65_66 : Mixed 20090 20101 := g20089
private theorem h64_66 : Mixed 20089 20101 := mixed_join (b:=20090) h64_65 h65_66
private theorem h63_66 : Mixed 20072 20101 := mixed_join (b:=20089) h63_64 h64_66
private theorem h60_66 : Mixed 20063 20101 := mixed_join (b:=20072) h60_63 h63_66
private theorem h66_67 : Mixed 20101 20102 := r20101
private theorem h67_68 : Mixed 20102 20107 := g20101
private theorem h68_69 : Mixed 20107 20108 := r20107
private theorem h67_69 : Mixed 20102 20108 := mixed_join (b:=20107) h67_68 h68_69
private theorem h66_69 : Mixed 20101 20108 := mixed_join (b:=20102) h66_67 h67_69
private theorem h69_70 : Mixed 20108 20113 := g20107
private theorem h70_71 : Mixed 20113 20114 := r20113
private theorem h71_72 : Mixed 20114 20117 := g20113
private theorem h70_72 : Mixed 20113 20117 := mixed_join (b:=20114) h70_71 h71_72
private theorem h69_72 : Mixed 20108 20117 := mixed_join (b:=20113) h69_70 h70_72
private theorem h66_72 : Mixed 20101 20117 := mixed_join (b:=20108) h66_69 h69_72
private theorem h60_72 : Mixed 20063 20117 := mixed_join (b:=20101) h60_66 h66_72
private theorem h48_72 : Mixed 20011 20117 := mixed_join (b:=20063) h48_60 h60_72
private theorem h72_73 : Mixed 20117 20118 := r20117
private theorem h73_74 : Mixed 20118 20123 := g20117
private theorem h74_75 : Mixed 20123 20124 := r20123
private theorem h73_75 : Mixed 20118 20124 := mixed_join (b:=20123) h73_74 h74_75
private theorem h72_75 : Mixed 20117 20124 := mixed_join (b:=20118) h72_73 h73_75
private theorem h75_76 : Mixed 20124 20129 := g20123
private theorem h76_77 : Mixed 20129 20130 := r20129
private theorem h77_78 : Mixed 20130 20143 := g20129
private theorem h76_78 : Mixed 20129 20143 := mixed_join (b:=20130) h76_77 h77_78
private theorem h75_78 : Mixed 20124 20143 := mixed_join (b:=20129) h75_76 h76_78
private theorem h72_78 : Mixed 20117 20143 := mixed_join (b:=20124) h72_75 h75_78
private theorem h78_79 : Mixed 20143 20144 := r20143
private theorem h79_80 : Mixed 20144 20147 := g20143
private theorem h80_81 : Mixed 20147 20148 := r20147
private theorem h79_81 : Mixed 20144 20148 := mixed_join (b:=20147) h79_80 h80_81
private theorem h78_81 : Mixed 20143 20148 := mixed_join (b:=20144) h78_79 h79_81
private theorem h81_82 : Mixed 20148 20149 := g20147
private theorem h82_83 : Mixed 20149 20150 := r20149
private theorem h83_84 : Mixed 20150 20161 := g20149
private theorem h82_84 : Mixed 20149 20161 := mixed_join (b:=20150) h82_83 h83_84
private theorem h81_84 : Mixed 20148 20161 := mixed_join (b:=20149) h81_82 h82_84
private theorem h78_84 : Mixed 20143 20161 := mixed_join (b:=20148) h78_81 h81_84
private theorem h72_84 : Mixed 20117 20161 := mixed_join (b:=20143) h72_78 h78_84
private theorem h84_85 : Mixed 20161 20162 := r20161
private theorem h85_86 : Mixed 20162 20173 := g20161
private theorem h86_87 : Mixed 20173 20174 := r20173
private theorem h85_87 : Mixed 20162 20174 := mixed_join (b:=20173) h85_86 h86_87
private theorem h84_87 : Mixed 20161 20174 := mixed_join (b:=20162) h84_85 h85_87
private theorem h87_88 : Mixed 20174 20177 := g20173
private theorem h88_89 : Mixed 20177 20178 := r20177
private theorem h89_90 : Mixed 20178 20183 := g20177
private theorem h88_90 : Mixed 20177 20183 := mixed_join (b:=20178) h88_89 h89_90
private theorem h87_90 : Mixed 20174 20183 := mixed_join (b:=20177) h87_88 h88_90
private theorem h84_90 : Mixed 20161 20183 := mixed_join (b:=20174) h84_87 h87_90
private theorem h90_91 : Mixed 20183 20184 := r20183
private theorem h91_92 : Mixed 20184 20201 := g20183
private theorem h92_93 : Mixed 20201 20202 := r20201
private theorem h91_93 : Mixed 20184 20202 := mixed_join (b:=20201) h91_92 h92_93
private theorem h90_93 : Mixed 20183 20202 := mixed_join (b:=20184) h90_91 h91_93
private theorem h93_94 : Mixed 20202 20219 := g20201
private theorem h94_95 : Mixed 20219 20220 := r20219
private theorem h95_96 : Mixed 20220 20231 := g20219
private theorem h94_96 : Mixed 20219 20231 := mixed_join (b:=20220) h94_95 h95_96
private theorem h93_96 : Mixed 20202 20231 := mixed_join (b:=20219) h93_94 h94_96
private theorem h90_96 : Mixed 20183 20231 := mixed_join (b:=20202) h90_93 h93_96
private theorem h84_96 : Mixed 20161 20231 := mixed_join (b:=20183) h84_90 h90_96
private theorem h72_96 : Mixed 20117 20231 := mixed_join (b:=20161) h72_84 h84_96
private theorem h48_96 : Mixed 20011 20231 := mixed_join (b:=20117) h48_72 h72_96
private theorem h0_96 : Mixed 19777 20231 := mixed_join (b:=20011) h0_48 h48_96
public theorem rows : Mixed 19777 20231 := h0_96
end ButheNumeric.Rect.RectGroup048
