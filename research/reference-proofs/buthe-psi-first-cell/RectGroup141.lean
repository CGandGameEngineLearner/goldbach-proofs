module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup141
private theorem s66977x0_1 : Sum (candidate 66977) 1 160 (-803) := checked (by decide +kernel)
private theorem p66977x0_1 : Sum (page 66977) 0 32 13733 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66977x1_2 : Sum (page 66977) 32 32 (-11115) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66977x2_3 : Sum (page 66977) 64 27 (-10134) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p66977x1_3 : Sum (page 66977) 32 59 (-21249) := join (a:=32) (n:=32) (m:=27) (z:=(-11115)) (w:=(-10134)) p66977x1_2 p66977x2_3
private theorem p66977x0_3 : Sum (page 66977) 0 91 (-7516) := join (a:=0) (n:=32) (m:=59) (z:=13733) (w:=(-21249)) p66977x0_1 p66977x1_3
private theorem r66977 : Mixed 66977 66978 := rect_one (certify (K:=160) (blocks:=91) (s:=(-803)) (t:=(-7516)) (by decide +kernel) s66977x0_1 p66977x0_3 (by decide +kernel))
private theorem g66977 : Mixed 66978 67003 := from_sparse (skip_interval (n:=25) (w:=0x2058200602038100a02018403e0206810a202028206202018101602) (by decide +kernel))
private theorem s67003x0_1 : Sum (candidate 67003) 1 160 (-850) := checked (by decide +kernel)
private theorem p67003x0_1 : Sum (page 67003) 0 32 13663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67003x1_2 : Sum (page 67003) 32 32 (-11040) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67003x2_3 : Sum (page 67003) 64 27 (-10092) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67003x1_3 : Sum (page 67003) 32 59 (-21132) := join (a:=32) (n:=32) (m:=27) (z:=(-11040)) (w:=(-10092)) p67003x1_2 p67003x2_3
private theorem p67003x0_3 : Sum (page 67003) 0 91 (-7469) := join (a:=0) (n:=32) (m:=59) (z:=13663) (w:=(-21132)) p67003x0_1 p67003x1_3
private theorem r67003 : Mixed 67003 67004 := rect_one (certify (K:=160) (blocks:=91) (s:=(-850)) (t:=(-7469)) (by decide +kernel) s67003x0_1 p67003x0_3 (by decide +kernel))
private theorem g67003 : Mixed 67004 67021 := from_sparse (skip_interval (n:=17) (w:=0x40e808060802808260401808e240128081204) (by decide +kernel))
private theorem s67021x0_1 : Sum (candidate 67021) 1 160 (-893) := checked (by decide +kernel)
private theorem p67021x0_1 : Sum (page 67021) 0 32 13749 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67021x1_2 : Sum (page 67021) 32 32 (-11039) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67021x2_3 : Sum (page 67021) 64 27 (-10136) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67021x1_3 : Sum (page 67021) 32 59 (-21175) := join (a:=32) (n:=32) (m:=27) (z:=(-11039)) (w:=(-10136)) p67021x1_2 p67021x2_3
private theorem p67021x0_3 : Sum (page 67021) 0 91 (-7426) := join (a:=0) (n:=32) (m:=59) (z:=13749) (w:=(-21175)) p67021x0_1 p67021x1_3
private theorem r67021 : Mixed 67021 67022 := rect_one (certify (K:=160) (blocks:=91) (s:=(-893)) (t:=(-7426)) (by decide +kernel) s67021x0_1 p67021x0_3 (by decide +kernel))
private theorem g67021 : Mixed 67022 67033 := from_sparse (skip_interval (n:=11) (w:=0x20220201810c2020c8401202) (by decide +kernel))
private theorem s67033x0_1 : Sum (candidate 67033) 1 160 (-867) := checked (by decide +kernel)
private theorem p67033x0_1 : Sum (page 67033) 0 32 13727 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67033x1_2 : Sum (page 67033) 32 32 (-11033) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67033x2_3 : Sum (page 67033) 64 27 (-10146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67033x1_3 : Sum (page 67033) 32 59 (-21179) := join (a:=32) (n:=32) (m:=27) (z:=(-11033)) (w:=(-10146)) p67033x1_2 p67033x2_3
private theorem p67033x0_3 : Sum (page 67033) 0 91 (-7452) := join (a:=0) (n:=32) (m:=59) (z:=13727) (w:=(-21179)) p67033x0_1 p67033x1_3
private theorem r67033 : Mixed 67033 67034 := rect_one (certify (K:=160) (blocks:=91) (s:=(-867)) (t:=(-7452)) (by decide +kernel) s67033x0_1 p67033x0_3 (by decide +kernel))
private theorem g67033 : Mixed 67034 67043 := from_sparse (skip_interval (n:=9) (w:=0x20d8800e02158100602) (by decide +kernel))
private theorem s67043x0_1 : Sum (candidate 67043) 1 160 (-888) := checked (by decide +kernel)
private theorem p67043x0_1 : Sum (page 67043) 0 32 13757 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67043x1_2 : Sum (page 67043) 32 32 (-11059) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67043x2_3 : Sum (page 67043) 64 27 (-10129) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67043x1_3 : Sum (page 67043) 32 59 (-21188) := join (a:=32) (n:=32) (m:=27) (z:=(-11059)) (w:=(-10129)) p67043x1_2 p67043x2_3
private theorem p67043x0_3 : Sum (page 67043) 0 91 (-7431) := join (a:=0) (n:=32) (m:=59) (z:=13757) (w:=(-21188)) p67043x0_1 p67043x1_3
private theorem r67043 : Mixed 67043 67044 := rect_one (certify (K:=160) (blocks:=91) (s:=(-888)) (t:=(-7431)) (by decide +kernel) s67043x0_1 p67043x0_3 (by decide +kernel))
private theorem g67043 : Mixed 67044 67049 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s67049x0_1 : Sum (candidate 67049) 1 160 (-867) := checked (by decide +kernel)
private theorem p67049x0_1 : Sum (page 67049) 0 32 13750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67049x1_2 : Sum (page 67049) 32 32 (-11069) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67049x2_3 : Sum (page 67049) 64 27 (-10133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67049x1_3 : Sum (page 67049) 32 59 (-21202) := join (a:=32) (n:=32) (m:=27) (z:=(-11069)) (w:=(-10133)) p67049x1_2 p67049x2_3
private theorem p67049x0_3 : Sum (page 67049) 0 91 (-7452) := join (a:=0) (n:=32) (m:=59) (z:=13750) (w:=(-21202)) p67049x0_1 p67049x1_3
private theorem r67049 : Mixed 67049 67050 := rect_one (certify (K:=160) (blocks:=91) (s:=(-867)) (t:=(-7452)) (by decide +kernel) s67049x0_1 p67049x0_3 (by decide +kernel))
private theorem g67049 : Mixed 67050 67057 := from_sparse (skip_interval (n:=7) (w:=0x400a02018102602) (by decide +kernel))
private theorem s67057x0_1 : Sum (candidate 67057) 1 160 (-831) := checked (by decide +kernel)
private theorem p67057x0_1 : Sum (page 67057) 0 32 13758 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67057x1_2 : Sum (page 67057) 32 32 (-11120) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67057x2_3 : Sum (page 67057) 64 27 (-10126) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67057x1_3 : Sum (page 67057) 32 59 (-21246) := join (a:=32) (n:=32) (m:=27) (z:=(-11120)) (w:=(-10126)) p67057x1_2 p67057x2_3
private theorem p67057x0_3 : Sum (page 67057) 0 91 (-7488) := join (a:=0) (n:=32) (m:=59) (z:=13758) (w:=(-21246)) p67057x0_1 p67057x1_3
private theorem r67057 : Mixed 67057 67058 := rect_one (certify (K:=160) (blocks:=91) (s:=(-831)) (t:=(-7488)) (by decide +kernel) s67057x0_1 p67057x0_3 (by decide +kernel))
private theorem g67057 : Mixed 67058 67061 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s67061x0_1 : Sum (candidate 67061) 1 160 (-875) := checked (by decide +kernel)
private theorem p67061x0_1 : Sum (page 67061) 0 32 13746 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67061x1_2 : Sum (page 67061) 32 32 (-11087) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67061x2_3 : Sum (page 67061) 64 27 (-10103) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67061x1_3 : Sum (page 67061) 32 59 (-21190) := join (a:=32) (n:=32) (m:=27) (z:=(-11087)) (w:=(-10103)) p67061x1_2 p67061x2_3
private theorem p67061x0_3 : Sum (page 67061) 0 91 (-7444) := join (a:=0) (n:=32) (m:=59) (z:=13746) (w:=(-21190)) p67061x0_1 p67061x1_3
private theorem r67061 : Mixed 67061 67062 := rect_one (certify (K:=160) (blocks:=91) (s:=(-875)) (t:=(-7444)) (by decide +kernel) s67061x0_1 p67061x0_3 (by decide +kernel))
private theorem g67061 : Mixed 67062 67073 := from_sparse (skip_interval (n:=11) (w:=0x20c0602178100e02018218e02) (by decide +kernel))
private theorem s67073x0_1 : Sum (candidate 67073) 1 159 (-845) := checked (by decide +kernel)
private theorem p67073x0_1 : Sum (page 67073) 0 32 13773 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67073x1_2 : Sum (page 67073) 32 32 (-11099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67073x2_3 : Sum (page 67073) 64 27 (-10096) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67073x1_3 : Sum (page 67073) 32 59 (-21195) := join (a:=32) (n:=32) (m:=27) (z:=(-11099)) (w:=(-10096)) p67073x1_2 p67073x2_3
private theorem p67073x0_3 : Sum (page 67073) 0 91 (-7422) := join (a:=0) (n:=32) (m:=59) (z:=13773) (w:=(-21195)) p67073x0_1 p67073x1_3
private theorem r67073 : Mixed 67073 67074 := rect_one (certify (K:=159) (blocks:=91) (s:=(-845)) (t:=(-7422)) (by decide +kernel) s67073x0_1 p67073x0_3 (by decide +kernel))
private theorem g67073 : Mixed 67074 67079 := from_sparse (skip_interval (n:=5) (w:=0x2048103202) (by decide +kernel))
private theorem s67079x0_1 : Sum (candidate 67079) 1 159 (-854) := checked (by decide +kernel)
private theorem p67079x0_1 : Sum (page 67079) 0 32 13751 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67079x1_2 : Sum (page 67079) 32 32 (-11082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67079x2_3 : Sum (page 67079) 64 27 (-10082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67079x1_3 : Sum (page 67079) 32 59 (-21164) := join (a:=32) (n:=32) (m:=27) (z:=(-11082)) (w:=(-10082)) p67079x1_2 p67079x2_3
private theorem p67079x0_3 : Sum (page 67079) 0 91 (-7413) := join (a:=0) (n:=32) (m:=59) (z:=13751) (w:=(-21164)) p67079x0_1 p67079x1_3
private theorem r67079 : Mixed 67079 67080 := rect_one (certify (K:=159) (blocks:=91) (s:=(-854)) (t:=(-7413)) (by decide +kernel) s67079x0_1 p67079x0_3 (by decide +kernel))
private theorem g67079 : Mixed 67080 67103 := from_sparse (skip_interval (n:=23) (w:=0x8060408809ca080d80952040b8080610248080a04018086208) (by decide +kernel))
private theorem s67103x0_1 : Sum (candidate 67103) 1 159 (-818) := checked (by decide +kernel)
private theorem p67103x0_1 : Sum (page 67103) 0 32 13707 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67103x1_2 : Sum (page 67103) 32 32 (-11076) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67103x2_3 : Sum (page 67103) 64 27 (-10080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67103x1_3 : Sum (page 67103) 32 59 (-21156) := join (a:=32) (n:=32) (m:=27) (z:=(-11076)) (w:=(-10080)) p67103x1_2 p67103x2_3
private theorem p67103x0_3 : Sum (page 67103) 0 91 (-7449) := join (a:=0) (n:=32) (m:=59) (z:=13707) (w:=(-21156)) p67103x0_1 p67103x1_3
private theorem r67103 : Mixed 67103 67104 := rect_one (certify (K:=159) (blocks:=91) (s:=(-818)) (t:=(-7449)) (by decide +kernel) s67103x0_1 p67103x0_3 (by decide +kernel))
private theorem g67103 : Mixed 67104 67121 := from_sparse (skip_interval (n:=17) (w:=0x10018085204028081208058080e04018080a20) (by decide +kernel))
private theorem s67121x0_1 : Sum (candidate 67121) 1 159 (-780) := checked (by decide +kernel)
private theorem p67121x0_1 : Sum (page 67121) 0 32 13702 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67121x1_2 : Sum (page 67121) 32 32 (-11059) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67121x2_3 : Sum (page 67121) 64 27 (-10130) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67121x1_3 : Sum (page 67121) 32 59 (-21189) := join (a:=32) (n:=32) (m:=27) (z:=(-11059)) (w:=(-10130)) p67121x1_2 p67121x2_3
private theorem p67121x0_3 : Sum (page 67121) 0 91 (-7487) := join (a:=0) (n:=32) (m:=59) (z:=13702) (w:=(-21189)) p67121x0_1 p67121x1_3
private theorem r67121 : Mixed 67121 67122 := rect_one (certify (K:=159) (blocks:=91) (s:=(-780)) (t:=(-7487)) (by decide +kernel) s67121x0_1 p67121x0_3 (by decide +kernel))
private theorem g67121 : Mixed 67122 67129 := from_sparse (skip_interval (n:=7) (w:=0x202602018100e02) (by decide +kernel))
private theorem s67129x0_1 : Sum (candidate 67129) 1 159 (-818) := checked (by decide +kernel)
private theorem p67129x0_1 : Sum (page 67129) 0 32 13686 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67129x1_2 : Sum (page 67129) 32 32 (-11014) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67129x2_3 : Sum (page 67129) 64 27 (-10121) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67129x1_3 : Sum (page 67129) 32 59 (-21135) := join (a:=32) (n:=32) (m:=27) (z:=(-11014)) (w:=(-10121)) p67129x1_2 p67129x2_3
private theorem p67129x0_3 : Sum (page 67129) 0 91 (-7449) := join (a:=0) (n:=32) (m:=59) (z:=13686) (w:=(-21135)) p67129x0_1 p67129x1_3
private theorem r67129 : Mixed 67129 67130 := rect_one (certify (K:=159) (blocks:=91) (s:=(-818)) (t:=(-7449)) (by decide +kernel) s67129x0_1 p67129x0_3 (by decide +kernel))
private theorem g67129 : Mixed 67130 67139 := from_sparse (skip_interval (n:=9) (w:=0x2019000a02058101202) (by decide +kernel))
private theorem s67139x0_1 : Sum (candidate 67139) 1 159 (-812) := checked (by decide +kernel)
private theorem p67139x0_1 : Sum (page 67139) 0 32 13716 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67139x1_2 : Sum (page 67139) 32 32 (-11032) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67139x2_3 : Sum (page 67139) 64 27 (-10139) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67139x1_3 : Sum (page 67139) 32 59 (-21171) := join (a:=32) (n:=32) (m:=27) (z:=(-11032)) (w:=(-10139)) p67139x1_2 p67139x2_3
private theorem p67139x0_3 : Sum (page 67139) 0 91 (-7455) := join (a:=0) (n:=32) (m:=59) (z:=13716) (w:=(-21171)) p67139x0_1 p67139x1_3
private theorem r67139 : Mixed 67139 67140 := rect_one (certify (K:=159) (blocks:=91) (s:=(-812)) (t:=(-7455)) (by decide +kernel) s67139x0_1 p67139x0_3 (by decide +kernel))
private theorem g67139 : Mixed 67140 67141 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s67141x0_1 : Sum (candidate 67141) 1 159 (-790) := checked (by decide +kernel)
private theorem p67141x0_1 : Sum (page 67141) 0 32 13721 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67141x1_2 : Sum (page 67141) 32 32 (-11052) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67141x2_3 : Sum (page 67141) 64 27 (-10146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67141x1_3 : Sum (page 67141) 32 59 (-21198) := join (a:=32) (n:=32) (m:=27) (z:=(-11052)) (w:=(-10146)) p67141x1_2 p67141x2_3
private theorem p67141x0_3 : Sum (page 67141) 0 91 (-7477) := join (a:=0) (n:=32) (m:=59) (z:=13721) (w:=(-21198)) p67141x0_1 p67141x1_3
private theorem r67141 : Mixed 67141 67142 := rect_one (certify (K:=159) (blocks:=91) (s:=(-790)) (t:=(-7477)) (by decide +kernel) s67141x0_1 p67141x0_3 (by decide +kernel))
private theorem g67141 : Mixed 67142 67153 := from_sparse (skip_interval (n:=11) (w:=0x400e0228810a602028200602) (by decide +kernel))
private theorem s67153x0_1 : Sum (candidate 67153) 1 159 (-782) := checked (by decide +kernel)
private theorem p67153x0_1 : Sum (page 67153) 0 32 13687 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67153x1_2 : Sum (page 67153) 32 32 (-11027) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67153x2_3 : Sum (page 67153) 64 27 (-10145) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67153x1_3 : Sum (page 67153) 32 59 (-21172) := join (a:=32) (n:=32) (m:=27) (z:=(-11027)) (w:=(-10145)) p67153x1_2 p67153x2_3
private theorem p67153x0_3 : Sum (page 67153) 0 91 (-7485) := join (a:=0) (n:=32) (m:=59) (z:=13687) (w:=(-21172)) p67153x0_1 p67153x1_3
private theorem r67153 : Mixed 67153 67154 := rect_one (certify (K:=159) (blocks:=91) (s:=(-782)) (t:=(-7485)) (by decide +kernel) s67153x0_1 p67153x0_3 (by decide +kernel))
private theorem g67153 : Mixed 67154 67157 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s67157x0_1 : Sum (candidate 67157) 1 159 (-775) := checked (by decide +kernel)
private theorem p67157x0_1 : Sum (page 67157) 0 32 13679 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67157x1_2 : Sum (page 67157) 32 32 (-11016) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67157x2_3 : Sum (page 67157) 64 27 (-10155) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67157x1_3 : Sum (page 67157) 32 59 (-21171) := join (a:=32) (n:=32) (m:=27) (z:=(-11016)) (w:=(-10155)) p67157x1_2 p67157x2_3
private theorem p67157x0_3 : Sum (page 67157) 0 91 (-7492) := join (a:=0) (n:=32) (m:=59) (z:=13679) (w:=(-21171)) p67157x0_1 p67157x1_3
private theorem r67157 : Mixed 67157 67158 := rect_one (certify (K:=159) (blocks:=91) (s:=(-775)) (t:=(-7492)) (by decide +kernel) s67157x0_1 p67157x0_3 (by decide +kernel))
private theorem g67157 : Mixed 67158 67169 := from_sparse (skip_interval (n:=11) (w:=0x801202028105e0201821de02) (by decide +kernel))
private theorem s67169x0_1 : Sum (candidate 67169) 1 159 (-787) := checked (by decide +kernel)
private theorem p67169x0_1 : Sum (page 67169) 0 32 13689 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67169x1_2 : Sum (page 67169) 32 32 (-10986) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67169x2_3 : Sum (page 67169) 64 27 (-10183) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67169x1_3 : Sum (page 67169) 32 59 (-21169) := join (a:=32) (n:=32) (m:=27) (z:=(-10986)) (w:=(-10183)) p67169x1_2 p67169x2_3
private theorem p67169x0_3 : Sum (page 67169) 0 91 (-7480) := join (a:=0) (n:=32) (m:=59) (z:=13689) (w:=(-21169)) p67169x0_1 p67169x1_3
private theorem r67169 : Mixed 67169 67170 := rect_one (certify (K:=159) (blocks:=91) (s:=(-787)) (t:=(-7480)) (by decide +kernel) s67169x0_1 p67169x0_3 (by decide +kernel))
private theorem g67169 : Mixed 67170 67181 := from_sparse (skip_interval (n:=11) (w:=0x100602058203202018101a02) (by decide +kernel))
private theorem s67181x0_1 : Sum (candidate 67181) 1 159 (-773) := checked (by decide +kernel)
private theorem p67181x0_1 : Sum (page 67181) 0 32 13695 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67181x1_2 : Sum (page 67181) 32 32 (-10976) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67181x2_3 : Sum (page 67181) 64 27 (-10213) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67181x1_3 : Sum (page 67181) 32 59 (-21189) := join (a:=32) (n:=32) (m:=27) (z:=(-10976)) (w:=(-10213)) p67181x1_2 p67181x2_3
private theorem p67181x0_3 : Sum (page 67181) 0 91 (-7494) := join (a:=0) (n:=32) (m:=59) (z:=13695) (w:=(-21189)) p67181x0_1 p67181x1_3
private theorem r67181 : Mixed 67181 67182 := rect_one (certify (K:=159) (blocks:=91) (s:=(-773)) (t:=(-7494)) (by decide +kernel) s67181x0_1 p67181x0_3 (by decide +kernel))
private theorem g67181 : Mixed 67182 67187 := from_sparse (skip_interval (n:=5) (w:=0x204840fe02) (by decide +kernel))
private theorem s67187x0_1 : Sum (candidate 67187) 1 159 (-778) := checked (by decide +kernel)
private theorem p67187x0_1 : Sum (page 67187) 0 32 13690 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67187x1_2 : Sum (page 67187) 32 32 (-10962) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67187x2_3 : Sum (page 67187) 64 27 (-10217) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67187x1_3 : Sum (page 67187) 32 59 (-21179) := join (a:=32) (n:=32) (m:=27) (z:=(-10962)) (w:=(-10217)) p67187x1_2 p67187x2_3
private theorem p67187x0_3 : Sum (page 67187) 0 91 (-7489) := join (a:=0) (n:=32) (m:=59) (z:=13690) (w:=(-21179)) p67187x0_1 p67187x1_3
private theorem r67187 : Mixed 67187 67188 := rect_one (certify (K:=159) (blocks:=91) (s:=(-778)) (t:=(-7489)) (by decide +kernel) s67187x0_1 p67187x0_3 (by decide +kernel))
private theorem g67187 : Mixed 67188 67189 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s67189x0_1 : Sum (candidate 67189) 1 159 (-790) := checked (by decide +kernel)
private theorem p67189x0_1 : Sum (page 67189) 0 32 13677 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67189x1_2 : Sum (page 67189) 32 32 (-10958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67189x2_3 : Sum (page 67189) 64 27 (-10196) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67189x1_3 : Sum (page 67189) 32 59 (-21154) := join (a:=32) (n:=32) (m:=27) (z:=(-10958)) (w:=(-10196)) p67189x1_2 p67189x2_3
private theorem p67189x0_3 : Sum (page 67189) 0 91 (-7477) := join (a:=0) (n:=32) (m:=59) (z:=13677) (w:=(-21154)) p67189x0_1 p67189x1_3
private theorem r67189 : Mixed 67189 67190 := rect_one (certify (K:=159) (blocks:=91) (s:=(-790)) (t:=(-7477)) (by decide +kernel) s67189x0_1 p67189x0_3 (by decide +kernel))
private theorem g67189 : Mixed 67190 67211 := from_sparse (skip_interval (n:=21) (w:=0x2018200e0202810360208a001602018100a02038200602) (by decide +kernel))
private theorem s67211x0_1 : Sum (candidate 67211) 1 159 (-770) := checked (by decide +kernel)
private theorem p67211x0_1 : Sum (page 67211) 0 32 13750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67211x1_2 : Sum (page 67211) 32 32 (-11096) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67211x2_3 : Sum (page 67211) 64 27 (-10151) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67211x1_3 : Sum (page 67211) 32 59 (-21247) := join (a:=32) (n:=32) (m:=27) (z:=(-11096)) (w:=(-10151)) p67211x1_2 p67211x2_3
private theorem p67211x0_3 : Sum (page 67211) 0 91 (-7497) := join (a:=0) (n:=32) (m:=59) (z:=13750) (w:=(-21247)) p67211x0_1 p67211x1_3
private theorem r67211 : Mixed 67211 67212 := rect_one (certify (K:=159) (blocks:=91) (s:=(-770)) (t:=(-7497)) (by decide +kernel) s67211x0_1 p67211x0_3 (by decide +kernel))
private theorem g67211 : Mixed 67212 67213 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s67213x0_1 : Sum (candidate 67213) 1 159 (-761) := checked (by decide +kernel)
private theorem p67213x0_1 : Sum (page 67213) 0 32 13739 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67213x1_2 : Sum (page 67213) 32 32 (-11082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67213x2_3 : Sum (page 67213) 64 27 (-10163) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67213x1_3 : Sum (page 67213) 32 59 (-21245) := join (a:=32) (n:=32) (m:=27) (z:=(-11082)) (w:=(-10163)) p67213x1_2 p67213x2_3
private theorem p67213x0_3 : Sum (page 67213) 0 91 (-7506) := join (a:=0) (n:=32) (m:=59) (z:=13739) (w:=(-21245)) p67213x0_1 p67213x1_3
private theorem r67213 : Mixed 67213 67214 := rect_one (certify (K:=159) (blocks:=91) (s:=(-761)) (t:=(-7506)) (by decide +kernel) s67213x0_1 p67213x0_3 (by decide +kernel))
private theorem g67213 : Mixed 67214 67217 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s67217x0_1 : Sum (candidate 67217) 1 159 (-783) := checked (by decide +kernel)
private theorem p67217x0_1 : Sum (page 67217) 0 32 13694 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67217x1_2 : Sum (page 67217) 32 32 (-11031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67217x2_3 : Sum (page 67217) 64 27 (-10147) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67217x1_3 : Sum (page 67217) 32 59 (-21178) := join (a:=32) (n:=32) (m:=27) (z:=(-11031)) (w:=(-10147)) p67217x1_2 p67217x2_3
private theorem p67217x0_3 : Sum (page 67217) 0 91 (-7484) := join (a:=0) (n:=32) (m:=59) (z:=13694) (w:=(-21178)) p67217x0_1 p67217x1_3
private theorem r67217 : Mixed 67217 67218 := rect_one (certify (K:=159) (blocks:=91) (s:=(-783)) (t:=(-7484)) (by decide +kernel) s67217x0_1 p67217x0_3 (by decide +kernel))
private theorem g67217 : Mixed 67218 67219 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s67219x0_1 : Sum (candidate 67219) 1 159 (-771) := checked (by decide +kernel)
private theorem p67219x0_1 : Sum (page 67219) 0 32 13680 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67219x1_2 : Sum (page 67219) 32 32 (-11035) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67219x2_3 : Sum (page 67219) 64 27 (-10141) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67219x1_3 : Sum (page 67219) 32 59 (-21176) := join (a:=32) (n:=32) (m:=27) (z:=(-11035)) (w:=(-10141)) p67219x1_2 p67219x2_3
private theorem p67219x0_3 : Sum (page 67219) 0 91 (-7496) := join (a:=0) (n:=32) (m:=59) (z:=13680) (w:=(-21176)) p67219x0_1 p67219x1_3
private theorem r67219 : Mixed 67219 67220 := rect_one (certify (K:=159) (blocks:=91) (s:=(-771)) (t:=(-7496)) (by decide +kernel) s67219x0_1 p67219x0_3 (by decide +kernel))
private theorem g67219 : Mixed 67220 67231 := from_sparse (skip_interval (n:=11) (w:=0x82e04018083208068081204) (by decide +kernel))
private theorem s67231x0_1 : Sum (candidate 67231) 1 159 (-746) := checked (by decide +kernel)
private theorem p67231x0_1 : Sum (page 67231) 0 32 13663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67231x1_2 : Sum (page 67231) 32 32 (-11051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67231x2_3 : Sum (page 67231) 64 27 (-10133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67231x1_3 : Sum (page 67231) 32 59 (-21184) := join (a:=32) (n:=32) (m:=27) (z:=(-11051)) (w:=(-10133)) p67231x1_2 p67231x2_3
private theorem p67231x0_3 : Sum (page 67231) 0 91 (-7521) := join (a:=0) (n:=32) (m:=59) (z:=13663) (w:=(-21184)) p67231x0_1 p67231x1_3
private theorem r67231 : Mixed 67231 67232 := rect_one (certify (K:=159) (blocks:=91) (s:=(-746)) (t:=(-7521)) (by decide +kernel) s67231x0_1 p67231x0_3 (by decide +kernel))
private theorem g67231 : Mixed 67232 67247 := from_sparse (skip_interval (n:=15) (w:=0x80604058082608048088e04028080620) (by decide +kernel))
private theorem s67247x0_1 : Sum (candidate 67247) 1 159 (-769) := checked (by decide +kernel)
private theorem p67247x0_1 : Sum (page 67247) 0 32 13706 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67247x1_2 : Sum (page 67247) 32 32 (-11062) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67247x2_3 : Sum (page 67247) 64 27 (-10142) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67247x1_3 : Sum (page 67247) 32 59 (-21204) := join (a:=32) (n:=32) (m:=27) (z:=(-11062)) (w:=(-10142)) p67247x1_2 p67247x2_3
private theorem p67247x0_3 : Sum (page 67247) 0 91 (-7498) := join (a:=0) (n:=32) (m:=59) (z:=13706) (w:=(-21204)) p67247x0_1 p67247x1_3
private theorem r67247 : Mixed 67247 67248 := rect_one (certify (K:=159) (blocks:=91) (s:=(-769)) (t:=(-7498)) (by decide +kernel) s67247x0_1 p67247x0_3 (by decide +kernel))
private theorem g67247 : Mixed 67248 67261 := from_sparse (skip_interval (n:=13) (w:=0x433808360802808da04018080e10) (by decide +kernel))
private theorem s67261x0_1 : Sum (candidate 67261) 1 159 (-752) := checked (by decide +kernel)
private theorem p67261x0_1 : Sum (page 67261) 0 32 13714 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67261x1_2 : Sum (page 67261) 32 32 (-11081) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67261x2_3 : Sum (page 67261) 64 27 (-10148) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67261x1_3 : Sum (page 67261) 32 59 (-21229) := join (a:=32) (n:=32) (m:=27) (z:=(-11081)) (w:=(-10148)) p67261x1_2 p67261x2_3
private theorem p67261x0_3 : Sum (page 67261) 0 91 (-7515) := join (a:=0) (n:=32) (m:=59) (z:=13714) (w:=(-21229)) p67261x0_1 p67261x1_3
private theorem r67261 : Mixed 67261 67262 := rect_one (certify (K:=159) (blocks:=91) (s:=(-752)) (t:=(-7515)) (by decide +kernel) s67261x0_1 p67261x0_3 (by decide +kernel))
private theorem g67261 : Mixed 67262 67271 := from_sparse (skip_interval (n:=9) (w:=0x2018111202029000602) (by decide +kernel))
private theorem s67271x0_1 : Sum (candidate 67271) 1 159 (-720) := checked (by decide +kernel)
private theorem p67271x0_1 : Sum (page 67271) 0 32 13687 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67271x1_2 : Sum (page 67271) 32 32 (-11118) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67271x2_3 : Sum (page 67271) 64 27 (-10116) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67271x1_3 : Sum (page 67271) 32 59 (-21234) := join (a:=32) (n:=32) (m:=27) (z:=(-11118)) (w:=(-10116)) p67271x1_2 p67271x2_3
private theorem p67271x0_3 : Sum (page 67271) 0 91 (-7547) := join (a:=0) (n:=32) (m:=59) (z:=13687) (w:=(-21234)) p67271x0_1 p67271x1_3
private theorem r67271 : Mixed 67271 67272 := rect_one (certify (K:=159) (blocks:=91) (s:=(-720)) (t:=(-7547)) (by decide +kernel) s67271x0_1 p67271x0_3 (by decide +kernel))
private theorem g67271 : Mixed 67272 67273 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s67273x0_1 : Sum (candidate 67273) 1 159 (-726) := checked (by decide +kernel)
private theorem p67273x0_1 : Sum (page 67273) 0 32 13680 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67273x1_2 : Sum (page 67273) 32 32 (-11106) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67273x2_3 : Sum (page 67273) 64 27 (-10115) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67273x1_3 : Sum (page 67273) 32 59 (-21221) := join (a:=32) (n:=32) (m:=27) (z:=(-11106)) (w:=(-10115)) p67273x1_2 p67273x2_3
private theorem p67273x0_3 : Sum (page 67273) 0 91 (-7541) := join (a:=0) (n:=32) (m:=59) (z:=13680) (w:=(-21221)) p67273x0_1 p67273x1_3
private theorem r67273 : Mixed 67273 67274 := rect_one (certify (K:=159) (blocks:=91) (s:=(-726)) (t:=(-7541)) (by decide +kernel) s67273x0_1 p67273x0_3 (by decide +kernel))
private theorem g67273 : Mixed 67274 67289 := from_sparse (skip_interval (n:=15) (w:=0x200602028107a02018402602188101202) (by decide +kernel))
private theorem s67289x0_1 : Sum (candidate 67289) 1 159 (-772) := checked (by decide +kernel)
private theorem p67289x0_1 : Sum (page 67289) 0 32 13639 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67289x1_2 : Sum (page 67289) 32 32 (-11040) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67289x2_3 : Sum (page 67289) 64 27 (-10094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67289x1_3 : Sum (page 67289) 32 59 (-21134) := join (a:=32) (n:=32) (m:=27) (z:=(-11040)) (w:=(-10094)) p67289x1_2 p67289x2_3
private theorem p67289x0_3 : Sum (page 67289) 0 91 (-7495) := join (a:=0) (n:=32) (m:=59) (z:=13639) (w:=(-21134)) p67289x0_1 p67289x1_3
private theorem r67289 : Mixed 67289 67290 := rect_one (certify (K:=159) (blocks:=91) (s:=(-772)) (t:=(-7495)) (by decide +kernel) s67289x0_1 p67289x0_3 (by decide +kernel))
private theorem g67289 : Mixed 67290 67307 := from_sparse (skip_interval (n:=17) (w:=0x2018202202068100602568800a02048100e02) (by decide +kernel))
private theorem s67307x0_1 : Sum (candidate 67307) 1 159 (-795) := checked (by decide +kernel)
private theorem p67307x0_1 : Sum (page 67307) 0 32 13641 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67307x1_2 : Sum (page 67307) 32 32 (-11014) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67307x2_3 : Sum (page 67307) 64 27 (-10099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67307x1_3 : Sum (page 67307) 32 59 (-21113) := join (a:=32) (n:=32) (m:=27) (z:=(-11014)) (w:=(-10099)) p67307x1_2 p67307x2_3
private theorem p67307x0_3 : Sum (page 67307) 0 91 (-7472) := join (a:=0) (n:=32) (m:=59) (z:=13641) (w:=(-21113)) p67307x0_1 p67307x1_3
private theorem r67307 : Mixed 67307 67308 := rect_one (certify (K:=159) (blocks:=91) (s:=(-795)) (t:=(-7472)) (by decide +kernel) s67307x0_1 p67307x0_3 (by decide +kernel))
private theorem g67307 : Mixed 67308 67339 := from_sparse (skip_interval (n:=31) (w:=0x9d208018080e04058081300068083204018082e0803808060402808a610798081604) (by decide +kernel))
private theorem s67339x0_1 : Sum (candidate 67339) 1 159 (-843) := checked (by decide +kernel)
private theorem p67339x0_1 : Sum (page 67339) 0 32 13662 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67339x1_2 : Sum (page 67339) 32 32 (-10998) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67339x2_3 : Sum (page 67339) 64 27 (-10088) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67339x1_3 : Sum (page 67339) 32 59 (-21086) := join (a:=32) (n:=32) (m:=27) (z:=(-10998)) (w:=(-10088)) p67339x1_2 p67339x2_3
private theorem p67339x0_3 : Sum (page 67339) 0 91 (-7424) := join (a:=0) (n:=32) (m:=59) (z:=13662) (w:=(-21086)) p67339x0_1 p67339x1_3
private theorem r67339 : Mixed 67339 67340 := rect_one (certify (K:=159) (blocks:=91) (s:=(-843)) (t:=(-7424)) (by decide +kernel) s67339x0_1 p67339x0_3 (by decide +kernel))
private theorem g67339 : Mixed 67340 67343 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s67343x0_1 : Sum (candidate 67343) 1 159 (-865) := checked (by decide +kernel)
private theorem p67343x0_1 : Sum (page 67343) 0 32 13688 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67343x1_2 : Sum (page 67343) 32 32 (-10986) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67343x2_3 : Sum (page 67343) 64 27 (-10104) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67343x1_3 : Sum (page 67343) 32 59 (-21090) := join (a:=32) (n:=32) (m:=27) (z:=(-10986)) (w:=(-10104)) p67343x1_2 p67343x2_3
private theorem p67343x0_3 : Sum (page 67343) 0 91 (-7402) := join (a:=0) (n:=32) (m:=59) (z:=13688) (w:=(-21090)) p67343x0_1 p67343x1_3
private theorem r67343 : Mixed 67343 67344 := rect_one (certify (K:=159) (blocks:=91) (s:=(-865)) (t:=(-7402)) (by decide +kernel) s67343x0_1 p67343x0_3 (by decide +kernel))
private theorem g67343 : Mixed 67344 67349 := from_sparse (skip_interval (n:=5) (w:=0x4048080a10) (by decide +kernel))
private theorem s67349x0_1 : Sum (candidate 67349) 1 159 (-882) := checked (by decide +kernel)
private theorem p67349x0_1 : Sum (page 67349) 0 32 13674 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67349x1_2 : Sum (page 67349) 32 32 (-10976) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67349x2_3 : Sum (page 67349) 64 27 (-10083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67349x1_3 : Sum (page 67349) 32 59 (-21059) := join (a:=32) (n:=32) (m:=27) (z:=(-10976)) (w:=(-10083)) p67349x1_2 p67349x2_3
private theorem p67349x0_3 : Sum (page 67349) 0 91 (-7385) := join (a:=0) (n:=32) (m:=59) (z:=13674) (w:=(-21059)) p67349x0_1 p67349x1_3
private theorem r67349 : Mixed 67349 67350 := rect_one (certify (K:=159) (blocks:=91) (s:=(-882)) (t:=(-7385)) (by decide +kernel) s67349x0_1 p67349x0_3 (by decide +kernel))
private theorem g67349 : Mixed 67350 67369 := from_sparse (skip_interval (n:=19) (w:=0x202e020d8103e02038800602608100a02018205e02) (by decide +kernel))
private theorem s67369x0_1 : Sum (candidate 67369) 1 159 (-940) := checked (by decide +kernel)
private theorem p67369x0_1 : Sum (page 67369) 0 32 13680 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67369x1_2 : Sum (page 67369) 32 32 (-10953) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67369x2_3 : Sum (page 67369) 64 27 (-10054) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67369x1_3 : Sum (page 67369) 32 59 (-21007) := join (a:=32) (n:=32) (m:=27) (z:=(-10953)) (w:=(-10054)) p67369x1_2 p67369x2_3
private theorem p67369x0_3 : Sum (page 67369) 0 91 (-7327) := join (a:=0) (n:=32) (m:=59) (z:=13680) (w:=(-21007)) p67369x0_1 p67369x1_3
private theorem r67369 : Mixed 67369 67370 := rect_one (certify (K:=159) (blocks:=91) (s:=(-940)) (t:=(-7327)) (by decide +kernel) s67369x0_1 p67369x0_3 (by decide +kernel))
private theorem g67369 : Mixed 67370 67391 := from_sparse (skip_interval (n:=21) (w:=0x2018109e02028201202158101a0201840fa022c8100602) (by decide +kernel))
private theorem s67391x0_1 : Sum (candidate 67391) 1 159 (-914) := checked (by decide +kernel)
private theorem p67391x0_1 : Sum (page 67391) 0 32 13680 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67391x1_2 : Sum (page 67391) 32 32 (-10961) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67391x2_3 : Sum (page 67391) 64 27 (-10072) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67391x1_3 : Sum (page 67391) 32 59 (-21033) := join (a:=32) (n:=32) (m:=27) (z:=(-10961)) (w:=(-10072)) p67391x1_2 p67391x2_3
private theorem p67391x0_3 : Sum (page 67391) 0 91 (-7353) := join (a:=0) (n:=32) (m:=59) (z:=13680) (w:=(-21033)) p67391x0_1 p67391x1_3
private theorem r67391 : Mixed 67391 67392 := rect_one (certify (K:=159) (blocks:=91) (s:=(-914)) (t:=(-7353)) (by decide +kernel) s67391x0_1 p67391x0_3 (by decide +kernel))
private theorem g67391 : Mixed 67392 67399 := from_sparse (skip_interval (n:=7) (w:=0x8f204018082640) (by decide +kernel))
private theorem s67399x0_1 : Sum (candidate 67399) 1 159 (-916) := checked (by decide +kernel)
private theorem p67399x0_1 : Sum (page 67399) 0 32 13645 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67399x1_2 : Sum (page 67399) 32 32 (-10970) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67399x2_3 : Sum (page 67399) 64 27 (-10026) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67399x1_3 : Sum (page 67399) 32 59 (-20996) := join (a:=32) (n:=32) (m:=27) (z:=(-10970)) (w:=(-10026)) p67399x1_2 p67399x2_3
private theorem p67399x0_3 : Sum (page 67399) 0 91 (-7351) := join (a:=0) (n:=32) (m:=59) (z:=13645) (w:=(-20996)) p67399x0_1 p67399x1_3
private theorem r67399 : Mixed 67399 67400 := rect_one (certify (K:=159) (blocks:=91) (s:=(-916)) (t:=(-7351)) (by decide +kernel) s67399x0_1 p67399x0_3 (by decide +kernel))
private theorem g67399 : Mixed 67400 67409 := from_sparse (skip_interval (n:=9) (w:=0x10018080a04038081208) (by decide +kernel))
private theorem s67409x0_1 : Sum (candidate 67409) 1 159 (-885) := checked (by decide +kernel)
private theorem p67409x0_1 : Sum (page 67409) 0 32 13642 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67409x1_2 : Sum (page 67409) 32 32 (-10993) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67409x2_3 : Sum (page 67409) 64 27 (-10031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67409x1_3 : Sum (page 67409) 32 59 (-21024) := join (a:=32) (n:=32) (m:=27) (z:=(-10993)) (w:=(-10031)) p67409x1_2 p67409x2_3
private theorem p67409x0_3 : Sum (page 67409) 0 91 (-7382) := join (a:=0) (n:=32) (m:=59) (z:=13642) (w:=(-21024)) p67409x0_1 p67409x1_3
private theorem r67409 : Mixed 67409 67410 := rect_one (certify (K:=159) (blocks:=91) (s:=(-885)) (t:=(-7382)) (by decide +kernel) s67409x0_1 p67409x0_3 (by decide +kernel))
private theorem g67409 : Mixed 67410 67411 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s67411x0_1 : Sum (candidate 67411) 1 159 (-894) := checked (by decide +kernel)
private theorem p67411x0_1 : Sum (page 67411) 0 32 13638 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67411x1_2 : Sum (page 67411) 32 32 (-10979) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67411x2_3 : Sum (page 67411) 64 27 (-10032) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67411x1_3 : Sum (page 67411) 32 59 (-21011) := join (a:=32) (n:=32) (m:=27) (z:=(-10979)) (w:=(-10032)) p67411x1_2 p67411x2_3
private theorem p67411x0_3 : Sum (page 67411) 0 91 (-7373) := join (a:=0) (n:=32) (m:=59) (z:=13638) (w:=(-21011)) p67411x0_1 p67411x1_3
private theorem r67411 : Mixed 67411 67412 := rect_one (certify (K:=159) (blocks:=91) (s:=(-894)) (t:=(-7373)) (by decide +kernel) s67411x0_1 p67411x0_3 (by decide +kernel))
private theorem g67411 : Mixed 67412 67421 := from_sparse (skip_interval (n:=9) (w:=0x40d8080e08028080604) (by decide +kernel))
private theorem s67421x0_1 : Sum (candidate 67421) 1 159 (-894) := checked (by decide +kernel)
private theorem p67421x0_1 : Sum (page 67421) 0 32 13604 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67421x1_2 : Sum (page 67421) 32 32 (-10933) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67421x2_3 : Sum (page 67421) 64 27 (-10044) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67421x1_3 : Sum (page 67421) 32 59 (-20977) := join (a:=32) (n:=32) (m:=27) (z:=(-10933)) (w:=(-10044)) p67421x1_2 p67421x2_3
private theorem p67421x0_3 : Sum (page 67421) 0 91 (-7373) := join (a:=0) (n:=32) (m:=59) (z:=13604) (w:=(-20977)) p67421x0_1 p67421x1_3
private theorem r67421 : Mixed 67421 67422 := rect_one (certify (K:=159) (blocks:=91) (s:=(-894)) (t:=(-7373)) (by decide +kernel) s67421x0_1 p67421x0_3 (by decide +kernel))
private theorem g67421 : Mixed 67422 67427 := from_sparse (skip_interval (n:=5) (w:=0x2018817e02) (by decide +kernel))
private theorem s67427x0_1 : Sum (candidate 67427) 1 159 (-869) := checked (by decide +kernel)
private theorem p67427x0_1 : Sum (page 67427) 0 32 13626 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67427x1_2 : Sum (page 67427) 32 32 (-10989) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67427x2_3 : Sum (page 67427) 64 27 (-10035) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67427x1_3 : Sum (page 67427) 32 59 (-21024) := join (a:=32) (n:=32) (m:=27) (z:=(-10989)) (w:=(-10035)) p67427x1_2 p67427x2_3
private theorem p67427x0_3 : Sum (page 67427) 0 91 (-7398) := join (a:=0) (n:=32) (m:=59) (z:=13626) (w:=(-21024)) p67427x0_1 p67427x1_3
private theorem r67427 : Mixed 67427 67428 := rect_one (certify (K:=159) (blocks:=91) (s:=(-869)) (t:=(-7398)) (by decide +kernel) s67427x0_1 p67427x0_3 (by decide +kernel))
private theorem g67427 : Mixed 67428 67429 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s67429x0_1 : Sum (candidate 67429) 1 159 (-850) := checked (by decide +kernel)
private theorem p67429x0_1 : Sum (page 67429) 0 32 13620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67429x1_2 : Sum (page 67429) 32 32 (-10997) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67429x2_3 : Sum (page 67429) 64 27 (-10040) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67429x1_3 : Sum (page 67429) 32 59 (-21037) := join (a:=32) (n:=32) (m:=27) (z:=(-10997)) (w:=(-10040)) p67429x1_2 p67429x2_3
private theorem p67429x0_3 : Sum (page 67429) 0 91 (-7417) := join (a:=0) (n:=32) (m:=59) (z:=13620) (w:=(-21037)) p67429x0_1 p67429x1_3
private theorem r67429 : Mixed 67429 67430 := rect_one (certify (K:=159) (blocks:=91) (s:=(-850)) (t:=(-7417)) (by decide +kernel) s67429x0_1 p67429x0_3 (by decide +kernel))
private theorem g67429 : Mixed 67430 67433 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s67433x0_1 : Sum (candidate 67433) 1 159 (-838) := checked (by decide +kernel)
private theorem p67433x0_1 : Sum (page 67433) 0 32 13621 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67433x1_2 : Sum (page 67433) 32 32 (-11007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67433x2_3 : Sum (page 67433) 64 27 (-10043) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67433x1_3 : Sum (page 67433) 32 59 (-21050) := join (a:=32) (n:=32) (m:=27) (z:=(-11007)) (w:=(-10043)) p67433x1_2 p67433x2_3
private theorem p67433x0_3 : Sum (page 67433) 0 91 (-7429) := join (a:=0) (n:=32) (m:=59) (z:=13621) (w:=(-21050)) p67433x0_1 p67433x1_3
private theorem r67433 : Mixed 67433 67434 := rect_one (certify (K:=159) (blocks:=91) (s:=(-838)) (t:=(-7429)) (by decide +kernel) s67433x0_1 p67433x0_3 (by decide +kernel))
private theorem g67433 : Mixed 67434 67447 := from_sparse (skip_interval (n:=13) (w:=0x2028100602058402202048100a02) (by decide +kernel))
private theorem s67447x0_1 : Sum (candidate 67447) 1 159 (-827) := checked (by decide +kernel)
private theorem p67447x0_1 : Sum (page 67447) 0 32 13637 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67447x1_2 : Sum (page 67447) 32 32 (-11052) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67447x2_3 : Sum (page 67447) 64 27 (-10025) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67447x1_3 : Sum (page 67447) 32 59 (-21077) := join (a:=32) (n:=32) (m:=27) (z:=(-11052)) (w:=(-10025)) p67447x1_2 p67447x2_3
private theorem p67447x0_3 : Sum (page 67447) 0 91 (-7440) := join (a:=0) (n:=32) (m:=59) (z:=13637) (w:=(-21077)) p67447x0_1 p67447x1_3
private theorem r67447 : Mixed 67447 67448 := rect_one (certify (K:=159) (blocks:=91) (s:=(-827)) (t:=(-7440)) (by decide +kernel) s67447x0_1 p67447x0_3 (by decide +kernel))
private theorem g67447 : Mixed 67448 67453 := from_sparse (skip_interval (n:=5) (w:=0x4128080608) (by decide +kernel))
private theorem s67453x0_1 : Sum (candidate 67453) 1 159 (-835) := checked (by decide +kernel)
private theorem p67453x0_1 : Sum (page 67453) 0 32 13645 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67453x1_2 : Sum (page 67453) 32 32 (-11030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67453x2_3 : Sum (page 67453) 64 27 (-10047) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67453x1_3 : Sum (page 67453) 32 59 (-21077) := join (a:=32) (n:=32) (m:=27) (z:=(-11030)) (w:=(-10047)) p67453x1_2 p67453x2_3
private theorem p67453x0_3 : Sum (page 67453) 0 91 (-7432) := join (a:=0) (n:=32) (m:=59) (z:=13645) (w:=(-21077)) p67453x0_1 p67453x1_3
private theorem r67453 : Mixed 67453 67454 := rect_one (certify (K:=159) (blocks:=91) (s:=(-835)) (t:=(-7432)) (by decide +kernel) s67453x0_1 p67453x0_3 (by decide +kernel))
private theorem g67453 : Mixed 67454 67477 := from_sparse (skip_interval (n:=23) (w:=0x10320228840da02098100602028201602018100e0206a001202) (by decide +kernel))
private theorem s67477x0_1 : Sum (candidate 67477) 1 159 (-837) := checked (by decide +kernel)
private theorem p67477x0_1 : Sum (page 67477) 0 32 13665 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67477x1_2 : Sum (page 67477) 32 32 (-11037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67477x2_3 : Sum (page 67477) 64 27 (-10058) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67477x1_3 : Sum (page 67477) 32 59 (-21095) := join (a:=32) (n:=32) (m:=27) (z:=(-11037)) (w:=(-10058)) p67477x1_2 p67477x2_3
private theorem p67477x0_3 : Sum (page 67477) 0 91 (-7430) := join (a:=0) (n:=32) (m:=59) (z:=13665) (w:=(-21095)) p67477x0_1 p67477x1_3
private theorem r67477 : Mixed 67477 67478 := rect_one (certify (K:=159) (blocks:=91) (s:=(-837)) (t:=(-7430)) (by decide +kernel) s67477x0_1 p67477x0_3 (by decide +kernel))
private theorem g67477 : Mixed 67478 67481 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s67481x0_1 : Sum (candidate 67481) 1 159 (-840) := checked (by decide +kernel)
private theorem p67481x0_1 : Sum (page 67481) 0 32 13671 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67481x1_2 : Sum (page 67481) 32 32 (-11045) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67481x2_3 : Sum (page 67481) 64 27 (-10053) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p67481x1_3 : Sum (page 67481) 32 59 (-21098) := join (a:=32) (n:=32) (m:=27) (z:=(-11045)) (w:=(-10053)) p67481x1_2 p67481x2_3
private theorem p67481x0_3 : Sum (page 67481) 0 91 (-7427) := join (a:=0) (n:=32) (m:=59) (z:=13671) (w:=(-21098)) p67481x0_1 p67481x1_3
private theorem r67481 : Mixed 67481 67482 := rect_one (certify (K:=159) (blocks:=91) (s:=(-840)) (t:=(-7427)) (by decide +kernel) s67481x0_1 p67481x0_3 (by decide +kernel))
private theorem g67481 : Mixed 67482 67489 := from_sparse (skip_interval (n:=7) (w:=0x800e02018101a02) (by decide +kernel))
private theorem h0_1 : Mixed 66977 66978 := r66977
private theorem h1_2 : Mixed 66978 67003 := g66977
private theorem h2_3 : Mixed 67003 67004 := r67003
private theorem h1_3 : Mixed 66978 67004 := mixed_join (b:=67003) h1_2 h2_3
private theorem h0_3 : Mixed 66977 67004 := mixed_join (b:=66978) h0_1 h1_3
private theorem h3_4 : Mixed 67004 67021 := g67003
private theorem h4_5 : Mixed 67021 67022 := r67021
private theorem h5_6 : Mixed 67022 67033 := g67021
private theorem h4_6 : Mixed 67021 67033 := mixed_join (b:=67022) h4_5 h5_6
private theorem h3_6 : Mixed 67004 67033 := mixed_join (b:=67021) h3_4 h4_6
private theorem h0_6 : Mixed 66977 67033 := mixed_join (b:=67004) h0_3 h3_6
private theorem h6_7 : Mixed 67033 67034 := r67033
private theorem h7_8 : Mixed 67034 67043 := g67033
private theorem h8_9 : Mixed 67043 67044 := r67043
private theorem h7_9 : Mixed 67034 67044 := mixed_join (b:=67043) h7_8 h8_9
private theorem h6_9 : Mixed 67033 67044 := mixed_join (b:=67034) h6_7 h7_9
private theorem h9_10 : Mixed 67044 67049 := g67043
private theorem h10_11 : Mixed 67049 67050 := r67049
private theorem h11_12 : Mixed 67050 67057 := g67049
private theorem h10_12 : Mixed 67049 67057 := mixed_join (b:=67050) h10_11 h11_12
private theorem h9_12 : Mixed 67044 67057 := mixed_join (b:=67049) h9_10 h10_12
private theorem h6_12 : Mixed 67033 67057 := mixed_join (b:=67044) h6_9 h9_12
private theorem h0_12 : Mixed 66977 67057 := mixed_join (b:=67033) h0_6 h6_12
private theorem h12_13 : Mixed 67057 67058 := r67057
private theorem h13_14 : Mixed 67058 67061 := g67057
private theorem h14_15 : Mixed 67061 67062 := r67061
private theorem h13_15 : Mixed 67058 67062 := mixed_join (b:=67061) h13_14 h14_15
private theorem h12_15 : Mixed 67057 67062 := mixed_join (b:=67058) h12_13 h13_15
private theorem h15_16 : Mixed 67062 67073 := g67061
private theorem h16_17 : Mixed 67073 67074 := r67073
private theorem h17_18 : Mixed 67074 67079 := g67073
private theorem h16_18 : Mixed 67073 67079 := mixed_join (b:=67074) h16_17 h17_18
private theorem h15_18 : Mixed 67062 67079 := mixed_join (b:=67073) h15_16 h16_18
private theorem h12_18 : Mixed 67057 67079 := mixed_join (b:=67062) h12_15 h15_18
private theorem h18_19 : Mixed 67079 67080 := r67079
private theorem h19_20 : Mixed 67080 67103 := g67079
private theorem h20_21 : Mixed 67103 67104 := r67103
private theorem h19_21 : Mixed 67080 67104 := mixed_join (b:=67103) h19_20 h20_21
private theorem h18_21 : Mixed 67079 67104 := mixed_join (b:=67080) h18_19 h19_21
private theorem h21_22 : Mixed 67104 67121 := g67103
private theorem h22_23 : Mixed 67121 67122 := r67121
private theorem h23_24 : Mixed 67122 67129 := g67121
private theorem h22_24 : Mixed 67121 67129 := mixed_join (b:=67122) h22_23 h23_24
private theorem h21_24 : Mixed 67104 67129 := mixed_join (b:=67121) h21_22 h22_24
private theorem h18_24 : Mixed 67079 67129 := mixed_join (b:=67104) h18_21 h21_24
private theorem h12_24 : Mixed 67057 67129 := mixed_join (b:=67079) h12_18 h18_24
private theorem h0_24 : Mixed 66977 67129 := mixed_join (b:=67057) h0_12 h12_24
private theorem h24_25 : Mixed 67129 67130 := r67129
private theorem h25_26 : Mixed 67130 67139 := g67129
private theorem h26_27 : Mixed 67139 67140 := r67139
private theorem h25_27 : Mixed 67130 67140 := mixed_join (b:=67139) h25_26 h26_27
private theorem h24_27 : Mixed 67129 67140 := mixed_join (b:=67130) h24_25 h25_27
private theorem h27_28 : Mixed 67140 67141 := g67139
private theorem h28_29 : Mixed 67141 67142 := r67141
private theorem h29_30 : Mixed 67142 67153 := g67141
private theorem h28_30 : Mixed 67141 67153 := mixed_join (b:=67142) h28_29 h29_30
private theorem h27_30 : Mixed 67140 67153 := mixed_join (b:=67141) h27_28 h28_30
private theorem h24_30 : Mixed 67129 67153 := mixed_join (b:=67140) h24_27 h27_30
private theorem h30_31 : Mixed 67153 67154 := r67153
private theorem h31_32 : Mixed 67154 67157 := g67153
private theorem h32_33 : Mixed 67157 67158 := r67157
private theorem h31_33 : Mixed 67154 67158 := mixed_join (b:=67157) h31_32 h32_33
private theorem h30_33 : Mixed 67153 67158 := mixed_join (b:=67154) h30_31 h31_33
private theorem h33_34 : Mixed 67158 67169 := g67157
private theorem h34_35 : Mixed 67169 67170 := r67169
private theorem h35_36 : Mixed 67170 67181 := g67169
private theorem h34_36 : Mixed 67169 67181 := mixed_join (b:=67170) h34_35 h35_36
private theorem h33_36 : Mixed 67158 67181 := mixed_join (b:=67169) h33_34 h34_36
private theorem h30_36 : Mixed 67153 67181 := mixed_join (b:=67158) h30_33 h33_36
private theorem h24_36 : Mixed 67129 67181 := mixed_join (b:=67153) h24_30 h30_36
private theorem h36_37 : Mixed 67181 67182 := r67181
private theorem h37_38 : Mixed 67182 67187 := g67181
private theorem h38_39 : Mixed 67187 67188 := r67187
private theorem h37_39 : Mixed 67182 67188 := mixed_join (b:=67187) h37_38 h38_39
private theorem h36_39 : Mixed 67181 67188 := mixed_join (b:=67182) h36_37 h37_39
private theorem h39_40 : Mixed 67188 67189 := g67187
private theorem h40_41 : Mixed 67189 67190 := r67189
private theorem h41_42 : Mixed 67190 67211 := g67189
private theorem h40_42 : Mixed 67189 67211 := mixed_join (b:=67190) h40_41 h41_42
private theorem h39_42 : Mixed 67188 67211 := mixed_join (b:=67189) h39_40 h40_42
private theorem h36_42 : Mixed 67181 67211 := mixed_join (b:=67188) h36_39 h39_42
private theorem h42_43 : Mixed 67211 67212 := r67211
private theorem h43_44 : Mixed 67212 67213 := g67211
private theorem h44_45 : Mixed 67213 67214 := r67213
private theorem h43_45 : Mixed 67212 67214 := mixed_join (b:=67213) h43_44 h44_45
private theorem h42_45 : Mixed 67211 67214 := mixed_join (b:=67212) h42_43 h43_45
private theorem h45_46 : Mixed 67214 67217 := g67213
private theorem h46_47 : Mixed 67217 67218 := r67217
private theorem h47_48 : Mixed 67218 67219 := g67217
private theorem h46_48 : Mixed 67217 67219 := mixed_join (b:=67218) h46_47 h47_48
private theorem h45_48 : Mixed 67214 67219 := mixed_join (b:=67217) h45_46 h46_48
private theorem h42_48 : Mixed 67211 67219 := mixed_join (b:=67214) h42_45 h45_48
private theorem h36_48 : Mixed 67181 67219 := mixed_join (b:=67211) h36_42 h42_48
private theorem h24_48 : Mixed 67129 67219 := mixed_join (b:=67181) h24_36 h36_48
private theorem h0_48 : Mixed 66977 67219 := mixed_join (b:=67129) h0_24 h24_48
private theorem h48_49 : Mixed 67219 67220 := r67219
private theorem h49_50 : Mixed 67220 67231 := g67219
private theorem h50_51 : Mixed 67231 67232 := r67231
private theorem h49_51 : Mixed 67220 67232 := mixed_join (b:=67231) h49_50 h50_51
private theorem h48_51 : Mixed 67219 67232 := mixed_join (b:=67220) h48_49 h49_51
private theorem h51_52 : Mixed 67232 67247 := g67231
private theorem h52_53 : Mixed 67247 67248 := r67247
private theorem h53_54 : Mixed 67248 67261 := g67247
private theorem h52_54 : Mixed 67247 67261 := mixed_join (b:=67248) h52_53 h53_54
private theorem h51_54 : Mixed 67232 67261 := mixed_join (b:=67247) h51_52 h52_54
private theorem h48_54 : Mixed 67219 67261 := mixed_join (b:=67232) h48_51 h51_54
private theorem h54_55 : Mixed 67261 67262 := r67261
private theorem h55_56 : Mixed 67262 67271 := g67261
private theorem h56_57 : Mixed 67271 67272 := r67271
private theorem h55_57 : Mixed 67262 67272 := mixed_join (b:=67271) h55_56 h56_57
private theorem h54_57 : Mixed 67261 67272 := mixed_join (b:=67262) h54_55 h55_57
private theorem h57_58 : Mixed 67272 67273 := g67271
private theorem h58_59 : Mixed 67273 67274 := r67273
private theorem h59_60 : Mixed 67274 67289 := g67273
private theorem h58_60 : Mixed 67273 67289 := mixed_join (b:=67274) h58_59 h59_60
private theorem h57_60 : Mixed 67272 67289 := mixed_join (b:=67273) h57_58 h58_60
private theorem h54_60 : Mixed 67261 67289 := mixed_join (b:=67272) h54_57 h57_60
private theorem h48_60 : Mixed 67219 67289 := mixed_join (b:=67261) h48_54 h54_60
private theorem h60_61 : Mixed 67289 67290 := r67289
private theorem h61_62 : Mixed 67290 67307 := g67289
private theorem h62_63 : Mixed 67307 67308 := r67307
private theorem h61_63 : Mixed 67290 67308 := mixed_join (b:=67307) h61_62 h62_63
private theorem h60_63 : Mixed 67289 67308 := mixed_join (b:=67290) h60_61 h61_63
private theorem h63_64 : Mixed 67308 67339 := g67307
private theorem h64_65 : Mixed 67339 67340 := r67339
private theorem h65_66 : Mixed 67340 67343 := g67339
private theorem h64_66 : Mixed 67339 67343 := mixed_join (b:=67340) h64_65 h65_66
private theorem h63_66 : Mixed 67308 67343 := mixed_join (b:=67339) h63_64 h64_66
private theorem h60_66 : Mixed 67289 67343 := mixed_join (b:=67308) h60_63 h63_66
private theorem h66_67 : Mixed 67343 67344 := r67343
private theorem h67_68 : Mixed 67344 67349 := g67343
private theorem h68_69 : Mixed 67349 67350 := r67349
private theorem h67_69 : Mixed 67344 67350 := mixed_join (b:=67349) h67_68 h68_69
private theorem h66_69 : Mixed 67343 67350 := mixed_join (b:=67344) h66_67 h67_69
private theorem h69_70 : Mixed 67350 67369 := g67349
private theorem h70_71 : Mixed 67369 67370 := r67369
private theorem h71_72 : Mixed 67370 67391 := g67369
private theorem h70_72 : Mixed 67369 67391 := mixed_join (b:=67370) h70_71 h71_72
private theorem h69_72 : Mixed 67350 67391 := mixed_join (b:=67369) h69_70 h70_72
private theorem h66_72 : Mixed 67343 67391 := mixed_join (b:=67350) h66_69 h69_72
private theorem h60_72 : Mixed 67289 67391 := mixed_join (b:=67343) h60_66 h66_72
private theorem h48_72 : Mixed 67219 67391 := mixed_join (b:=67289) h48_60 h60_72
private theorem h72_73 : Mixed 67391 67392 := r67391
private theorem h73_74 : Mixed 67392 67399 := g67391
private theorem h74_75 : Mixed 67399 67400 := r67399
private theorem h73_75 : Mixed 67392 67400 := mixed_join (b:=67399) h73_74 h74_75
private theorem h72_75 : Mixed 67391 67400 := mixed_join (b:=67392) h72_73 h73_75
private theorem h75_76 : Mixed 67400 67409 := g67399
private theorem h76_77 : Mixed 67409 67410 := r67409
private theorem h77_78 : Mixed 67410 67411 := g67409
private theorem h76_78 : Mixed 67409 67411 := mixed_join (b:=67410) h76_77 h77_78
private theorem h75_78 : Mixed 67400 67411 := mixed_join (b:=67409) h75_76 h76_78
private theorem h72_78 : Mixed 67391 67411 := mixed_join (b:=67400) h72_75 h75_78
private theorem h78_79 : Mixed 67411 67412 := r67411
private theorem h79_80 : Mixed 67412 67421 := g67411
private theorem h80_81 : Mixed 67421 67422 := r67421
private theorem h79_81 : Mixed 67412 67422 := mixed_join (b:=67421) h79_80 h80_81
private theorem h78_81 : Mixed 67411 67422 := mixed_join (b:=67412) h78_79 h79_81
private theorem h81_82 : Mixed 67422 67427 := g67421
private theorem h82_83 : Mixed 67427 67428 := r67427
private theorem h83_84 : Mixed 67428 67429 := g67427
private theorem h82_84 : Mixed 67427 67429 := mixed_join (b:=67428) h82_83 h83_84
private theorem h81_84 : Mixed 67422 67429 := mixed_join (b:=67427) h81_82 h82_84
private theorem h78_84 : Mixed 67411 67429 := mixed_join (b:=67422) h78_81 h81_84
private theorem h72_84 : Mixed 67391 67429 := mixed_join (b:=67411) h72_78 h78_84
private theorem h84_85 : Mixed 67429 67430 := r67429
private theorem h85_86 : Mixed 67430 67433 := g67429
private theorem h86_87 : Mixed 67433 67434 := r67433
private theorem h85_87 : Mixed 67430 67434 := mixed_join (b:=67433) h85_86 h86_87
private theorem h84_87 : Mixed 67429 67434 := mixed_join (b:=67430) h84_85 h85_87
private theorem h87_88 : Mixed 67434 67447 := g67433
private theorem h88_89 : Mixed 67447 67448 := r67447
private theorem h89_90 : Mixed 67448 67453 := g67447
private theorem h88_90 : Mixed 67447 67453 := mixed_join (b:=67448) h88_89 h89_90
private theorem h87_90 : Mixed 67434 67453 := mixed_join (b:=67447) h87_88 h88_90
private theorem h84_90 : Mixed 67429 67453 := mixed_join (b:=67434) h84_87 h87_90
private theorem h90_91 : Mixed 67453 67454 := r67453
private theorem h91_92 : Mixed 67454 67477 := g67453
private theorem h92_93 : Mixed 67477 67478 := r67477
private theorem h91_93 : Mixed 67454 67478 := mixed_join (b:=67477) h91_92 h92_93
private theorem h90_93 : Mixed 67453 67478 := mixed_join (b:=67454) h90_91 h91_93
private theorem h93_94 : Mixed 67478 67481 := g67477
private theorem h94_95 : Mixed 67481 67482 := r67481
private theorem h95_96 : Mixed 67482 67489 := g67481
private theorem h94_96 : Mixed 67481 67489 := mixed_join (b:=67482) h94_95 h95_96
private theorem h93_96 : Mixed 67478 67489 := mixed_join (b:=67481) h93_94 h94_96
private theorem h90_96 : Mixed 67453 67489 := mixed_join (b:=67478) h90_93 h93_96
private theorem h84_96 : Mixed 67429 67489 := mixed_join (b:=67453) h84_90 h90_96
private theorem h72_96 : Mixed 67391 67489 := mixed_join (b:=67429) h72_84 h84_96
private theorem h48_96 : Mixed 67219 67489 := mixed_join (b:=67391) h48_72 h72_96
private theorem h0_96 : Mixed 66977 67489 := mixed_join (b:=67219) h0_48 h48_96
public theorem rows : Mixed 66977 67489 := h0_96
end ButheNumeric.Rect.RectGroup141
