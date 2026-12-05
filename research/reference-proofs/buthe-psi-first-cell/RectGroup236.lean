module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup236
private theorem s119033x0_1 : Sum (candidate 119033) 1 120 6 := checked (by decide +kernel)
private theorem p119033x0_1 : Sum (page 119033) 0 32 7744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119033x1_2 : Sum (page 119033) 32 32 (-6245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119033x2_3 : Sum (page 119033) 64 4 9536 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119033x1_3 : Sum (page 119033) 32 36 3291 := join (a:=32) (n:=32) (m:=4) (z:=(-6245)) (w:=9536) p119033x1_2 p119033x2_3
private theorem p119033x0_3 : Sum (page 119033) 0 68 11035 := join (a:=0) (n:=32) (m:=36) (z:=7744) (w:=3291) p119033x0_1 p119033x1_3
private theorem r119033 : Mixed 119033 119034 := rect_one (certify (K:=120) (blocks:=68) (s:=6) (t:=11035) (by decide +kernel) s119033x0_1 p119033x0_3 (by decide +kernel))
private theorem g119033 : Mixed 119034 119039 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s119039x0_1 : Sum (candidate 119039) 1 120 24 := checked (by decide +kernel)
private theorem p119039x0_1 : Sum (page 119039) 0 32 7728 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119039x1_2 : Sum (page 119039) 32 32 (-6245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119039x2_3 : Sum (page 119039) 64 4 9534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119039x1_3 : Sum (page 119039) 32 36 3289 := join (a:=32) (n:=32) (m:=4) (z:=(-6245)) (w:=9534) p119039x1_2 p119039x2_3
private theorem p119039x0_3 : Sum (page 119039) 0 68 11017 := join (a:=0) (n:=32) (m:=36) (z:=7728) (w:=3289) p119039x0_1 p119039x1_3
private theorem r119039 : Mixed 119039 119040 := rect_one (certify (K:=120) (blocks:=68) (s:=24) (t:=11017) (by decide +kernel) s119039x0_1 p119039x0_3 (by decide +kernel))
private theorem g119039 : Mixed 119040 119047 := from_sparse (skip_interval (n:=7) (w:=0x80a040d8081b00) (by decide +kernel))
private theorem s119047x0_1 : Sum (candidate 119047) 1 120 0 := checked (by decide +kernel)
private theorem p119047x0_1 : Sum (page 119047) 0 32 7726 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119047x1_2 : Sum (page 119047) 32 32 (-6220) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119047x2_3 : Sum (page 119047) 64 4 9535 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119047x1_3 : Sum (page 119047) 32 36 3315 := join (a:=32) (n:=32) (m:=4) (z:=(-6220)) (w:=9535) p119047x1_2 p119047x2_3
private theorem p119047x0_3 : Sum (page 119047) 0 68 11041 := join (a:=0) (n:=32) (m:=36) (z:=7726) (w:=3315) p119047x0_1 p119047x1_3
private theorem r119047 : Mixed 119047 119048 := rect_one (certify (K:=120) (blocks:=68) (s:=0) (t:=11041) (by decide +kernel) s119047x0_1 p119047x0_3 (by decide +kernel))
private theorem g119047 : Mixed 119048 119057 := from_sparse (skip_interval (n:=9) (w:=0x10018081604088080608) (by decide +kernel))
private theorem s119057x0_1 : Sum (candidate 119057) 1 120 7 := checked (by decide +kernel)
private theorem p119057x0_1 : Sum (page 119057) 0 32 7707 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119057x1_2 : Sum (page 119057) 32 32 (-6205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119057x2_3 : Sum (page 119057) 64 4 9532 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119057x1_3 : Sum (page 119057) 32 36 3327 := join (a:=32) (n:=32) (m:=4) (z:=(-6205)) (w:=9532) p119057x1_2 p119057x2_3
private theorem p119057x0_3 : Sum (page 119057) 0 68 11034 := join (a:=0) (n:=32) (m:=36) (z:=7707) (w:=3327) p119057x0_1 p119057x1_3
private theorem r119057 : Mixed 119057 119058 := rect_one (certify (K:=120) (blocks:=68) (s:=7) (t:=11034) (by decide +kernel) s119057x0_1 p119057x0_3 (by decide +kernel))
private theorem g119057 : Mixed 119058 119069 := from_sparse (skip_interval (n:=11) (w:=0x100602028200e02048108602) (by decide +kernel))
private theorem s119069x0_1 : Sum (candidate 119069) 1 120 (-3) := checked (by decide +kernel)
private theorem p119069x0_1 : Sum (page 119069) 0 32 7715 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119069x1_2 : Sum (page 119069) 32 32 (-6201) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119069x2_3 : Sum (page 119069) 64 4 9530 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119069x1_3 : Sum (page 119069) 32 36 3329 := join (a:=32) (n:=32) (m:=4) (z:=(-6201)) (w:=9530) p119069x1_2 p119069x2_3
private theorem p119069x0_3 : Sum (page 119069) 0 68 11044 := join (a:=0) (n:=32) (m:=36) (z:=7715) (w:=3329) p119069x0_1 p119069x1_3
private theorem r119069 : Mixed 119069 119070 := rect_one (certify (K:=120) (blocks:=68) (s:=(-3)) (t:=11044) (by decide +kernel) s119069x0_1 p119069x0_3 (by decide +kernel))
private theorem g119069 : Mixed 119070 119083 := from_sparse (skip_interval (n:=13) (w:=0x2608201202038103202018802e02) (by decide +kernel))
private theorem s119083x0_1 : Sum (candidate 119083) 1 120 (-18) := checked (by decide +kernel)
private theorem p119083x0_1 : Sum (page 119083) 0 32 7718 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119083x1_2 : Sum (page 119083) 32 32 (-6194) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119083x2_3 : Sum (page 119083) 64 4 9535 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119083x1_3 : Sum (page 119083) 32 36 3341 := join (a:=32) (n:=32) (m:=4) (z:=(-6194)) (w:=9535) p119083x1_2 p119083x2_3
private theorem p119083x0_3 : Sum (page 119083) 0 68 11059 := join (a:=0) (n:=32) (m:=36) (z:=7718) (w:=3341) p119083x0_1 p119083x1_3
private theorem r119083 : Mixed 119083 119084 := rect_one (certify (K:=120) (blocks:=68) (s:=(-18)) (t:=11059) (by decide +kernel) s119083x0_1 p119083x0_3 (by decide +kernel))
private theorem g119083 : Mixed 119084 119087 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s119087x0_1 : Sum (candidate 119087) 1 120 (-7) := checked (by decide +kernel)
private theorem p119087x0_1 : Sum (page 119087) 0 32 7717 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119087x1_2 : Sum (page 119087) 32 32 (-6203) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119087x2_3 : Sum (page 119087) 64 4 9534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119087x1_3 : Sum (page 119087) 32 36 3331 := join (a:=32) (n:=32) (m:=4) (z:=(-6203)) (w:=9534) p119087x1_2 p119087x2_3
private theorem p119087x0_3 : Sum (page 119087) 0 68 11048 := join (a:=0) (n:=32) (m:=36) (z:=7717) (w:=3331) p119087x0_1 p119087x1_3
private theorem r119087 : Mixed 119087 119088 := rect_one (certify (K:=120) (blocks:=68) (s:=(-7)) (t:=11048) (by decide +kernel) s119087x0_1 p119087x0_3 (by decide +kernel))
private theorem g119087 : Mixed 119088 119089 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s119089x0_1 : Sum (candidate 119089) 1 120 10 := checked (by decide +kernel)
private theorem p119089x0_1 : Sum (page 119089) 0 32 7710 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119089x1_2 : Sum (page 119089) 32 32 (-6212) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119089x2_3 : Sum (page 119089) 64 4 9533 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119089x1_3 : Sum (page 119089) 32 36 3321 := join (a:=32) (n:=32) (m:=4) (z:=(-6212)) (w:=9533) p119089x1_2 p119089x2_3
private theorem p119089x0_3 : Sum (page 119089) 0 68 11031 := join (a:=0) (n:=32) (m:=36) (z:=7710) (w:=3321) p119089x0_1 p119089x1_3
private theorem r119089 : Mixed 119089 119090 := rect_one (certify (K:=120) (blocks:=68) (s:=10) (t:=11031) (by decide +kernel) s119089x0_1 p119089x0_3 (by decide +kernel))
private theorem g119089 : Mixed 119090 119099 := from_sparse (skip_interval (n:=9) (w:=0x20d8200a02068100602) (by decide +kernel))
private theorem s119099x0_1 : Sum (candidate 119099) 1 120 3 := checked (by decide +kernel)
private theorem p119099x0_1 : Sum (page 119099) 0 32 7709 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119099x1_2 : Sum (page 119099) 32 32 (-6193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119099x2_3 : Sum (page 119099) 64 4 9522 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119099x1_3 : Sum (page 119099) 32 36 3329 := join (a:=32) (n:=32) (m:=4) (z:=(-6193)) (w:=9522) p119099x1_2 p119099x2_3
private theorem p119099x0_3 : Sum (page 119099) 0 68 11038 := join (a:=0) (n:=32) (m:=36) (z:=7709) (w:=3329) p119099x0_1 p119099x1_3
private theorem r119099 : Mixed 119099 119100 := rect_one (certify (K:=120) (blocks:=68) (s:=3) (t:=11038) (by decide +kernel) s119099x0_1 p119099x0_3 (by decide +kernel))
private theorem g119099 : Mixed 119100 119101 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s119101x0_1 : Sum (candidate 119101) 1 120 (-1) := checked (by decide +kernel)
private theorem p119101x0_1 : Sum (page 119101) 0 32 7714 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119101x1_2 : Sum (page 119101) 32 32 (-6193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119101x2_3 : Sum (page 119101) 64 4 9521 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119101x1_3 : Sum (page 119101) 32 36 3328 := join (a:=32) (n:=32) (m:=4) (z:=(-6193)) (w:=9521) p119101x1_2 p119101x2_3
private theorem p119101x0_3 : Sum (page 119101) 0 68 11042 := join (a:=0) (n:=32) (m:=36) (z:=7714) (w:=3328) p119101x0_1 p119101x1_3
private theorem r119101 : Mixed 119101 119102 := rect_one (certify (K:=120) (blocks:=68) (s:=(-1)) (t:=11042) (by decide +kernel) s119101x0_1 p119101x0_3 (by decide +kernel))
private theorem g119101 : Mixed 119102 119107 := from_sparse (skip_interval (n:=5) (w:=0x2029000602) (by decide +kernel))
private theorem s119107x0_1 : Sum (candidate 119107) 1 120 (-9) := checked (by decide +kernel)
private theorem p119107x0_1 : Sum (page 119107) 0 32 7706 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119107x1_2 : Sum (page 119107) 32 32 (-6184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119107x2_3 : Sum (page 119107) 64 4 9528 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119107x1_3 : Sum (page 119107) 32 36 3344 := join (a:=32) (n:=32) (m:=4) (z:=(-6184)) (w:=9528) p119107x1_2 p119107x2_3
private theorem p119107x0_3 : Sum (page 119107) 0 68 11050 := join (a:=0) (n:=32) (m:=36) (z:=7706) (w:=3344) p119107x0_1 p119107x1_3
private theorem r119107 : Mixed 119107 119108 := rect_one (certify (K:=120) (blocks:=68) (s:=(-9)) (t:=11050) (by decide +kernel) s119107x0_1 p119107x0_3 (by decide +kernel))
private theorem g119107 : Mixed 119108 119129 := from_sparse (skip_interval (n:=21) (w:=0x801808fa04458080610188082e040480a6e08098080604) (by decide +kernel))
private theorem s119129x0_1 : Sum (candidate 119129) 1 120 0 := checked (by decide +kernel)
private theorem p119129x0_1 : Sum (page 119129) 0 32 7714 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119129x1_2 : Sum (page 119129) 32 32 (-6184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119129x2_3 : Sum (page 119129) 64 4 9511 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119129x1_3 : Sum (page 119129) 32 36 3327 := join (a:=32) (n:=32) (m:=4) (z:=(-6184)) (w:=9511) p119129x1_2 p119129x2_3
private theorem p119129x0_3 : Sum (page 119129) 0 68 11041 := join (a:=0) (n:=32) (m:=36) (z:=7714) (w:=3327) p119129x0_1 p119129x1_3
private theorem r119129 : Mixed 119129 119130 := rect_one (certify (K:=120) (blocks:=68) (s:=0) (t:=11041) (by decide +kernel) s119129x0_1 p119129x0_3 (by decide +kernel))
private theorem g119129 : Mixed 119130 119131 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s119131x0_1 : Sum (candidate 119131) 1 120 11 := checked (by decide +kernel)
private theorem p119131x0_1 : Sum (page 119131) 0 32 7699 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119131x1_2 : Sum (page 119131) 32 32 (-6178) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119131x2_3 : Sum (page 119131) 64 4 9509 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119131x1_3 : Sum (page 119131) 32 36 3331 := join (a:=32) (n:=32) (m:=4) (z:=(-6178)) (w:=9509) p119131x1_2 p119131x2_3
private theorem p119131x0_3 : Sum (page 119131) 0 68 11030 := join (a:=0) (n:=32) (m:=36) (z:=7699) (w:=3331) p119131x0_1 p119131x1_3
private theorem r119131 : Mixed 119131 119132 := rect_one (certify (K:=120) (blocks:=68) (s:=11) (t:=11030) (by decide +kernel) s119131x0_1 p119131x0_3 (by decide +kernel))
private theorem g119131 : Mixed 119132 119159 := from_sparse (skip_interval (n:=27) (w:=0x806040280822102880826040380806088d808160401808da20028081204) (by decide +kernel))
private theorem s119159x0_1 : Sum (candidate 119159) 1 120 0 := checked (by decide +kernel)
private theorem p119159x0_1 : Sum (page 119159) 0 32 7682 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119159x1_2 : Sum (page 119159) 32 32 (-6140) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119159x2_3 : Sum (page 119159) 64 4 9499 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119159x1_3 : Sum (page 119159) 32 36 3359 := join (a:=32) (n:=32) (m:=4) (z:=(-6140)) (w:=9499) p119159x1_2 p119159x2_3
private theorem p119159x0_3 : Sum (page 119159) 0 68 11041 := join (a:=0) (n:=32) (m:=36) (z:=7682) (w:=3359) p119159x0_1 p119159x1_3
private theorem r119159 : Mixed 119159 119160 := rect_one (certify (K:=120) (blocks:=68) (s:=0) (t:=11041) (by decide +kernel) s119159x0_1 p119159x0_3 (by decide +kernel))
private theorem g119159 : Mixed 119160 119173 := from_sparse (skip_interval (n:=13) (w:=0x4068081280868080a04018080e08) (by decide +kernel))
private theorem s119173x0_1 : Sum (candidate 119173) 1 120 25 := checked (by decide +kernel)
private theorem p119173x0_1 : Sum (page 119173) 0 32 7676 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119173x1_2 : Sum (page 119173) 32 32 (-6153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119173x2_3 : Sum (page 119173) 64 4 9493 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119173x1_3 : Sum (page 119173) 32 36 3340 := join (a:=32) (n:=32) (m:=4) (z:=(-6153)) (w:=9493) p119173x1_2 p119173x2_3
private theorem p119173x0_3 : Sum (page 119173) 0 68 11016 := join (a:=0) (n:=32) (m:=36) (z:=7676) (w:=3340) p119173x0_1 p119173x1_3
private theorem r119173 : Mixed 119173 119174 := rect_one (certify (K:=120) (blocks:=68) (s:=25) (t:=11016) (by decide +kernel) s119173x0_1 p119173x0_3 (by decide +kernel))
private theorem g119173 : Mixed 119174 119179 := from_sparse (skip_interval (n:=5) (w:=0x2128200602) (by decide +kernel))
private theorem s119179x0_1 : Sum (candidate 119179) 1 120 37 := checked (by decide +kernel)
private theorem p119179x0_1 : Sum (page 119179) 0 32 7689 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119179x1_2 : Sum (page 119179) 32 32 (-6179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119179x2_3 : Sum (page 119179) 64 4 9494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119179x1_3 : Sum (page 119179) 32 36 3315 := join (a:=32) (n:=32) (m:=4) (z:=(-6179)) (w:=9494) p119179x1_2 p119179x2_3
private theorem p119179x0_3 : Sum (page 119179) 0 68 11004 := join (a:=0) (n:=32) (m:=36) (z:=7689) (w:=3315) p119179x0_1 p119179x1_3
private theorem r119179 : Mixed 119179 119180 := rect_one (certify (K:=120) (blocks:=68) (s:=37) (t:=11004) (by decide +kernel) s119179x0_1 p119179x0_3 (by decide +kernel))
private theorem g119179 : Mixed 119180 119183 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s119183x0_1 : Sum (candidate 119183) 1 120 42 := checked (by decide +kernel)
private theorem p119183x0_1 : Sum (page 119183) 0 32 7687 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119183x1_2 : Sum (page 119183) 32 32 (-6182) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119183x2_3 : Sum (page 119183) 64 4 9494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119183x1_3 : Sum (page 119183) 32 36 3312 := join (a:=32) (n:=32) (m:=4) (z:=(-6182)) (w:=9494) p119183x1_2 p119183x2_3
private theorem p119183x0_3 : Sum (page 119183) 0 68 10999 := join (a:=0) (n:=32) (m:=36) (z:=7687) (w:=3312) p119183x0_1 p119183x1_3
private theorem r119183 : Mixed 119183 119184 := rect_one (certify (K:=120) (blocks:=68) (s:=42) (t:=10999) (by decide +kernel) s119183x0_1 p119183x0_3 (by decide +kernel))
private theorem g119183 : Mixed 119184 119191 := from_sparse (skip_interval (n:=7) (w:=0x80e04048080a10) (by decide +kernel))
private theorem s119191x0_1 : Sum (candidate 119191) 1 120 38 := checked (by decide +kernel)
private theorem p119191x0_1 : Sum (page 119191) 0 32 7696 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119191x1_2 : Sum (page 119191) 32 32 (-6198) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119191x2_3 : Sum (page 119191) 64 4 9505 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119191x1_3 : Sum (page 119191) 32 36 3307 := join (a:=32) (n:=32) (m:=4) (z:=(-6198)) (w:=9505) p119191x1_2 p119191x2_3
private theorem p119191x0_3 : Sum (page 119191) 0 68 11003 := join (a:=0) (n:=32) (m:=36) (z:=7696) (w:=3307) p119191x0_1 p119191x1_3
private theorem r119191 : Mixed 119191 119192 := rect_one (certify (K:=120) (blocks:=68) (s:=38) (t:=11003) (by decide +kernel) s119191x0_1 p119191x0_3 (by decide +kernel))
private theorem g119191 : Mixed 119192 119227 := from_sparse (skip_interval (n:=35) (w:=0x832080480822040e808061002808c204018082e08058083604038098e20018081a04028080608) (by decide +kernel))
private theorem s119227x0_1 : Sum (candidate 119227) 1 120 (-18) := checked (by decide +kernel)
private theorem p119227x0_1 : Sum (page 119227) 0 32 7723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119227x1_2 : Sum (page 119227) 32 32 (-6158) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119227x2_3 : Sum (page 119227) 64 4 9494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119227x1_3 : Sum (page 119227) 32 36 3336 := join (a:=32) (n:=32) (m:=4) (z:=(-6158)) (w:=9494) p119227x1_2 p119227x2_3
private theorem p119227x0_3 : Sum (page 119227) 0 68 11059 := join (a:=0) (n:=32) (m:=36) (z:=7723) (w:=3336) p119227x0_1 p119227x1_3
private theorem r119227 : Mixed 119227 119228 := rect_one (certify (K:=120) (blocks:=68) (s:=(-18)) (t:=11059) (by decide +kernel) s119227x0_1 p119227x0_3 (by decide +kernel))
private theorem g119227 : Mixed 119228 119233 := from_sparse (skip_interval (n:=5) (w:=0x40038080604) (by decide +kernel))
private theorem s119233x0_1 : Sum (candidate 119233) 1 120 3 := checked (by decide +kernel)
private theorem p119233x0_1 : Sum (page 119233) 0 32 7746 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119233x1_2 : Sum (page 119233) 32 32 (-6202) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119233x2_3 : Sum (page 119233) 64 4 9494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119233x1_3 : Sum (page 119233) 32 36 3292 := join (a:=32) (n:=32) (m:=4) (z:=(-6202)) (w:=9494) p119233x1_2 p119233x2_3
private theorem p119233x0_3 : Sum (page 119233) 0 68 11038 := join (a:=0) (n:=32) (m:=36) (z:=7746) (w:=3292) p119233x0_1 p119233x1_3
private theorem r119233 : Mixed 119233 119234 := rect_one (certify (K:=120) (blocks:=68) (s:=3) (t:=11038) (by decide +kernel) s119233x0_1 p119233x0_3 (by decide +kernel))
private theorem g119233 : Mixed 119234 119237 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s119237x0_1 : Sum (candidate 119237) 1 120 (-12) := checked (by decide +kernel)
private theorem p119237x0_1 : Sum (page 119237) 0 32 7747 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119237x1_2 : Sum (page 119237) 32 32 (-6194) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119237x2_3 : Sum (page 119237) 64 4 9500 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119237x1_3 : Sum (page 119237) 32 36 3306 := join (a:=32) (n:=32) (m:=4) (z:=(-6194)) (w:=9500) p119237x1_2 p119237x2_3
private theorem p119237x0_3 : Sum (page 119237) 0 68 11053 := join (a:=0) (n:=32) (m:=36) (z:=7747) (w:=3306) p119237x0_1 p119237x1_3
private theorem r119237 : Mixed 119237 119238 := rect_one (certify (K:=120) (blocks:=68) (s:=(-12)) (t:=11053) (by decide +kernel) s119237x0_1 p119237x0_3 (by decide +kernel))
private theorem g119237 : Mixed 119238 119243 := from_sparse (skip_interval (n:=5) (w:=0x2048205602) (by decide +kernel))
private theorem s119243x0_1 : Sum (candidate 119243) 1 120 (-16) := checked (by decide +kernel)
private theorem p119243x0_1 : Sum (page 119243) 0 32 7753 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119243x1_2 : Sum (page 119243) 32 32 (-6196) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119243x2_3 : Sum (page 119243) 64 4 9500 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119243x1_3 : Sum (page 119243) 32 36 3304 := join (a:=32) (n:=32) (m:=4) (z:=(-6196)) (w:=9500) p119243x1_2 p119243x2_3
private theorem p119243x0_3 : Sum (page 119243) 0 68 11057 := join (a:=0) (n:=32) (m:=36) (z:=7753) (w:=3304) p119243x0_1 p119243x1_3
private theorem r119243 : Mixed 119243 119244 := rect_one (certify (K:=120) (blocks:=68) (s:=(-16)) (t:=11057) (by decide +kernel) s119243x0_1 p119243x0_3 (by decide +kernel))
private theorem g119243 : Mixed 119244 119267 := from_sparse (skip_interval (n:=23) (w:=0x8062009809de040d8083e08028080604058081a10018080a04) (by decide +kernel))
private theorem s119267x0_1 : Sum (candidate 119267) 1 120 (-23) := checked (by decide +kernel)
private theorem p119267x0_1 : Sum (page 119267) 0 32 7744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119267x1_2 : Sum (page 119267) 32 32 (-6182) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119267x2_3 : Sum (page 119267) 64 4 9502 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119267x1_3 : Sum (page 119267) 32 36 3320 := join (a:=32) (n:=32) (m:=4) (z:=(-6182)) (w:=9502) p119267x1_2 p119267x2_3
private theorem p119267x0_3 : Sum (page 119267) 0 68 11064 := join (a:=0) (n:=32) (m:=36) (z:=7744) (w:=3320) p119267x0_1 p119267x1_3
private theorem r119267 : Mixed 119267 119268 := rect_one (certify (K:=120) (blocks:=68) (s:=(-23)) (t:=11064) (by decide +kernel) s119267x0_1 p119267x0_3 (by decide +kernel))
private theorem g119267 : Mixed 119268 119291 := from_sparse (skip_interval (n:=23) (w:=0x80608038080a0401808ca105a80812040c8080e08018085204) (by decide +kernel))
private theorem s119291x0_1 : Sum (candidate 119291) 1 120 46 := checked (by decide +kernel)
private theorem p119291x0_1 : Sum (page 119291) 0 32 7725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119291x1_2 : Sum (page 119291) 32 32 (-6223) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119291x2_3 : Sum (page 119291) 64 4 9493 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119291x1_3 : Sum (page 119291) 32 36 3270 := join (a:=32) (n:=32) (m:=4) (z:=(-6223)) (w:=9493) p119291x1_2 p119291x2_3
private theorem p119291x0_3 : Sum (page 119291) 0 68 10995 := join (a:=0) (n:=32) (m:=36) (z:=7725) (w:=3270) p119291x0_1 p119291x1_3
private theorem r119291 : Mixed 119291 119292 := rect_one (certify (K:=120) (blocks:=68) (s:=46) (t:=10995) (by decide +kernel) s119291x0_1 p119291x0_3 (by decide +kernel))
private theorem g119291 : Mixed 119292 119293 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s119293x0_1 : Sum (candidate 119293) 1 120 39 := checked (by decide +kernel)
private theorem p119293x0_1 : Sum (page 119293) 0 32 7723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119293x1_2 : Sum (page 119293) 32 32 (-6218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119293x2_3 : Sum (page 119293) 64 4 9497 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119293x1_3 : Sum (page 119293) 32 36 3279 := join (a:=32) (n:=32) (m:=4) (z:=(-6218)) (w:=9497) p119293x1_2 p119293x2_3
private theorem p119293x0_3 : Sum (page 119293) 0 68 11002 := join (a:=0) (n:=32) (m:=36) (z:=7723) (w:=3279) p119293x0_1 p119293x1_3
private theorem r119293 : Mixed 119293 119294 := rect_one (certify (K:=120) (blocks:=68) (s:=39) (t:=11002) (by decide +kernel) s119293x0_1 p119293x0_3 (by decide +kernel))
private theorem g119293 : Mixed 119294 119297 := from_sparse (skip_interval (n:=3) (w:=0x3a41202) (by decide +kernel))
private theorem s119297x0_1 : Sum (candidate 119297) 1 120 46 := checked (by decide +kernel)
private theorem p119297x0_1 : Sum (page 119297) 0 32 7711 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119297x1_2 : Sum (page 119297) 32 32 (-6216) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119297x2_3 : Sum (page 119297) 64 4 9500 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119297x1_3 : Sum (page 119297) 32 36 3284 := join (a:=32) (n:=32) (m:=4) (z:=(-6216)) (w:=9500) p119297x1_2 p119297x2_3
private theorem p119297x0_3 : Sum (page 119297) 0 68 10995 := join (a:=0) (n:=32) (m:=36) (z:=7711) (w:=3284) p119297x0_1 p119297x1_3
private theorem r119297 : Mixed 119297 119298 := rect_one (certify (K:=120) (blocks:=68) (s:=46) (t:=10995) (by decide +kernel) s119297x0_1 p119297x0_3 (by decide +kernel))
private theorem g119297 : Mixed 119298 119299 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s119299x0_1 : Sum (candidate 119299) 1 120 42 := checked (by decide +kernel)
private theorem p119299x0_1 : Sum (page 119299) 0 32 7717 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119299x1_2 : Sum (page 119299) 32 32 (-6216) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119299x2_3 : Sum (page 119299) 64 4 9498 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119299x1_3 : Sum (page 119299) 32 36 3282 := join (a:=32) (n:=32) (m:=4) (z:=(-6216)) (w:=9498) p119299x1_2 p119299x2_3
private theorem p119299x0_3 : Sum (page 119299) 0 68 10999 := join (a:=0) (n:=32) (m:=36) (z:=7717) (w:=3282) p119299x0_1 p119299x1_3
private theorem r119299 : Mixed 119299 119300 := rect_one (certify (K:=120) (blocks:=68) (s:=42) (t:=10999) (by decide +kernel) s119299x0_1 p119299x0_3 (by decide +kernel))
private theorem g119299 : Mixed 119300 119311 := from_sparse (skip_interval (n:=11) (w:=0x9ca04018080a081a8080604) (by decide +kernel))
private theorem s119311x0_1 : Sum (candidate 119311) 1 120 49 := checked (by decide +kernel)
private theorem p119311x0_1 : Sum (page 119311) 0 32 7738 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119311x1_2 : Sum (page 119311) 32 32 (-6236) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119311x2_3 : Sum (page 119311) 64 4 9490 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119311x1_3 : Sum (page 119311) 32 36 3254 := join (a:=32) (n:=32) (m:=4) (z:=(-6236)) (w:=9490) p119311x1_2 p119311x2_3
private theorem p119311x0_3 : Sum (page 119311) 0 68 10992 := join (a:=0) (n:=32) (m:=36) (z:=7738) (w:=3254) p119311x0_1 p119311x1_3
private theorem r119311 : Mixed 119311 119312 := rect_one (certify (K:=120) (blocks:=68) (s:=49) (t:=10992) (by decide +kernel) s119311x0_1 p119311x0_3 (by decide +kernel))
private theorem g119311 : Mixed 119312 119321 := from_sparse (skip_interval (n:=9) (w:=0x801808160402809e610) (by decide +kernel))
private theorem s119321x0_1 : Sum (candidate 119321) 1 120 37 := checked (by decide +kernel)
private theorem p119321x0_1 : Sum (page 119321) 0 32 7764 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119321x1_2 : Sum (page 119321) 32 32 (-6257) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119321x2_3 : Sum (page 119321) 64 4 9497 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119321x1_3 : Sum (page 119321) 32 36 3240 := join (a:=32) (n:=32) (m:=4) (z:=(-6257)) (w:=9497) p119321x1_2 p119321x2_3
private theorem p119321x0_3 : Sum (page 119321) 0 68 11004 := join (a:=0) (n:=32) (m:=36) (z:=7764) (w:=3240) p119321x0_1 p119321x1_3
private theorem r119321 : Mixed 119321 119322 := rect_one (certify (K:=120) (blocks:=68) (s:=37) (t:=11004) (by decide +kernel) s119321x0_1 p119321x0_3 (by decide +kernel))
private theorem g119321 : Mixed 119322 119359 := from_sparse (skip_interval (n:=37) (w:=0x2038100602068208e02048102e02028400602418101602018200a02178101202038801a02018102202) (by decide +kernel))
private theorem s119359x0_1 : Sum (candidate 119359) 1 120 107 := checked (by decide +kernel)
private theorem p119359x0_1 : Sum (page 119359) 0 32 7735 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119359x1_2 : Sum (page 119359) 32 32 (-6303) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119359x2_3 : Sum (page 119359) 64 4 9502 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119359x1_3 : Sum (page 119359) 32 36 3199 := join (a:=32) (n:=32) (m:=4) (z:=(-6303)) (w:=9502) p119359x1_2 p119359x2_3
private theorem p119359x0_3 : Sum (page 119359) 0 68 10934 := join (a:=0) (n:=32) (m:=36) (z:=7735) (w:=3199) p119359x0_1 p119359x1_3
private theorem r119359 : Mixed 119359 119360 := rect_one (certify (K:=120) (blocks:=68) (s:=107) (t:=10934) (by decide +kernel) s119359x0_1 p119359x0_3 (by decide +kernel))
private theorem g119359 : Mixed 119360 119363 := from_sparse (skip_interval (n:=3) (w:=0x80640) (by decide +kernel))
private theorem s119363x0_1 : Sum (candidate 119363) 1 120 125 := checked (by decide +kernel)
private theorem p119363x0_1 : Sum (page 119363) 0 32 7723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119363x1_2 : Sum (page 119363) 32 32 (-6309) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119363x2_3 : Sum (page 119363) 64 4 9502 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119363x1_3 : Sum (page 119363) 32 36 3193 := join (a:=32) (n:=32) (m:=4) (z:=(-6309)) (w:=9502) p119363x1_2 p119363x2_3
private theorem p119363x0_3 : Sum (page 119363) 0 68 10916 := join (a:=0) (n:=32) (m:=36) (z:=7723) (w:=3193) p119363x0_1 p119363x1_3
private theorem r119363 : Mixed 119363 119364 := rect_one (certify (K:=120) (blocks:=68) (s:=125) (t:=10916) (by decide +kernel) s119363x0_1 p119363x0_3 (by decide +kernel))
private theorem g119363 : Mixed 119364 119389 := from_sparse (skip_interval (n:=25) (w:=0x48a8081208058083e040180826105f8080604038089e080d8080a04) (by decide +kernel))
private theorem s119389x0_1 : Sum (candidate 119389) 1 120 178 := checked (by decide +kernel)
private theorem p119389x0_1 : Sum (page 119389) 0 32 7693 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119389x1_2 : Sum (page 119389) 32 32 (-6343) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119389x2_3 : Sum (page 119389) 64 4 9513 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119389x1_3 : Sum (page 119389) 32 36 3170 := join (a:=32) (n:=32) (m:=4) (z:=(-6343)) (w:=9513) p119389x1_2 p119389x2_3
private theorem p119389x0_3 : Sum (page 119389) 0 68 10863 := join (a:=0) (n:=32) (m:=36) (z:=7693) (w:=3170) p119389x0_1 p119389x1_3
private theorem r119389 : Mixed 119389 119390 := rect_one (certify (K:=120) (blocks:=68) (s:=178) (t:=10863) (by decide +kernel) s119389x0_1 p119389x0_3 (by decide +kernel))
private theorem g119389 : Mixed 119390 119417 := from_sparse (skip_interval (n:=27) (w:=0x20060218810560201840c202028101202458200e02018100a020b8800602) (by decide +kernel))
private theorem s119417x0_1 : Sum (candidate 119417) 1 120 221 := checked (by decide +kernel)
private theorem p119417x0_1 : Sum (page 119417) 0 32 7656 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119417x1_2 : Sum (page 119417) 32 32 (-6331) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119417x2_3 : Sum (page 119417) 64 4 9495 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119417x1_3 : Sum (page 119417) 32 36 3164 := join (a:=32) (n:=32) (m:=4) (z:=(-6331)) (w:=9495) p119417x1_2 p119417x2_3
private theorem p119417x0_3 : Sum (page 119417) 0 68 10820 := join (a:=0) (n:=32) (m:=36) (z:=7656) (w:=3164) p119417x0_1 p119417x1_3
private theorem r119417 : Mixed 119417 119418 := rect_one (certify (K:=120) (blocks:=68) (s:=221) (t:=10820) (by decide +kernel) s119417x0_1 p119417x0_3 (by decide +kernel))
private theorem g119417 : Mixed 119418 119419 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s119419x0_1 : Sum (candidate 119419) 1 120 223 := checked (by decide +kernel)
private theorem p119419x0_1 : Sum (page 119419) 0 32 7639 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119419x1_2 : Sum (page 119419) 32 32 (-6316) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119419x2_3 : Sum (page 119419) 64 4 9495 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119419x1_3 : Sum (page 119419) 32 36 3179 := join (a:=32) (n:=32) (m:=4) (z:=(-6316)) (w:=9495) p119419x1_2 p119419x2_3
private theorem p119419x0_3 : Sum (page 119419) 0 68 10818 := join (a:=0) (n:=32) (m:=36) (z:=7639) (w:=3179) p119419x0_1 p119419x1_3
private theorem r119419 : Mixed 119419 119420 := rect_one (certify (K:=120) (blocks:=68) (s:=223) (t:=10818) (by decide +kernel) s119419x0_1 p119419x0_3 (by decide +kernel))
private theorem g119419 : Mixed 119420 119429 := from_sparse (skip_interval (n:=9) (w:=0x4018083280998083604) (by decide +kernel))
private theorem s119429x0_1 : Sum (candidate 119429) 1 120 235 := checked (by decide +kernel)
private theorem p119429x0_1 : Sum (page 119429) 0 32 7663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119429x1_2 : Sum (page 119429) 32 32 (-6346) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119429x2_3 : Sum (page 119429) 64 4 9489 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119429x1_3 : Sum (page 119429) 32 36 3143 := join (a:=32) (n:=32) (m:=4) (z:=(-6346)) (w:=9489) p119429x1_2 p119429x2_3
private theorem p119429x0_3 : Sum (page 119429) 0 68 10806 := join (a:=0) (n:=32) (m:=36) (z:=7663) (w:=3143) p119429x0_1 p119429x1_3
private theorem r119429 : Mixed 119429 119430 := rect_one (certify (K:=120) (blocks:=68) (s:=235) (t:=10806) (by decide +kernel) s119429x0_1 p119429x0_3 (by decide +kernel))
private theorem g119429 : Mixed 119430 119447 := from_sparse (skip_interval (n:=17) (w:=0x2018103e02038401202298100a02018201a02) (by decide +kernel))
private theorem s119447x0_1 : Sum (candidate 119447) 1 120 184 := checked (by decide +kernel)
private theorem p119447x0_1 : Sum (page 119447) 0 32 7687 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119447x1_2 : Sum (page 119447) 32 32 (-6323) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119447x2_3 : Sum (page 119447) 64 4 9493 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119447x1_3 : Sum (page 119447) 32 36 3170 := join (a:=32) (n:=32) (m:=4) (z:=(-6323)) (w:=9493) p119447x1_2 p119447x2_3
private theorem p119447x0_3 : Sum (page 119447) 0 68 10857 := join (a:=0) (n:=32) (m:=36) (z:=7687) (w:=3170) p119447x0_1 p119447x1_3
private theorem r119447 : Mixed 119447 119448 := rect_one (certify (K:=120) (blocks:=68) (s:=184) (t:=10857) (by decide +kernel) s119447x0_1 p119447x0_3 (by decide +kernel))
private theorem g119447 : Mixed 119448 119489 := from_sparse (skip_interval (n:=41) (w:=0x40018080a04038080608518093a04288084a10058080604608080a08018088604088081220028082604018081608) (by decide +kernel))
private theorem s119489x0_1 : Sum (candidate 119489) 1 120 118 := checked (by decide +kernel)
private theorem p119489x0_1 : Sum (page 119489) 0 32 7696 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119489x1_2 : Sum (page 119489) 32 32 (-6257) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119489x2_3 : Sum (page 119489) 64 4 9484 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119489x1_3 : Sum (page 119489) 32 36 3227 := join (a:=32) (n:=32) (m:=4) (z:=(-6257)) (w:=9484) p119489x1_2 p119489x2_3
private theorem p119489x0_3 : Sum (page 119489) 0 68 10923 := join (a:=0) (n:=32) (m:=36) (z:=7696) (w:=3227) p119489x0_1 p119489x1_3
private theorem r119489 : Mixed 119489 119490 := rect_one (certify (K:=120) (blocks:=68) (s:=118) (t:=10923) (by decide +kernel) s119489x0_1 p119489x0_3 (by decide +kernel))
private theorem g119489 : Mixed 119490 119503 := from_sparse (skip_interval (n:=13) (w:=0x2248100602038200a02048129602) (by decide +kernel))
private theorem s119503x0_1 : Sum (candidate 119503) 1 120 122 := checked (by decide +kernel)
private theorem p119503x0_1 : Sum (page 119503) 0 32 7661 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119503x1_2 : Sum (page 119503) 32 32 (-6229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119503x2_3 : Sum (page 119503) 64 4 9487 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119503x1_3 : Sum (page 119503) 32 36 3258 := join (a:=32) (n:=32) (m:=4) (z:=(-6229)) (w:=9487) p119503x1_2 p119503x2_3
private theorem p119503x0_3 : Sum (page 119503) 0 68 10919 := join (a:=0) (n:=32) (m:=36) (z:=7661) (w:=3258) p119503x0_1 p119503x1_3
private theorem r119503 : Mixed 119503 119504 := rect_one (certify (K:=120) (blocks:=68) (s:=122) (t:=10919) (by decide +kernel) s119503x0_1 p119503x0_3 (by decide +kernel))
private theorem g119503 : Mixed 119504 119513 := from_sparse (skip_interval (n:=9) (w:=0x8048081a043f8080610) (by decide +kernel))
private theorem s119513x0_1 : Sum (candidate 119513) 1 120 81 := checked (by decide +kernel)
private theorem p119513x0_1 : Sum (page 119513) 0 32 7686 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119513x1_2 : Sum (page 119513) 32 32 (-6213) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119513x2_3 : Sum (page 119513) 64 4 9487 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119513x1_3 : Sum (page 119513) 32 36 3274 := join (a:=32) (n:=32) (m:=4) (z:=(-6213)) (w:=9487) p119513x1_2 p119513x2_3
private theorem p119513x0_3 : Sum (page 119513) 0 68 10960 := join (a:=0) (n:=32) (m:=36) (z:=7686) (w:=3274) p119513x0_1 p119513x1_3
private theorem r119513 : Mixed 119513 119514 := rect_one (certify (K:=120) (blocks:=68) (s:=81) (t:=10960) (by decide +kernel) s119513x0_1 p119513x0_3 (by decide +kernel))
private theorem g119513 : Mixed 119514 119533 := from_sparse (skip_interval (n:=19) (w:=0x102e020d82022020c810060217880d602018100a02) (by decide +kernel))
private theorem s119533x0_1 : Sum (candidate 119533) 1 120 76 := checked (by decide +kernel)
private theorem p119533x0_1 : Sum (page 119533) 0 32 7669 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119533x1_2 : Sum (page 119533) 32 32 (-6194) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119533x2_3 : Sum (page 119533) 64 4 9490 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119533x1_3 : Sum (page 119533) 32 36 3296 := join (a:=32) (n:=32) (m:=4) (z:=(-6194)) (w:=9490) p119533x1_2 p119533x2_3
private theorem p119533x0_3 : Sum (page 119533) 0 68 10965 := join (a:=0) (n:=32) (m:=36) (z:=7669) (w:=3296) p119533x0_1 p119533x1_3
private theorem r119533 : Mixed 119533 119534 := rect_one (certify (K:=120) (blocks:=68) (s:=76) (t:=10965) (by decide +kernel) s119533x0_1 p119533x0_3 (by decide +kernel))
private theorem g119533 : Mixed 119534 119549 := from_sparse (skip_interval (n:=15) (w:=0x101202028215a02018100e02058400602) (by decide +kernel))
private theorem s119549x0_1 : Sum (candidate 119549) 1 120 42 := checked (by decide +kernel)
private theorem p119549x0_1 : Sum (page 119549) 0 32 7698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119549x1_2 : Sum (page 119549) 32 32 (-6184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119549x2_3 : Sum (page 119549) 64 4 9485 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119549x1_3 : Sum (page 119549) 32 36 3301 := join (a:=32) (n:=32) (m:=4) (z:=(-6184)) (w:=9485) p119549x1_2 p119549x2_3
private theorem p119549x0_3 : Sum (page 119549) 0 68 10999 := join (a:=0) (n:=32) (m:=36) (z:=7698) (w:=3301) p119549x0_1 p119549x1_3
private theorem r119549 : Mixed 119549 119550 := rect_one (certify (K:=120) (blocks:=68) (s:=42) (t:=10999) (by decide +kernel) s119549x0_1 p119549x0_3 (by decide +kernel))
private theorem g119549 : Mixed 119550 119551 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s119551x0_1 : Sum (candidate 119551) 1 120 45 := checked (by decide +kernel)
private theorem p119551x0_1 : Sum (page 119551) 0 32 7703 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119551x1_2 : Sum (page 119551) 32 32 (-6191) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119551x2_3 : Sum (page 119551) 64 4 9484 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119551x1_3 : Sum (page 119551) 32 36 3293 := join (a:=32) (n:=32) (m:=4) (z:=(-6191)) (w:=9484) p119551x1_2 p119551x2_3
private theorem p119551x0_3 : Sum (page 119551) 0 68 10996 := join (a:=0) (n:=32) (m:=36) (z:=7703) (w:=3293) p119551x0_1 p119551x1_3
private theorem r119551 : Mixed 119551 119552 := rect_one (certify (K:=120) (blocks:=68) (s:=45) (t:=10996) (by decide +kernel) s119551x0_1 p119551x0_3 (by decide +kernel))
private theorem g119551 : Mixed 119552 119557 := from_sparse (skip_interval (n:=5) (w:=0x4028080700) (by decide +kernel))
private theorem s119557x0_1 : Sum (candidate 119557) 1 120 50 := checked (by decide +kernel)
private theorem p119557x0_1 : Sum (page 119557) 0 32 7724 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119557x1_2 : Sum (page 119557) 32 32 (-6214) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119557x2_3 : Sum (page 119557) 64 4 9481 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119557x1_3 : Sum (page 119557) 32 36 3267 := join (a:=32) (n:=32) (m:=4) (z:=(-6214)) (w:=9481) p119557x1_2 p119557x2_3
private theorem p119557x0_3 : Sum (page 119557) 0 68 10991 := join (a:=0) (n:=32) (m:=36) (z:=7724) (w:=3267) p119557x0_1 p119557x1_3
private theorem r119557 : Mixed 119557 119558 := rect_one (certify (K:=120) (blocks:=68) (s:=50) (t:=10991) (by decide +kernel) s119557x0_1 p119557x0_3 (by decide +kernel))
private theorem g119557 : Mixed 119558 119563 := from_sparse (skip_interval (n:=5) (w:=0x2068200602) (by decide +kernel))
private theorem s119563x0_1 : Sum (candidate 119563) 1 120 48 := checked (by decide +kernel)
private theorem p119563x0_1 : Sum (page 119563) 0 32 7725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119563x1_2 : Sum (page 119563) 32 32 (-6205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119563x2_3 : Sum (page 119563) 64 4 9473 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119563x1_3 : Sum (page 119563) 32 36 3268 := join (a:=32) (n:=32) (m:=4) (z:=(-6205)) (w:=9473) p119563x1_2 p119563x2_3
private theorem p119563x0_3 : Sum (page 119563) 0 68 10993 := join (a:=0) (n:=32) (m:=36) (z:=7725) (w:=3268) p119563x0_1 p119563x1_3
private theorem r119563 : Mixed 119563 119564 := rect_one (certify (K:=120) (blocks:=68) (s:=48) (t:=10993) (by decide +kernel) s119563x0_1 p119563x0_3 (by decide +kernel))
private theorem g119563 : Mixed 119564 119569 := from_sparse (skip_interval (n:=5) (w:=0x10038081204) (by decide +kernel))
private theorem s119569x0_1 : Sum (candidate 119569) 1 120 53 := checked (by decide +kernel)
private theorem p119569x0_1 : Sum (page 119569) 0 32 7722 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119569x1_2 : Sum (page 119569) 32 32 (-6205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119569x2_3 : Sum (page 119569) 64 4 9471 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119569x1_3 : Sum (page 119569) 32 36 3266 := join (a:=32) (n:=32) (m:=4) (z:=(-6205)) (w:=9471) p119569x1_2 p119569x2_3
private theorem p119569x0_3 : Sum (page 119569) 0 68 10988 := join (a:=0) (n:=32) (m:=36) (z:=7722) (w:=3266) p119569x0_1 p119569x1_3
private theorem r119569 : Mixed 119569 119570 := rect_one (certify (K:=120) (blocks:=68) (s:=53) (t:=10988) (by decide +kernel) s119569x0_1 p119569x0_3 (by decide +kernel))
private theorem g119569 : Mixed 119570 119591 := from_sparse (skip_interval (n:=21) (w:=0x2018101a02028803602038118a02018203202368100602) (by decide +kernel))
private theorem s119591x0_1 : Sum (candidate 119591) 1 120 26 := checked (by decide +kernel)
private theorem p119591x0_1 : Sum (page 119591) 0 32 7680 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119591x1_2 : Sum (page 119591) 32 32 (-6141) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119591x2_3 : Sum (page 119591) 64 4 9476 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119591x1_3 : Sum (page 119591) 32 36 3335 := join (a:=32) (n:=32) (m:=4) (z:=(-6141)) (w:=9476) p119591x1_2 p119591x2_3
private theorem p119591x0_3 : Sum (page 119591) 0 68 11015 := join (a:=0) (n:=32) (m:=36) (z:=7680) (w:=3335) p119591x0_1 p119591x1_3
private theorem r119591 : Mixed 119591 119592 := rect_one (certify (K:=120) (blocks:=68) (s:=26) (t:=11015) (by decide +kernel) s119591x0_1 p119591x0_3 (by decide +kernel))
private theorem g119591 : Mixed 119592 119611 := from_sparse (skip_interval (n:=19) (w:=0x86208018080a04058081210638085204018087608) (by decide +kernel))
private theorem s119611x0_1 : Sum (candidate 119611) 1 120 (-16) := checked (by decide +kernel)
private theorem p119611x0_1 : Sum (page 119611) 0 32 7708 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119611x1_2 : Sum (page 119611) 32 32 (-6138) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119611x2_3 : Sum (page 119611) 64 4 9487 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119611x1_3 : Sum (page 119611) 32 36 3349 := join (a:=32) (n:=32) (m:=4) (z:=(-6138)) (w:=9487) p119611x1_2 p119611x2_3
private theorem p119611x0_3 : Sum (page 119611) 0 68 11057 := join (a:=0) (n:=32) (m:=36) (z:=7708) (w:=3349) p119611x0_1 p119611x1_3
private theorem r119611 : Mixed 119611 119612 := rect_one (certify (K:=120) (blocks:=68) (s:=(-16)) (t:=11057) (by decide +kernel) s119611x0_1 p119611x0_3 (by decide +kernel))
private theorem g119611 : Mixed 119612 119617 := from_sparse (skip_interval (n:=5) (w:=0x40028080604) (by decide +kernel))
private theorem s119617x0_1 : Sum (candidate 119617) 1 120 (-33) := checked (by decide +kernel)
private theorem p119617x0_1 : Sum (page 119617) 0 32 7713 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119617x1_2 : Sum (page 119617) 32 32 (-6128) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119617x2_3 : Sum (page 119617) 64 4 9489 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p119617x1_3 : Sum (page 119617) 32 36 3361 := join (a:=32) (n:=32) (m:=4) (z:=(-6128)) (w:=9489) p119617x1_2 p119617x2_3
private theorem p119617x0_3 : Sum (page 119617) 0 68 11074 := join (a:=0) (n:=32) (m:=36) (z:=7713) (w:=3361) p119617x0_1 p119617x1_3
private theorem r119617 : Mixed 119617 119618 := rect_one (certify (K:=120) (blocks:=68) (s:=(-33)) (t:=11074) (by decide +kernel) s119617x0_1 p119617x0_3 (by decide +kernel))
private theorem g119617 : Mixed 119618 119627 := from_sparse (skip_interval (n:=9) (w:=0x2018200e02128101202) (by decide +kernel))
private theorem h0_1 : Mixed 119033 119034 := r119033
private theorem h1_2 : Mixed 119034 119039 := g119033
private theorem h2_3 : Mixed 119039 119040 := r119039
private theorem h1_3 : Mixed 119034 119040 := mixed_join (b:=119039) h1_2 h2_3
private theorem h0_3 : Mixed 119033 119040 := mixed_join (b:=119034) h0_1 h1_3
private theorem h3_4 : Mixed 119040 119047 := g119039
private theorem h4_5 : Mixed 119047 119048 := r119047
private theorem h5_6 : Mixed 119048 119057 := g119047
private theorem h4_6 : Mixed 119047 119057 := mixed_join (b:=119048) h4_5 h5_6
private theorem h3_6 : Mixed 119040 119057 := mixed_join (b:=119047) h3_4 h4_6
private theorem h0_6 : Mixed 119033 119057 := mixed_join (b:=119040) h0_3 h3_6
private theorem h6_7 : Mixed 119057 119058 := r119057
private theorem h7_8 : Mixed 119058 119069 := g119057
private theorem h8_9 : Mixed 119069 119070 := r119069
private theorem h7_9 : Mixed 119058 119070 := mixed_join (b:=119069) h7_8 h8_9
private theorem h6_9 : Mixed 119057 119070 := mixed_join (b:=119058) h6_7 h7_9
private theorem h9_10 : Mixed 119070 119083 := g119069
private theorem h10_11 : Mixed 119083 119084 := r119083
private theorem h11_12 : Mixed 119084 119087 := g119083
private theorem h10_12 : Mixed 119083 119087 := mixed_join (b:=119084) h10_11 h11_12
private theorem h9_12 : Mixed 119070 119087 := mixed_join (b:=119083) h9_10 h10_12
private theorem h6_12 : Mixed 119057 119087 := mixed_join (b:=119070) h6_9 h9_12
private theorem h0_12 : Mixed 119033 119087 := mixed_join (b:=119057) h0_6 h6_12
private theorem h12_13 : Mixed 119087 119088 := r119087
private theorem h13_14 : Mixed 119088 119089 := g119087
private theorem h14_15 : Mixed 119089 119090 := r119089
private theorem h13_15 : Mixed 119088 119090 := mixed_join (b:=119089) h13_14 h14_15
private theorem h12_15 : Mixed 119087 119090 := mixed_join (b:=119088) h12_13 h13_15
private theorem h15_16 : Mixed 119090 119099 := g119089
private theorem h16_17 : Mixed 119099 119100 := r119099
private theorem h17_18 : Mixed 119100 119101 := g119099
private theorem h16_18 : Mixed 119099 119101 := mixed_join (b:=119100) h16_17 h17_18
private theorem h15_18 : Mixed 119090 119101 := mixed_join (b:=119099) h15_16 h16_18
private theorem h12_18 : Mixed 119087 119101 := mixed_join (b:=119090) h12_15 h15_18
private theorem h18_19 : Mixed 119101 119102 := r119101
private theorem h19_20 : Mixed 119102 119107 := g119101
private theorem h20_21 : Mixed 119107 119108 := r119107
private theorem h19_21 : Mixed 119102 119108 := mixed_join (b:=119107) h19_20 h20_21
private theorem h18_21 : Mixed 119101 119108 := mixed_join (b:=119102) h18_19 h19_21
private theorem h21_22 : Mixed 119108 119129 := g119107
private theorem h22_23 : Mixed 119129 119130 := r119129
private theorem h23_24 : Mixed 119130 119131 := g119129
private theorem h22_24 : Mixed 119129 119131 := mixed_join (b:=119130) h22_23 h23_24
private theorem h21_24 : Mixed 119108 119131 := mixed_join (b:=119129) h21_22 h22_24
private theorem h18_24 : Mixed 119101 119131 := mixed_join (b:=119108) h18_21 h21_24
private theorem h12_24 : Mixed 119087 119131 := mixed_join (b:=119101) h12_18 h18_24
private theorem h0_24 : Mixed 119033 119131 := mixed_join (b:=119087) h0_12 h12_24
private theorem h24_25 : Mixed 119131 119132 := r119131
private theorem h25_26 : Mixed 119132 119159 := g119131
private theorem h26_27 : Mixed 119159 119160 := r119159
private theorem h25_27 : Mixed 119132 119160 := mixed_join (b:=119159) h25_26 h26_27
private theorem h24_27 : Mixed 119131 119160 := mixed_join (b:=119132) h24_25 h25_27
private theorem h27_28 : Mixed 119160 119173 := g119159
private theorem h28_29 : Mixed 119173 119174 := r119173
private theorem h29_30 : Mixed 119174 119179 := g119173
private theorem h28_30 : Mixed 119173 119179 := mixed_join (b:=119174) h28_29 h29_30
private theorem h27_30 : Mixed 119160 119179 := mixed_join (b:=119173) h27_28 h28_30
private theorem h24_30 : Mixed 119131 119179 := mixed_join (b:=119160) h24_27 h27_30
private theorem h30_31 : Mixed 119179 119180 := r119179
private theorem h31_32 : Mixed 119180 119183 := g119179
private theorem h32_33 : Mixed 119183 119184 := r119183
private theorem h31_33 : Mixed 119180 119184 := mixed_join (b:=119183) h31_32 h32_33
private theorem h30_33 : Mixed 119179 119184 := mixed_join (b:=119180) h30_31 h31_33
private theorem h33_34 : Mixed 119184 119191 := g119183
private theorem h34_35 : Mixed 119191 119192 := r119191
private theorem h35_36 : Mixed 119192 119227 := g119191
private theorem h34_36 : Mixed 119191 119227 := mixed_join (b:=119192) h34_35 h35_36
private theorem h33_36 : Mixed 119184 119227 := mixed_join (b:=119191) h33_34 h34_36
private theorem h30_36 : Mixed 119179 119227 := mixed_join (b:=119184) h30_33 h33_36
private theorem h24_36 : Mixed 119131 119227 := mixed_join (b:=119179) h24_30 h30_36
private theorem h36_37 : Mixed 119227 119228 := r119227
private theorem h37_38 : Mixed 119228 119233 := g119227
private theorem h38_39 : Mixed 119233 119234 := r119233
private theorem h37_39 : Mixed 119228 119234 := mixed_join (b:=119233) h37_38 h38_39
private theorem h36_39 : Mixed 119227 119234 := mixed_join (b:=119228) h36_37 h37_39
private theorem h39_40 : Mixed 119234 119237 := g119233
private theorem h40_41 : Mixed 119237 119238 := r119237
private theorem h41_42 : Mixed 119238 119243 := g119237
private theorem h40_42 : Mixed 119237 119243 := mixed_join (b:=119238) h40_41 h41_42
private theorem h39_42 : Mixed 119234 119243 := mixed_join (b:=119237) h39_40 h40_42
private theorem h36_42 : Mixed 119227 119243 := mixed_join (b:=119234) h36_39 h39_42
private theorem h42_43 : Mixed 119243 119244 := r119243
private theorem h43_44 : Mixed 119244 119267 := g119243
private theorem h44_45 : Mixed 119267 119268 := r119267
private theorem h43_45 : Mixed 119244 119268 := mixed_join (b:=119267) h43_44 h44_45
private theorem h42_45 : Mixed 119243 119268 := mixed_join (b:=119244) h42_43 h43_45
private theorem h45_46 : Mixed 119268 119291 := g119267
private theorem h46_47 : Mixed 119291 119292 := r119291
private theorem h47_48 : Mixed 119292 119293 := g119291
private theorem h46_48 : Mixed 119291 119293 := mixed_join (b:=119292) h46_47 h47_48
private theorem h45_48 : Mixed 119268 119293 := mixed_join (b:=119291) h45_46 h46_48
private theorem h42_48 : Mixed 119243 119293 := mixed_join (b:=119268) h42_45 h45_48
private theorem h36_48 : Mixed 119227 119293 := mixed_join (b:=119243) h36_42 h42_48
private theorem h24_48 : Mixed 119131 119293 := mixed_join (b:=119227) h24_36 h36_48
private theorem h0_48 : Mixed 119033 119293 := mixed_join (b:=119131) h0_24 h24_48
private theorem h48_49 : Mixed 119293 119294 := r119293
private theorem h49_50 : Mixed 119294 119297 := g119293
private theorem h50_51 : Mixed 119297 119298 := r119297
private theorem h49_51 : Mixed 119294 119298 := mixed_join (b:=119297) h49_50 h50_51
private theorem h48_51 : Mixed 119293 119298 := mixed_join (b:=119294) h48_49 h49_51
private theorem h51_52 : Mixed 119298 119299 := g119297
private theorem h52_53 : Mixed 119299 119300 := r119299
private theorem h53_54 : Mixed 119300 119311 := g119299
private theorem h52_54 : Mixed 119299 119311 := mixed_join (b:=119300) h52_53 h53_54
private theorem h51_54 : Mixed 119298 119311 := mixed_join (b:=119299) h51_52 h52_54
private theorem h48_54 : Mixed 119293 119311 := mixed_join (b:=119298) h48_51 h51_54
private theorem h54_55 : Mixed 119311 119312 := r119311
private theorem h55_56 : Mixed 119312 119321 := g119311
private theorem h56_57 : Mixed 119321 119322 := r119321
private theorem h55_57 : Mixed 119312 119322 := mixed_join (b:=119321) h55_56 h56_57
private theorem h54_57 : Mixed 119311 119322 := mixed_join (b:=119312) h54_55 h55_57
private theorem h57_58 : Mixed 119322 119359 := g119321
private theorem h58_59 : Mixed 119359 119360 := r119359
private theorem h59_60 : Mixed 119360 119363 := g119359
private theorem h58_60 : Mixed 119359 119363 := mixed_join (b:=119360) h58_59 h59_60
private theorem h57_60 : Mixed 119322 119363 := mixed_join (b:=119359) h57_58 h58_60
private theorem h54_60 : Mixed 119311 119363 := mixed_join (b:=119322) h54_57 h57_60
private theorem h48_60 : Mixed 119293 119363 := mixed_join (b:=119311) h48_54 h54_60
private theorem h60_61 : Mixed 119363 119364 := r119363
private theorem h61_62 : Mixed 119364 119389 := g119363
private theorem h62_63 : Mixed 119389 119390 := r119389
private theorem h61_63 : Mixed 119364 119390 := mixed_join (b:=119389) h61_62 h62_63
private theorem h60_63 : Mixed 119363 119390 := mixed_join (b:=119364) h60_61 h61_63
private theorem h63_64 : Mixed 119390 119417 := g119389
private theorem h64_65 : Mixed 119417 119418 := r119417
private theorem h65_66 : Mixed 119418 119419 := g119417
private theorem h64_66 : Mixed 119417 119419 := mixed_join (b:=119418) h64_65 h65_66
private theorem h63_66 : Mixed 119390 119419 := mixed_join (b:=119417) h63_64 h64_66
private theorem h60_66 : Mixed 119363 119419 := mixed_join (b:=119390) h60_63 h63_66
private theorem h66_67 : Mixed 119419 119420 := r119419
private theorem h67_68 : Mixed 119420 119429 := g119419
private theorem h68_69 : Mixed 119429 119430 := r119429
private theorem h67_69 : Mixed 119420 119430 := mixed_join (b:=119429) h67_68 h68_69
private theorem h66_69 : Mixed 119419 119430 := mixed_join (b:=119420) h66_67 h67_69
private theorem h69_70 : Mixed 119430 119447 := g119429
private theorem h70_71 : Mixed 119447 119448 := r119447
private theorem h71_72 : Mixed 119448 119489 := g119447
private theorem h70_72 : Mixed 119447 119489 := mixed_join (b:=119448) h70_71 h71_72
private theorem h69_72 : Mixed 119430 119489 := mixed_join (b:=119447) h69_70 h70_72
private theorem h66_72 : Mixed 119419 119489 := mixed_join (b:=119430) h66_69 h69_72
private theorem h60_72 : Mixed 119363 119489 := mixed_join (b:=119419) h60_66 h66_72
private theorem h48_72 : Mixed 119293 119489 := mixed_join (b:=119363) h48_60 h60_72
private theorem h72_73 : Mixed 119489 119490 := r119489
private theorem h73_74 : Mixed 119490 119503 := g119489
private theorem h74_75 : Mixed 119503 119504 := r119503
private theorem h73_75 : Mixed 119490 119504 := mixed_join (b:=119503) h73_74 h74_75
private theorem h72_75 : Mixed 119489 119504 := mixed_join (b:=119490) h72_73 h73_75
private theorem h75_76 : Mixed 119504 119513 := g119503
private theorem h76_77 : Mixed 119513 119514 := r119513
private theorem h77_78 : Mixed 119514 119533 := g119513
private theorem h76_78 : Mixed 119513 119533 := mixed_join (b:=119514) h76_77 h77_78
private theorem h75_78 : Mixed 119504 119533 := mixed_join (b:=119513) h75_76 h76_78
private theorem h72_78 : Mixed 119489 119533 := mixed_join (b:=119504) h72_75 h75_78
private theorem h78_79 : Mixed 119533 119534 := r119533
private theorem h79_80 : Mixed 119534 119549 := g119533
private theorem h80_81 : Mixed 119549 119550 := r119549
private theorem h79_81 : Mixed 119534 119550 := mixed_join (b:=119549) h79_80 h80_81
private theorem h78_81 : Mixed 119533 119550 := mixed_join (b:=119534) h78_79 h79_81
private theorem h81_82 : Mixed 119550 119551 := g119549
private theorem h82_83 : Mixed 119551 119552 := r119551
private theorem h83_84 : Mixed 119552 119557 := g119551
private theorem h82_84 : Mixed 119551 119557 := mixed_join (b:=119552) h82_83 h83_84
private theorem h81_84 : Mixed 119550 119557 := mixed_join (b:=119551) h81_82 h82_84
private theorem h78_84 : Mixed 119533 119557 := mixed_join (b:=119550) h78_81 h81_84
private theorem h72_84 : Mixed 119489 119557 := mixed_join (b:=119533) h72_78 h78_84
private theorem h84_85 : Mixed 119557 119558 := r119557
private theorem h85_86 : Mixed 119558 119563 := g119557
private theorem h86_87 : Mixed 119563 119564 := r119563
private theorem h85_87 : Mixed 119558 119564 := mixed_join (b:=119563) h85_86 h86_87
private theorem h84_87 : Mixed 119557 119564 := mixed_join (b:=119558) h84_85 h85_87
private theorem h87_88 : Mixed 119564 119569 := g119563
private theorem h88_89 : Mixed 119569 119570 := r119569
private theorem h89_90 : Mixed 119570 119591 := g119569
private theorem h88_90 : Mixed 119569 119591 := mixed_join (b:=119570) h88_89 h89_90
private theorem h87_90 : Mixed 119564 119591 := mixed_join (b:=119569) h87_88 h88_90
private theorem h84_90 : Mixed 119557 119591 := mixed_join (b:=119564) h84_87 h87_90
private theorem h90_91 : Mixed 119591 119592 := r119591
private theorem h91_92 : Mixed 119592 119611 := g119591
private theorem h92_93 : Mixed 119611 119612 := r119611
private theorem h91_93 : Mixed 119592 119612 := mixed_join (b:=119611) h91_92 h92_93
private theorem h90_93 : Mixed 119591 119612 := mixed_join (b:=119592) h90_91 h91_93
private theorem h93_94 : Mixed 119612 119617 := g119611
private theorem h94_95 : Mixed 119617 119618 := r119617
private theorem h95_96 : Mixed 119618 119627 := g119617
private theorem h94_96 : Mixed 119617 119627 := mixed_join (b:=119618) h94_95 h95_96
private theorem h93_96 : Mixed 119612 119627 := mixed_join (b:=119617) h93_94 h94_96
private theorem h90_96 : Mixed 119591 119627 := mixed_join (b:=119612) h90_93 h93_96
private theorem h84_96 : Mixed 119557 119627 := mixed_join (b:=119591) h84_90 h90_96
private theorem h72_96 : Mixed 119489 119627 := mixed_join (b:=119557) h72_84 h84_96
private theorem h48_96 : Mixed 119293 119627 := mixed_join (b:=119489) h48_72 h72_96
private theorem h0_96 : Mixed 119033 119627 := mixed_join (b:=119293) h0_48 h48_96
public theorem rows : Mixed 119033 119627 := h0_96
end ButheNumeric.Rect.RectGroup236
