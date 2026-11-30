module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup037
private theorem s14683x0_1 : Sum (candidate 14683) 1 192 (-218) := checked (by decide +kernel)
private theorem s14683x1_2 : Sum (candidate 14683) 193 150 (-1816) := checked (by decide +kernel)
private theorem s14683x0_2 : Sum (candidate 14683) 1 342 (-2034) := join (a:=1) (n:=192) (m:=150) (z:=(-218)) (w:=(-1816)) s14683x0_1 s14683x1_2
private theorem p14683x0_1 : Sum (page 14683) 0 32 62763 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14683x1_2 : Sum (page 14683) 32 32 (-50540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14683x2_3 : Sum (page 14683) 64 32 (-64623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14683x1_3 : Sum (page 14683) 32 64 (-115163) := join (a:=32) (n:=32) (m:=32) (z:=(-50540)) (w:=(-64623)) p14683x1_2 p14683x2_3
private theorem p14683x0_3 : Sum (page 14683) 0 96 (-52400) := join (a:=0) (n:=32) (m:=64) (z:=62763) (w:=(-115163)) p14683x0_1 p14683x1_3
private theorem p14683x3_4 : Sum (page 14683) 96 32 45799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14683x4_5 : Sum (page 14683) 128 32 6790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14683x3_5 : Sum (page 14683) 96 64 52589 := join (a:=96) (n:=32) (m:=32) (z:=45799) (w:=6790) p14683x3_4 p14683x4_5
private theorem p14683x5_6 : Sum (page 14683) 160 32 2198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14683x6_7 : Sum (page 14683) 192 2 (-4798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14683x5_7 : Sum (page 14683) 160 34 (-2600) := join (a:=160) (n:=32) (m:=2) (z:=2198) (w:=(-4798)) p14683x5_6 p14683x6_7
private theorem p14683x3_7 : Sum (page 14683) 96 98 49989 := join (a:=96) (n:=64) (m:=34) (z:=52589) (w:=(-2600)) p14683x3_5 p14683x5_7
private theorem p14683x0_7 : Sum (page 14683) 0 194 (-2411) := join (a:=0) (n:=96) (m:=98) (z:=(-52400)) (w:=49989) p14683x0_3 p14683x3_7
private theorem r14683 : Mixed 14683 14684 := rect_one (certify (K:=342) (blocks:=194) (s:=(-2034)) (t:=(-2411)) (by decide +kernel) s14683x0_2 p14683x0_7 (by decide +kernel))
private theorem g14683 : Mixed 14684 14699 := from_sparse (skip_interval (n:=15) (w:=0x81208028080e04018084a20098080604) (by decide +kernel))
private theorem s14699x0_1 : Sum (candidate 14699) 1 192 (-247) := checked (by decide +kernel)
private theorem s14699x1_2 : Sum (candidate 14699) 193 150 (-1847) := checked (by decide +kernel)
private theorem s14699x0_2 : Sum (candidate 14699) 1 342 (-2094) := join (a:=1) (n:=192) (m:=150) (z:=(-247)) (w:=(-1847)) s14699x0_1 s14699x1_2
private theorem p14699x0_1 : Sum (page 14699) 0 32 62681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14699x1_2 : Sum (page 14699) 32 32 (-50495) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14699x2_3 : Sum (page 14699) 64 32 (-64565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14699x1_3 : Sum (page 14699) 32 64 (-115060) := join (a:=32) (n:=32) (m:=32) (z:=(-50495)) (w:=(-64565)) p14699x1_2 p14699x2_3
private theorem p14699x0_3 : Sum (page 14699) 0 96 (-52379) := join (a:=0) (n:=32) (m:=64) (z:=62681) (w:=(-115060)) p14699x0_1 p14699x1_3
private theorem p14699x3_4 : Sum (page 14699) 96 32 45765 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14699x4_5 : Sum (page 14699) 128 32 6825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14699x3_5 : Sum (page 14699) 96 64 52590 := join (a:=96) (n:=32) (m:=32) (z:=45765) (w:=6825) p14699x3_4 p14699x4_5
private theorem p14699x5_6 : Sum (page 14699) 160 32 2221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14699x6_7 : Sum (page 14699) 192 2 (-4783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14699x5_7 : Sum (page 14699) 160 34 (-2562) := join (a:=160) (n:=32) (m:=2) (z:=2221) (w:=(-4783)) p14699x5_6 p14699x6_7
private theorem p14699x3_7 : Sum (page 14699) 96 98 50028 := join (a:=96) (n:=64) (m:=34) (z:=52590) (w:=(-2562)) p14699x3_5 p14699x5_7
private theorem p14699x0_7 : Sum (page 14699) 0 194 (-2351) := join (a:=0) (n:=96) (m:=98) (z:=(-52379)) (w:=50028) p14699x0_3 p14699x3_7
private theorem r14699 : Mixed 14699 14700 := rect_one (certify (K:=342) (blocks:=194) (s:=(-2094)) (t:=(-2351)) (by decide +kernel) s14699x0_2 p14699x0_7 (by decide +kernel))
private theorem g14699 : Mixed 14700 14713 := from_sparse (skip_interval (n:=13) (w:=0x8178080604038080a10018087a04) (by decide +kernel))
private theorem s14713x0_1 : Sum (candidate 14713) 1 192 (-434) := checked (by decide +kernel)
private theorem s14713x1_2 : Sum (candidate 14713) 193 150 (-1683) := checked (by decide +kernel)
private theorem s14713x0_2 : Sum (candidate 14713) 1 342 (-2117) := join (a:=1) (n:=192) (m:=150) (z:=(-434)) (w:=(-1683)) s14713x0_1 s14713x1_2
private theorem p14713x0_1 : Sum (page 14713) 0 32 62613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14713x1_2 : Sum (page 14713) 32 32 (-50403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14713x2_3 : Sum (page 14713) 64 32 (-64452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14713x1_3 : Sum (page 14713) 32 64 (-114855) := join (a:=32) (n:=32) (m:=32) (z:=(-50403)) (w:=(-64452)) p14713x1_2 p14713x2_3
private theorem p14713x0_3 : Sum (page 14713) 0 96 (-52242) := join (a:=0) (n:=32) (m:=64) (z:=62613) (w:=(-114855)) p14713x0_1 p14713x1_3
private theorem p14713x3_4 : Sum (page 14713) 96 32 45665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14713x4_5 : Sum (page 14713) 128 32 6817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14713x3_5 : Sum (page 14713) 96 64 52482 := join (a:=96) (n:=32) (m:=32) (z:=45665) (w:=6817) p14713x3_4 p14713x4_5
private theorem p14713x5_6 : Sum (page 14713) 160 32 2205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14713x6_7 : Sum (page 14713) 192 2 (-4773) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14713x5_7 : Sum (page 14713) 160 34 (-2568) := join (a:=160) (n:=32) (m:=2) (z:=2205) (w:=(-4773)) p14713x5_6 p14713x6_7
private theorem p14713x3_7 : Sum (page 14713) 96 98 49914 := join (a:=96) (n:=64) (m:=34) (z:=52482) (w:=(-2568)) p14713x3_5 p14713x5_7
private theorem p14713x0_7 : Sum (page 14713) 0 194 (-2328) := join (a:=0) (n:=96) (m:=98) (z:=(-52242)) (w:=49914) p14713x0_3 p14713x3_7
private theorem r14713 : Mixed 14713 14714 := rect_one (certify (K:=342) (blocks:=194) (s:=(-2117)) (t:=(-2328)) (by decide +kernel) s14713x0_2 p14713x0_7 (by decide +kernel))
private theorem g14713 : Mixed 14714 14717 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s14717x0_1 : Sum (candidate 14717) 1 192 (-372) := checked (by decide +kernel)
private theorem s14717x1_2 : Sum (candidate 14717) 193 150 (-1644) := checked (by decide +kernel)
private theorem s14717x0_2 : Sum (candidate 14717) 1 342 (-2016) := join (a:=1) (n:=192) (m:=150) (z:=(-372)) (w:=(-1644)) s14717x0_1 s14717x1_2
private theorem p14717x0_1 : Sum (page 14717) 0 32 62510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14717x1_2 : Sum (page 14717) 32 32 (-50393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14717x2_3 : Sum (page 14717) 64 32 (-64425) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14717x1_3 : Sum (page 14717) 32 64 (-114818) := join (a:=32) (n:=32) (m:=32) (z:=(-50393)) (w:=(-64425)) p14717x1_2 p14717x2_3
private theorem p14717x0_3 : Sum (page 14717) 0 96 (-52308) := join (a:=0) (n:=32) (m:=64) (z:=62510) (w:=(-114818)) p14717x0_1 p14717x1_3
private theorem p14717x3_4 : Sum (page 14717) 96 32 45667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14717x4_5 : Sum (page 14717) 128 32 6805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14717x3_5 : Sum (page 14717) 96 64 52472 := join (a:=96) (n:=32) (m:=32) (z:=45667) (w:=6805) p14717x3_4 p14717x4_5
private theorem p14717x5_6 : Sum (page 14717) 160 32 2190 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14717x6_7 : Sum (page 14717) 192 2 (-4783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14717x5_7 : Sum (page 14717) 160 34 (-2593) := join (a:=160) (n:=32) (m:=2) (z:=2190) (w:=(-4783)) p14717x5_6 p14717x6_7
private theorem p14717x3_7 : Sum (page 14717) 96 98 49879 := join (a:=96) (n:=64) (m:=34) (z:=52472) (w:=(-2593)) p14717x3_5 p14717x5_7
private theorem p14717x0_7 : Sum (page 14717) 0 194 (-2429) := join (a:=0) (n:=96) (m:=98) (z:=(-52308)) (w:=49879) p14717x0_3 p14717x3_7
private theorem r14717 : Mixed 14717 14718 := rect_one (certify (K:=342) (blocks:=194) (s:=(-2016)) (t:=(-2429)) (by decide +kernel) s14717x0_2 p14717x0_7 (by decide +kernel))
private theorem g14717 : Mixed 14718 14723 := from_sparse (skip_interval (n:=5) (w:=0x2019cc5202) (by decide +kernel))
private theorem s14723x0_1 : Sum (candidate 14723) 1 192 (-610) := checked (by decide +kernel)
private theorem s14723x1_2 : Sum (candidate 14723) 193 149 (-1521) := checked (by decide +kernel)
private theorem s14723x0_2 : Sum (candidate 14723) 1 341 (-2131) := join (a:=1) (n:=192) (m:=149) (z:=(-610)) (w:=(-1521)) s14723x0_1 s14723x1_2
private theorem p14723x0_1 : Sum (page 14723) 0 32 62537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14723x1_2 : Sum (page 14723) 32 32 (-50382) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14723x2_3 : Sum (page 14723) 64 32 (-64340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14723x1_3 : Sum (page 14723) 32 64 (-114722) := join (a:=32) (n:=32) (m:=32) (z:=(-50382)) (w:=(-64340)) p14723x1_2 p14723x2_3
private theorem p14723x0_3 : Sum (page 14723) 0 96 (-52185) := join (a:=0) (n:=32) (m:=64) (z:=62537) (w:=(-114722)) p14723x0_1 p14723x1_3
private theorem p14723x3_4 : Sum (page 14723) 96 32 45685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14723x4_5 : Sum (page 14723) 128 32 6747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14723x3_5 : Sum (page 14723) 96 64 52432 := join (a:=96) (n:=32) (m:=32) (z:=45685) (w:=6747) p14723x3_4 p14723x4_5
private theorem p14723x5_6 : Sum (page 14723) 160 32 2230 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14723x6_7 : Sum (page 14723) 192 2 (-4778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14723x5_7 : Sum (page 14723) 160 34 (-2548) := join (a:=160) (n:=32) (m:=2) (z:=2230) (w:=(-4778)) p14723x5_6 p14723x6_7
private theorem p14723x3_7 : Sum (page 14723) 96 98 49884 := join (a:=96) (n:=64) (m:=34) (z:=52432) (w:=(-2548)) p14723x3_5 p14723x5_7
private theorem p14723x0_7 : Sum (page 14723) 0 194 (-2301) := join (a:=0) (n:=96) (m:=98) (z:=(-52185)) (w:=49884) p14723x0_3 p14723x3_7
private theorem r14723 : Mixed 14723 14724 := rect_one (certify (K:=341) (blocks:=194) (s:=(-2131)) (t:=(-2301)) (by decide +kernel) s14723x0_2 p14723x0_7 (by decide +kernel))
private theorem g14723 : Mixed 14724 14731 := from_sparse (skip_interval (n:=7) (w:=0x81608018083204) (by decide +kernel))
private theorem s14731x0_1 : Sum (candidate 14731) 1 192 (-470) := checked (by decide +kernel)
private theorem s14731x1_2 : Sum (candidate 14731) 193 149 (-1671) := checked (by decide +kernel)
private theorem s14731x0_2 : Sum (candidate 14731) 1 341 (-2141) := join (a:=1) (n:=192) (m:=149) (z:=(-470)) (w:=(-1671)) s14731x0_1 s14731x1_2
private theorem p14731x0_1 : Sum (page 14731) 0 32 62532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14731x1_2 : Sum (page 14731) 32 32 (-50441) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14731x2_3 : Sum (page 14731) 64 32 (-64349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14731x1_3 : Sum (page 14731) 32 64 (-114790) := join (a:=32) (n:=32) (m:=32) (z:=(-50441)) (w:=(-64349)) p14731x1_2 p14731x2_3
private theorem p14731x0_3 : Sum (page 14731) 0 96 (-52258) := join (a:=0) (n:=32) (m:=64) (z:=62532) (w:=(-114790)) p14731x0_1 p14731x1_3
private theorem p14731x3_4 : Sum (page 14731) 96 32 45679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14731x4_5 : Sum (page 14731) 128 32 6784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14731x3_5 : Sum (page 14731) 96 64 52463 := join (a:=96) (n:=32) (m:=32) (z:=45679) (w:=6784) p14731x3_4 p14731x4_5
private theorem p14731x5_6 : Sum (page 14731) 160 32 2276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14731x6_7 : Sum (page 14731) 192 2 (-4772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14731x5_7 : Sum (page 14731) 160 34 (-2496) := join (a:=160) (n:=32) (m:=2) (z:=2276) (w:=(-4772)) p14731x5_6 p14731x6_7
private theorem p14731x3_7 : Sum (page 14731) 96 98 49967 := join (a:=96) (n:=64) (m:=34) (z:=52463) (w:=(-2496)) p14731x3_5 p14731x5_7
private theorem p14731x0_7 : Sum (page 14731) 0 194 (-2291) := join (a:=0) (n:=96) (m:=98) (z:=(-52258)) (w:=49967) p14731x0_3 p14731x3_7
private theorem r14731 : Mixed 14731 14732 := rect_one (certify (K:=341) (blocks:=194) (s:=(-2141)) (t:=(-2291)) (by decide +kernel) s14731x0_2 p14731x0_7 (by decide +kernel))
private theorem g14731 : Mixed 14732 14737 := from_sparse (skip_interval (n:=5) (w:=0x10028081204) (by decide +kernel))
private theorem s14737x0_1 : Sum (candidate 14737) 1 192 (-298) := checked (by decide +kernel)
private theorem s14737x1_2 : Sum (candidate 14737) 193 149 (-1799) := checked (by decide +kernel)
private theorem s14737x0_2 : Sum (candidate 14737) 1 341 (-2097) := join (a:=1) (n:=192) (m:=149) (z:=(-298)) (w:=(-1799)) s14737x0_1 s14737x1_2
private theorem p14737x0_1 : Sum (page 14737) 0 32 62505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14737x1_2 : Sum (page 14737) 32 32 (-50340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14737x2_3 : Sum (page 14737) 64 32 (-64254) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14737x1_3 : Sum (page 14737) 32 64 (-114594) := join (a:=32) (n:=32) (m:=32) (z:=(-50340)) (w:=(-64254)) p14737x1_2 p14737x2_3
private theorem p14737x0_3 : Sum (page 14737) 0 96 (-52089) := join (a:=0) (n:=32) (m:=64) (z:=62505) (w:=(-114594)) p14737x0_1 p14737x1_3
private theorem p14737x3_4 : Sum (page 14737) 96 32 45584 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14737x4_5 : Sum (page 14737) 128 32 6765 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14737x3_5 : Sum (page 14737) 96 64 52349 := join (a:=96) (n:=32) (m:=32) (z:=45584) (w:=6765) p14737x3_4 p14737x4_5
private theorem p14737x5_6 : Sum (page 14737) 160 32 2178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14737x6_7 : Sum (page 14737) 192 2 (-4773) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14737x5_7 : Sum (page 14737) 160 34 (-2595) := join (a:=160) (n:=32) (m:=2) (z:=2178) (w:=(-4773)) p14737x5_6 p14737x6_7
private theorem p14737x3_7 : Sum (page 14737) 96 98 49754 := join (a:=96) (n:=64) (m:=34) (z:=52349) (w:=(-2595)) p14737x3_5 p14737x5_7
private theorem p14737x0_7 : Sum (page 14737) 0 194 (-2335) := join (a:=0) (n:=96) (m:=98) (z:=(-52089)) (w:=49754) p14737x0_3 p14737x3_7
private theorem r14737 : Mixed 14737 14738 := rect_one (certify (K:=341) (blocks:=194) (s:=(-2097)) (t:=(-2335)) (by decide +kernel) s14737x0_2 p14737x0_7 (by decide +kernel))
private theorem g14737 : Mixed 14738 14741 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s14741x0_1 : Sum (candidate 14741) 1 192 (-191) := checked (by decide +kernel)
private theorem s14741x1_2 : Sum (candidate 14741) 193 149 (-1797) := checked (by decide +kernel)
private theorem s14741x0_2 : Sum (candidate 14741) 1 341 (-1988) := join (a:=1) (n:=192) (m:=149) (z:=(-191)) (w:=(-1797)) s14741x0_1 s14741x1_2
private theorem p14741x0_1 : Sum (page 14741) 0 32 62469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14741x1_2 : Sum (page 14741) 32 32 (-50333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14741x2_3 : Sum (page 14741) 64 32 (-64328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14741x1_3 : Sum (page 14741) 32 64 (-114661) := join (a:=32) (n:=32) (m:=32) (z:=(-50333)) (w:=(-64328)) p14741x1_2 p14741x2_3
private theorem p14741x0_3 : Sum (page 14741) 0 96 (-52192) := join (a:=0) (n:=32) (m:=64) (z:=62469) (w:=(-114661)) p14741x0_1 p14741x1_3
private theorem p14741x3_4 : Sum (page 14741) 96 32 45606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14741x4_5 : Sum (page 14741) 128 32 6785 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14741x3_5 : Sum (page 14741) 96 64 52391 := join (a:=96) (n:=32) (m:=32) (z:=45606) (w:=6785) p14741x3_4 p14741x4_5
private theorem p14741x5_6 : Sum (page 14741) 160 32 2126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14741x6_7 : Sum (page 14741) 192 2 (-4769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14741x5_7 : Sum (page 14741) 160 34 (-2643) := join (a:=160) (n:=32) (m:=2) (z:=2126) (w:=(-4769)) p14741x5_6 p14741x6_7
private theorem p14741x3_7 : Sum (page 14741) 96 98 49748 := join (a:=96) (n:=64) (m:=34) (z:=52391) (w:=(-2643)) p14741x3_5 p14741x5_7
private theorem p14741x0_7 : Sum (page 14741) 0 194 (-2444) := join (a:=0) (n:=96) (m:=98) (z:=(-52192)) (w:=49748) p14741x0_3 p14741x3_7
private theorem r14741 : Mixed 14741 14742 := rect_one (certify (K:=341) (blocks:=194) (s:=(-1988)) (t:=(-2444)) (by decide +kernel) s14741x0_2 p14741x0_7 (by decide +kernel))
private theorem g14741 : Mixed 14742 14747 := from_sparse (skip_interval (n:=5) (w:=0x2018202e02) (by decide +kernel))
private theorem s14747x0_1 : Sum (candidate 14747) 1 192 (-215) := checked (by decide +kernel)
private theorem s14747x1_2 : Sum (candidate 14747) 193 151 (-1854) := checked (by decide +kernel)
private theorem s14747x0_2 : Sum (candidate 14747) 1 343 (-2069) := join (a:=1) (n:=192) (m:=151) (z:=(-215)) (w:=(-1854)) s14747x0_1 s14747x1_2
private theorem p14747x0_1 : Sum (page 14747) 0 32 62447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14747x1_2 : Sum (page 14747) 32 32 (-50316) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14747x2_3 : Sum (page 14747) 64 32 (-64273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14747x1_3 : Sum (page 14747) 32 64 (-114589) := join (a:=32) (n:=32) (m:=32) (z:=(-50316)) (w:=(-64273)) p14747x1_2 p14747x2_3
private theorem p14747x0_3 : Sum (page 14747) 0 96 (-52142) := join (a:=0) (n:=32) (m:=64) (z:=62447) (w:=(-114589)) p14747x0_1 p14747x1_3
private theorem p14747x3_4 : Sum (page 14747) 96 32 45613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14747x4_5 : Sum (page 14747) 128 32 6741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14747x3_5 : Sum (page 14747) 96 64 52354 := join (a:=96) (n:=32) (m:=32) (z:=45613) (w:=6741) p14747x3_4 p14747x4_5
private theorem p14747x5_6 : Sum (page 14747) 160 32 2195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14747x6_7 : Sum (page 14747) 192 1 1721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14747x5_7 : Sum (page 14747) 160 33 3916 := join (a:=160) (n:=32) (m:=1) (z:=2195) (w:=1721) p14747x5_6 p14747x6_7
private theorem p14747x3_7 : Sum (page 14747) 96 97 56270 := join (a:=96) (n:=64) (m:=33) (z:=52354) (w:=3916) p14747x3_5 p14747x5_7
private theorem p14747x0_7 : Sum (page 14747) 0 193 4128 := join (a:=0) (n:=96) (m:=97) (z:=(-52142)) (w:=56270) p14747x0_3 p14747x3_7
private theorem r14747 : Mixed 14747 14748 := rect_one (certify (K:=343) (blocks:=193) (s:=(-2069)) (t:=4128) (by decide +kernel) s14747x0_2 p14747x0_7 (by decide +kernel))
private theorem g14747 : Mixed 14748 14753 := from_sparse (skip_interval (n:=5) (w:=0x20048085604) (by decide +kernel))
private theorem s14753x0_1 : Sum (candidate 14753) 1 192 (-380) := checked (by decide +kernel)
private theorem s14753x1_2 : Sum (candidate 14753) 193 150 (-1627) := checked (by decide +kernel)
private theorem s14753x0_2 : Sum (candidate 14753) 1 342 (-2007) := join (a:=1) (n:=192) (m:=150) (z:=(-380)) (w:=(-1627)) s14753x0_1 s14753x1_2
private theorem p14753x0_1 : Sum (page 14753) 0 32 62437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14753x1_2 : Sum (page 14753) 32 32 (-50333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14753x2_3 : Sum (page 14753) 64 32 (-64220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14753x1_3 : Sum (page 14753) 32 64 (-114553) := join (a:=32) (n:=32) (m:=32) (z:=(-50333)) (w:=(-64220)) p14753x1_2 p14753x2_3
private theorem p14753x0_3 : Sum (page 14753) 0 96 (-52116) := join (a:=0) (n:=32) (m:=64) (z:=62437) (w:=(-114553)) p14753x0_1 p14753x1_3
private theorem p14753x3_4 : Sum (page 14753) 96 32 45551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14753x4_5 : Sum (page 14753) 128 32 6746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14753x3_5 : Sum (page 14753) 96 64 52297 := join (a:=96) (n:=32) (m:=32) (z:=45551) (w:=6746) p14753x3_4 p14753x4_5
private theorem p14753x5_6 : Sum (page 14753) 160 32 2161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14753x6_7 : Sum (page 14753) 192 1 1718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14753x5_7 : Sum (page 14753) 160 33 3879 := join (a:=160) (n:=32) (m:=1) (z:=2161) (w:=1718) p14753x5_6 p14753x6_7
private theorem p14753x3_7 : Sum (page 14753) 96 97 56176 := join (a:=96) (n:=64) (m:=33) (z:=52297) (w:=3879) p14753x3_5 p14753x5_7
private theorem p14753x0_7 : Sum (page 14753) 0 193 4060 := join (a:=0) (n:=96) (m:=97) (z:=(-52116)) (w:=56176) p14753x0_3 p14753x3_7
private theorem r14753 : Mixed 14753 14754 := rect_one (certify (K:=342) (blocks:=193) (s:=(-2007)) (t:=4060) (by decide +kernel) s14753x0_2 p14753x0_7 (by decide +kernel))
private theorem g14753 : Mixed 14754 14759 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s14759x0_1 : Sum (candidate 14759) 1 192 (-550) := checked (by decide +kernel)
private theorem s14759x1_2 : Sum (candidate 14759) 193 150 (-1542) := checked (by decide +kernel)
private theorem s14759x0_2 : Sum (candidate 14759) 1 342 (-2092) := join (a:=1) (n:=192) (m:=150) (z:=(-550)) (w:=(-1542)) s14759x0_1 s14759x1_2
private theorem p14759x0_1 : Sum (page 14759) 0 32 62384 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14759x1_2 : Sum (page 14759) 32 32 (-50303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14759x2_3 : Sum (page 14759) 64 32 (-64170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14759x1_3 : Sum (page 14759) 32 64 (-114473) := join (a:=32) (n:=32) (m:=32) (z:=(-50303)) (w:=(-64170)) p14759x1_2 p14759x2_3
private theorem p14759x0_3 : Sum (page 14759) 0 96 (-52089) := join (a:=0) (n:=32) (m:=64) (z:=62384) (w:=(-114473)) p14759x0_1 p14759x1_3
private theorem p14759x3_4 : Sum (page 14759) 96 32 45551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14759x4_5 : Sum (page 14759) 128 32 6787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14759x3_5 : Sum (page 14759) 96 64 52338 := join (a:=96) (n:=32) (m:=32) (z:=45551) (w:=6787) p14759x3_4 p14759x4_5
private theorem p14759x5_6 : Sum (page 14759) 160 32 2170 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14759x6_7 : Sum (page 14759) 192 1 1726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14759x5_7 : Sum (page 14759) 160 33 3896 := join (a:=160) (n:=32) (m:=1) (z:=2170) (w:=1726) p14759x5_6 p14759x6_7
private theorem p14759x3_7 : Sum (page 14759) 96 97 56234 := join (a:=96) (n:=64) (m:=33) (z:=52338) (w:=3896) p14759x3_5 p14759x5_7
private theorem p14759x0_7 : Sum (page 14759) 0 193 4145 := join (a:=0) (n:=96) (m:=97) (z:=(-52089)) (w:=56234) p14759x0_3 p14759x3_7
private theorem r14759 : Mixed 14759 14760 := rect_one (certify (K:=342) (blocks:=193) (s:=(-2092)) (t:=4145) (by decide +kernel) s14759x0_2 p14759x0_7 (by decide +kernel))
private theorem g14759 : Mixed 14760 14767 := from_sparse (skip_interval (n:=7) (w:=0x80a04018083a08) (by decide +kernel))
private theorem s14767x0_1 : Sum (candidate 14767) 1 192 (-604) := checked (by decide +kernel)
private theorem s14767x1_2 : Sum (candidate 14767) 193 150 (-1503) := checked (by decide +kernel)
private theorem s14767x0_2 : Sum (candidate 14767) 1 342 (-2107) := join (a:=1) (n:=192) (m:=150) (z:=(-604)) (w:=(-1503)) s14767x0_1 s14767x1_2
private theorem p14767x0_1 : Sum (page 14767) 0 32 62329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14767x1_2 : Sum (page 14767) 32 32 (-50270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14767x2_3 : Sum (page 14767) 64 32 (-64180) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14767x1_3 : Sum (page 14767) 32 64 (-114450) := join (a:=32) (n:=32) (m:=32) (z:=(-50270)) (w:=(-64180)) p14767x1_2 p14767x2_3
private theorem p14767x0_3 : Sum (page 14767) 0 96 (-52121) := join (a:=0) (n:=32) (m:=64) (z:=62329) (w:=(-114450)) p14767x0_1 p14767x1_3
private theorem p14767x3_4 : Sum (page 14767) 96 32 45536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14767x4_5 : Sum (page 14767) 128 32 6773 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14767x3_5 : Sum (page 14767) 96 64 52309 := join (a:=96) (n:=32) (m:=32) (z:=45536) (w:=6773) p14767x3_4 p14767x4_5
private theorem p14767x5_6 : Sum (page 14767) 160 32 2258 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14767x6_7 : Sum (page 14767) 192 1 1714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14767x5_7 : Sum (page 14767) 160 33 3972 := join (a:=160) (n:=32) (m:=1) (z:=2258) (w:=1714) p14767x5_6 p14767x6_7
private theorem p14767x3_7 : Sum (page 14767) 96 97 56281 := join (a:=96) (n:=64) (m:=33) (z:=52309) (w:=3972) p14767x3_5 p14767x5_7
private theorem p14767x0_7 : Sum (page 14767) 0 193 4160 := join (a:=0) (n:=96) (m:=97) (z:=(-52121)) (w:=56281) p14767x0_3 p14767x3_7
private theorem r14767 : Mixed 14767 14768 := rect_one (certify (K:=342) (blocks:=193) (s:=(-2107)) (t:=4160) (by decide +kernel) s14767x0_2 p14767x0_7 (by decide +kernel))
private theorem g14767 : Mixed 14768 14771 := from_sparse (skip_interval (n:=3) (w:=0x83610) (by decide +kernel))
private theorem s14771x0_1 : Sum (candidate 14771) 1 192 (-572) := checked (by decide +kernel)
private theorem s14771x1_2 : Sum (candidate 14771) 193 150 (-1529) := checked (by decide +kernel)
private theorem s14771x0_2 : Sum (candidate 14771) 1 342 (-2101) := join (a:=1) (n:=192) (m:=150) (z:=(-572)) (w:=(-1529)) s14771x0_1 s14771x1_2
private theorem p14771x0_1 : Sum (page 14771) 0 32 62393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14771x1_2 : Sum (page 14771) 32 32 (-50288) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14771x2_3 : Sum (page 14771) 64 32 (-64250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14771x1_3 : Sum (page 14771) 32 64 (-114538) := join (a:=32) (n:=32) (m:=32) (z:=(-50288)) (w:=(-64250)) p14771x1_2 p14771x2_3
private theorem p14771x0_3 : Sum (page 14771) 0 96 (-52145) := join (a:=0) (n:=32) (m:=64) (z:=62393) (w:=(-114538)) p14771x0_1 p14771x1_3
private theorem p14771x3_4 : Sum (page 14771) 96 32 45559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14771x4_5 : Sum (page 14771) 128 32 6757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14771x3_5 : Sum (page 14771) 96 64 52316 := join (a:=96) (n:=32) (m:=32) (z:=45559) (w:=6757) p14771x3_4 p14771x4_5
private theorem p14771x5_6 : Sum (page 14771) 160 32 2277 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14771x6_7 : Sum (page 14771) 192 1 1706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14771x5_7 : Sum (page 14771) 160 33 3983 := join (a:=160) (n:=32) (m:=1) (z:=2277) (w:=1706) p14771x5_6 p14771x6_7
private theorem p14771x3_7 : Sum (page 14771) 96 97 56299 := join (a:=96) (n:=64) (m:=33) (z:=52316) (w:=3983) p14771x3_5 p14771x5_7
private theorem p14771x0_7 : Sum (page 14771) 0 193 4154 := join (a:=0) (n:=96) (m:=97) (z:=(-52145)) (w:=56299) p14771x0_3 p14771x3_7
private theorem r14771 : Mixed 14771 14772 := rect_one (certify (K:=342) (blocks:=193) (s:=(-2101)) (t:=4154) (by decide +kernel) s14771x0_2 p14771x0_7 (by decide +kernel))
private theorem g14771 : Mixed 14772 14779 := from_sparse (skip_interval (n:=7) (w:=0x80e08018081604) (by decide +kernel))
private theorem s14779x0_1 : Sum (candidate 14779) 1 192 (-576) := checked (by decide +kernel)
private theorem s14779x1_2 : Sum (candidate 14779) 193 150 (-1445) := checked (by decide +kernel)
private theorem s14779x0_2 : Sum (candidate 14779) 1 342 (-2021) := join (a:=1) (n:=192) (m:=150) (z:=(-576)) (w:=(-1445)) s14779x0_1 s14779x1_2
private theorem p14779x0_1 : Sum (page 14779) 0 32 62309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14779x1_2 : Sum (page 14779) 32 32 (-50225) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14779x2_3 : Sum (page 14779) 64 32 (-64044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14779x1_3 : Sum (page 14779) 32 64 (-114269) := join (a:=32) (n:=32) (m:=32) (z:=(-50225)) (w:=(-64044)) p14779x1_2 p14779x2_3
private theorem p14779x0_3 : Sum (page 14779) 0 96 (-51960) := join (a:=0) (n:=32) (m:=64) (z:=62309) (w:=(-114269)) p14779x0_1 p14779x1_3
private theorem p14779x3_4 : Sum (page 14779) 96 32 45444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14779x4_5 : Sum (page 14779) 128 32 6731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14779x3_5 : Sum (page 14779) 96 64 52175 := join (a:=96) (n:=32) (m:=32) (z:=45444) (w:=6731) p14779x3_4 p14779x4_5
private theorem p14779x5_6 : Sum (page 14779) 160 32 2147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14779x6_7 : Sum (page 14779) 192 1 1712 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14779x5_7 : Sum (page 14779) 160 33 3859 := join (a:=160) (n:=32) (m:=1) (z:=2147) (w:=1712) p14779x5_6 p14779x6_7
private theorem p14779x3_7 : Sum (page 14779) 96 97 56034 := join (a:=96) (n:=64) (m:=33) (z:=52175) (w:=3859) p14779x3_5 p14779x5_7
private theorem p14779x0_7 : Sum (page 14779) 0 193 4074 := join (a:=0) (n:=96) (m:=97) (z:=(-51960)) (w:=56034) p14779x0_3 p14779x3_7
private theorem r14779 : Mixed 14779 14780 := rect_one (certify (K:=342) (blocks:=193) (s:=(-2021)) (t:=4074) (by decide +kernel) s14779x0_2 p14779x0_7 (by decide +kernel))
private theorem g14779 : Mixed 14780 14783 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s14783x0_1 : Sum (candidate 14783) 1 192 (-619) := checked (by decide +kernel)
private theorem s14783x1_2 : Sum (candidate 14783) 193 150 (-1468) := checked (by decide +kernel)
private theorem s14783x0_2 : Sum (candidate 14783) 1 342 (-2087) := join (a:=1) (n:=192) (m:=150) (z:=(-619)) (w:=(-1468)) s14783x0_1 s14783x1_2
private theorem p14783x0_1 : Sum (page 14783) 0 32 62387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14783x1_2 : Sum (page 14783) 32 32 (-50220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14783x2_3 : Sum (page 14783) 64 32 (-64155) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14783x1_3 : Sum (page 14783) 32 64 (-114375) := join (a:=32) (n:=32) (m:=32) (z:=(-50220)) (w:=(-64155)) p14783x1_2 p14783x2_3
private theorem p14783x0_3 : Sum (page 14783) 0 96 (-51988) := join (a:=0) (n:=32) (m:=64) (z:=62387) (w:=(-114375)) p14783x0_1 p14783x1_3
private theorem p14783x3_4 : Sum (page 14783) 96 32 45497 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14783x4_5 : Sum (page 14783) 128 32 6758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14783x3_5 : Sum (page 14783) 96 64 52255 := join (a:=96) (n:=32) (m:=32) (z:=45497) (w:=6758) p14783x3_4 p14783x4_5
private theorem p14783x5_6 : Sum (page 14783) 160 32 2155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14783x6_7 : Sum (page 14783) 192 1 1718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14783x5_7 : Sum (page 14783) 160 33 3873 := join (a:=160) (n:=32) (m:=1) (z:=2155) (w:=1718) p14783x5_6 p14783x6_7
private theorem p14783x3_7 : Sum (page 14783) 96 97 56128 := join (a:=96) (n:=64) (m:=33) (z:=52255) (w:=3873) p14783x3_5 p14783x5_7
private theorem p14783x0_7 : Sum (page 14783) 0 193 4140 := join (a:=0) (n:=96) (m:=97) (z:=(-51988)) (w:=56128) p14783x0_3 p14783x3_7
private theorem r14783 : Mixed 14783 14784 := rect_one (certify (K:=342) (blocks:=193) (s:=(-2087)) (t:=4140) (by decide +kernel) s14783x0_2 p14783x0_7 (by decide +kernel))
private theorem g14783 : Mixed 14784 14797 := from_sparse (skip_interval (n:=13) (w:=0x4028080608038082e04048080a40) (by decide +kernel))
private theorem s14797x0_1 : Sum (candidate 14797) 1 192 (-635) := checked (by decide +kernel)
private theorem s14797x1_2 : Sum (candidate 14797) 193 149 (-1470) := checked (by decide +kernel)
private theorem s14797x0_2 : Sum (candidate 14797) 1 341 (-2105) := join (a:=1) (n:=192) (m:=149) (z:=(-635)) (w:=(-1470)) s14797x0_1 s14797x1_2
private theorem p14797x0_1 : Sum (page 14797) 0 32 62244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14797x1_2 : Sum (page 14797) 32 32 (-50157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14797x2_3 : Sum (page 14797) 64 32 (-63982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14797x1_3 : Sum (page 14797) 32 64 (-114139) := join (a:=32) (n:=32) (m:=32) (z:=(-50157)) (w:=(-63982)) p14797x1_2 p14797x2_3
private theorem p14797x0_3 : Sum (page 14797) 0 96 (-51895) := join (a:=0) (n:=32) (m:=64) (z:=62244) (w:=(-114139)) p14797x0_1 p14797x1_3
private theorem p14797x3_4 : Sum (page 14797) 96 32 45434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14797x4_5 : Sum (page 14797) 128 32 6744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14797x3_5 : Sum (page 14797) 96 64 52178 := join (a:=96) (n:=32) (m:=32) (z:=45434) (w:=6744) p14797x3_4 p14797x4_5
private theorem p14797x5_6 : Sum (page 14797) 160 32 2152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14797x6_7 : Sum (page 14797) 192 1 1717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14797x5_7 : Sum (page 14797) 160 33 3869 := join (a:=160) (n:=32) (m:=1) (z:=2152) (w:=1717) p14797x5_6 p14797x6_7
private theorem p14797x3_7 : Sum (page 14797) 96 97 56047 := join (a:=96) (n:=64) (m:=33) (z:=52178) (w:=3869) p14797x3_5 p14797x5_7
private theorem p14797x0_7 : Sum (page 14797) 0 193 4152 := join (a:=0) (n:=96) (m:=97) (z:=(-51895)) (w:=56047) p14797x0_3 p14797x3_7
private theorem r14797 : Mixed 14797 14798 := rect_one (certify (K:=341) (blocks:=193) (s:=(-2105)) (t:=4152) (by decide +kernel) s14797x0_2 p14797x0_7 (by decide +kernel))
private theorem g14797 : Mixed 14798 14813 := from_sparse (skip_interval (n:=15) (w:=0x1006021d8201a0204810e202148400602) (by decide +kernel))
private theorem s14813x0_1 : Sum (candidate 14813) 1 192 (-529) := checked (by decide +kernel)
private theorem s14813x1_2 : Sum (candidate 14813) 193 149 (-1678) := checked (by decide +kernel)
private theorem s14813x0_2 : Sum (candidate 14813) 1 341 (-2207) := join (a:=1) (n:=192) (m:=149) (z:=(-529)) (w:=(-1678)) s14813x0_1 s14813x1_2
private theorem p14813x0_1 : Sum (page 14813) 0 32 62142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14813x1_2 : Sum (page 14813) 32 32 (-50023) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14813x2_3 : Sum (page 14813) 64 32 (-63956) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14813x1_3 : Sum (page 14813) 32 64 (-113979) := join (a:=32) (n:=32) (m:=32) (z:=(-50023)) (w:=(-63956)) p14813x1_2 p14813x2_3
private theorem p14813x0_3 : Sum (page 14813) 0 96 (-51837) := join (a:=0) (n:=32) (m:=64) (z:=62142) (w:=(-113979)) p14813x0_1 p14813x1_3
private theorem p14813x3_4 : Sum (page 14813) 96 32 45443 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14813x4_5 : Sum (page 14813) 128 32 6733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14813x3_5 : Sum (page 14813) 96 64 52176 := join (a:=96) (n:=32) (m:=32) (z:=45443) (w:=6733) p14813x3_4 p14813x4_5
private theorem p14813x5_6 : Sum (page 14813) 160 32 2219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14813x6_7 : Sum (page 14813) 192 1 1696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14813x5_7 : Sum (page 14813) 160 33 3915 := join (a:=160) (n:=32) (m:=1) (z:=2219) (w:=1696) p14813x5_6 p14813x6_7
private theorem p14813x3_7 : Sum (page 14813) 96 97 56091 := join (a:=96) (n:=64) (m:=33) (z:=52176) (w:=3915) p14813x3_5 p14813x5_7
private theorem p14813x0_7 : Sum (page 14813) 0 193 4254 := join (a:=0) (n:=96) (m:=97) (z:=(-51837)) (w:=56091) p14813x0_3 p14813x3_7
private theorem r14813 : Mixed 14813 14814 := rect_one (certify (K:=341) (blocks:=193) (s:=(-2207)) (t:=4254) (by decide +kernel) s14813x0_2 p14813x0_7 (by decide +kernel))
private theorem g14813 : Mixed 14814 14821 := from_sparse (skip_interval (n:=7) (w:=0x100e02018800a02) (by decide +kernel))
private theorem s14821x0_1 : Sum (candidate 14821) 1 192 (-644) := checked (by decide +kernel)
private theorem s14821x1_2 : Sum (candidate 14821) 193 149 (-1445) := checked (by decide +kernel)
private theorem s14821x0_2 : Sum (candidate 14821) 1 341 (-2089) := join (a:=1) (n:=192) (m:=149) (z:=(-644)) (w:=(-1445)) s14821x0_1 s14821x1_2
private theorem p14821x0_1 : Sum (page 14821) 0 32 62137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14821x1_2 : Sum (page 14821) 32 32 (-50082) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14821x2_3 : Sum (page 14821) 64 32 (-63921) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14821x1_3 : Sum (page 14821) 32 64 (-114003) := join (a:=32) (n:=32) (m:=32) (z:=(-50082)) (w:=(-63921)) p14821x1_2 p14821x2_3
private theorem p14821x0_3 : Sum (page 14821) 0 96 (-51866) := join (a:=0) (n:=32) (m:=64) (z:=62137) (w:=(-114003)) p14821x0_1 p14821x1_3
private theorem p14821x3_4 : Sum (page 14821) 96 32 45378 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14821x4_5 : Sum (page 14821) 128 32 6759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14821x3_5 : Sum (page 14821) 96 64 52137 := join (a:=96) (n:=32) (m:=32) (z:=45378) (w:=6759) p14821x3_4 p14821x4_5
private theorem p14821x5_6 : Sum (page 14821) 160 32 2161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14821x6_7 : Sum (page 14821) 192 1 1704 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14821x5_7 : Sum (page 14821) 160 33 3865 := join (a:=160) (n:=32) (m:=1) (z:=2161) (w:=1704) p14821x5_6 p14821x6_7
private theorem p14821x3_7 : Sum (page 14821) 96 97 56002 := join (a:=96) (n:=64) (m:=33) (z:=52137) (w:=3865) p14821x3_5 p14821x5_7
private theorem p14821x0_7 : Sum (page 14821) 0 193 4136 := join (a:=0) (n:=96) (m:=97) (z:=(-51866)) (w:=56002) p14821x0_3 p14821x3_7
private theorem r14821 : Mixed 14821 14822 := rect_one (certify (K:=341) (blocks:=193) (s:=(-2089)) (t:=4136) (by decide +kernel) s14821x0_2 p14821x0_7 (by decide +kernel))
private theorem g14821 : Mixed 14822 14827 := from_sparse (skip_interval (n:=5) (w:=0x20c8207a02) (by decide +kernel))
private theorem s14827x0_1 : Sum (candidate 14827) 1 192 (-658) := checked (by decide +kernel)
private theorem s14827x1_2 : Sum (candidate 14827) 193 149 (-1299) := checked (by decide +kernel)
private theorem s14827x0_2 : Sum (candidate 14827) 1 341 (-1957) := join (a:=1) (n:=192) (m:=149) (z:=(-658)) (w:=(-1299)) s14827x0_1 s14827x1_2
private theorem p14827x0_1 : Sum (page 14827) 0 32 62085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14827x1_2 : Sum (page 14827) 32 32 (-50108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14827x2_3 : Sum (page 14827) 64 32 (-63964) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14827x1_3 : Sum (page 14827) 32 64 (-114072) := join (a:=32) (n:=32) (m:=32) (z:=(-50108)) (w:=(-63964)) p14827x1_2 p14827x2_3
private theorem p14827x0_3 : Sum (page 14827) 0 96 (-51987) := join (a:=0) (n:=32) (m:=64) (z:=62085) (w:=(-114072)) p14827x0_1 p14827x1_3
private theorem p14827x3_4 : Sum (page 14827) 96 32 45360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14827x4_5 : Sum (page 14827) 128 32 6711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14827x3_5 : Sum (page 14827) 96 64 52071 := join (a:=96) (n:=32) (m:=32) (z:=45360) (w:=6711) p14827x3_4 p14827x4_5
private theorem p14827x5_6 : Sum (page 14827) 160 32 2206 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14827x6_7 : Sum (page 14827) 192 1 1714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14827x5_7 : Sum (page 14827) 160 33 3920 := join (a:=160) (n:=32) (m:=1) (z:=2206) (w:=1714) p14827x5_6 p14827x6_7
private theorem p14827x3_7 : Sum (page 14827) 96 97 55991 := join (a:=96) (n:=64) (m:=33) (z:=52071) (w:=3920) p14827x3_5 p14827x5_7
private theorem p14827x0_7 : Sum (page 14827) 0 193 4004 := join (a:=0) (n:=96) (m:=97) (z:=(-51987)) (w:=55991) p14827x0_3 p14827x3_7
private theorem r14827 : Mixed 14827 14828 := rect_one (certify (K:=341) (blocks:=193) (s:=(-1957)) (t:=4004) (by decide +kernel) s14827x0_2 p14827x0_7 (by decide +kernel))
private theorem g14827 : Mixed 14828 14831 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s14831x0_1 : Sum (candidate 14831) 1 192 (-671) := checked (by decide +kernel)
private theorem s14831x1_2 : Sum (candidate 14831) 193 149 (-1358) := checked (by decide +kernel)
private theorem s14831x0_2 : Sum (candidate 14831) 1 341 (-2029) := join (a:=1) (n:=192) (m:=149) (z:=(-671)) (w:=(-1358)) s14831x0_1 s14831x1_2
private theorem p14831x0_1 : Sum (page 14831) 0 32 62121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14831x1_2 : Sum (page 14831) 32 32 (-50063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14831x2_3 : Sum (page 14831) 64 32 (-63916) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14831x1_3 : Sum (page 14831) 32 64 (-113979) := join (a:=32) (n:=32) (m:=32) (z:=(-50063)) (w:=(-63916)) p14831x1_2 p14831x2_3
private theorem p14831x0_3 : Sum (page 14831) 0 96 (-51858) := join (a:=0) (n:=32) (m:=64) (z:=62121) (w:=(-113979)) p14831x0_1 p14831x1_3
private theorem p14831x3_4 : Sum (page 14831) 96 32 45389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14831x4_5 : Sum (page 14831) 128 32 6699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14831x3_5 : Sum (page 14831) 96 64 52088 := join (a:=96) (n:=32) (m:=32) (z:=45389) (w:=6699) p14831x3_4 p14831x4_5
private theorem p14831x5_6 : Sum (page 14831) 160 32 2131 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14831x6_7 : Sum (page 14831) 192 1 1715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14831x5_7 : Sum (page 14831) 160 33 3846 := join (a:=160) (n:=32) (m:=1) (z:=2131) (w:=1715) p14831x5_6 p14831x6_7
private theorem p14831x3_7 : Sum (page 14831) 96 97 55934 := join (a:=96) (n:=64) (m:=33) (z:=52088) (w:=3846) p14831x3_5 p14831x5_7
private theorem p14831x0_7 : Sum (page 14831) 0 193 4076 := join (a:=0) (n:=96) (m:=97) (z:=(-51858)) (w:=55934) p14831x0_3 p14831x3_7
private theorem r14831 : Mixed 14831 14832 := rect_one (certify (K:=341) (blocks:=193) (s:=(-2029)) (t:=4076) (by decide +kernel) s14831x0_2 p14831x0_7 (by decide +kernel))
private theorem g14831 : Mixed 14832 14843 := from_sparse (skip_interval (n:=11) (w:=0x81208058084a04018080e10) (by decide +kernel))
private theorem s14843x0_1 : Sum (candidate 14843) 1 192 (-845) := checked (by decide +kernel)
private theorem s14843x1_2 : Sum (candidate 14843) 193 148 (-1204) := checked (by decide +kernel)
private theorem s14843x0_2 : Sum (candidate 14843) 1 340 (-2049) := join (a:=1) (n:=192) (m:=148) (z:=(-845)) (w:=(-1204)) s14843x0_1 s14843x1_2
private theorem p14843x0_1 : Sum (page 14843) 0 32 62005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14843x1_2 : Sum (page 14843) 32 32 (-50013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14843x2_3 : Sum (page 14843) 64 32 (-63829) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14843x1_3 : Sum (page 14843) 32 64 (-113842) := join (a:=32) (n:=32) (m:=32) (z:=(-50013)) (w:=(-63829)) p14843x1_2 p14843x2_3
private theorem p14843x0_3 : Sum (page 14843) 0 96 (-51837) := join (a:=0) (n:=32) (m:=64) (z:=62005) (w:=(-113842)) p14843x0_1 p14843x1_3
private theorem p14843x3_4 : Sum (page 14843) 96 32 45271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14843x4_5 : Sum (page 14843) 128 32 6732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14843x3_5 : Sum (page 14843) 96 64 52003 := join (a:=96) (n:=32) (m:=32) (z:=45271) (w:=6732) p14843x3_4 p14843x4_5
private theorem p14843x5_6 : Sum (page 14843) 160 32 2207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14843x6_7 : Sum (page 14843) 192 1 1717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14843x5_7 : Sum (page 14843) 160 33 3924 := join (a:=160) (n:=32) (m:=1) (z:=2207) (w:=1717) p14843x5_6 p14843x6_7
private theorem p14843x3_7 : Sum (page 14843) 96 97 55927 := join (a:=96) (n:=64) (m:=33) (z:=52003) (w:=3924) p14843x3_5 p14843x5_7
private theorem p14843x0_7 : Sum (page 14843) 0 193 4090 := join (a:=0) (n:=96) (m:=97) (z:=(-51837)) (w:=55927) p14843x0_3 p14843x3_7
private theorem r14843 : Mixed 14843 14844 := rect_one (certify (K:=340) (blocks:=193) (s:=(-2049)) (t:=4090) (by decide +kernel) s14843x0_2 p14843x0_7 (by decide +kernel))
private theorem g14843 : Mixed 14844 14851 := from_sparse (skip_interval (n:=7) (w:=0x83e1d018080a04) (by decide +kernel))
private theorem s14851x0_1 : Sum (candidate 14851) 1 192 (-879) := checked (by decide +kernel)
private theorem s14851x1_2 : Sum (candidate 14851) 193 148 (-1194) := checked (by decide +kernel)
private theorem s14851x0_2 : Sum (candidate 14851) 1 340 (-2073) := join (a:=1) (n:=192) (m:=148) (z:=(-879)) (w:=(-1194)) s14851x0_1 s14851x1_2
private theorem p14851x0_1 : Sum (page 14851) 0 32 62091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14851x1_2 : Sum (page 14851) 32 32 (-50018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14851x2_3 : Sum (page 14851) 64 32 (-63876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14851x1_3 : Sum (page 14851) 32 64 (-113894) := join (a:=32) (n:=32) (m:=32) (z:=(-50018)) (w:=(-63876)) p14851x1_2 p14851x2_3
private theorem p14851x0_3 : Sum (page 14851) 0 96 (-51803) := join (a:=0) (n:=32) (m:=64) (z:=62091) (w:=(-113894)) p14851x0_1 p14851x1_3
private theorem p14851x3_4 : Sum (page 14851) 96 32 45287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14851x4_5 : Sum (page 14851) 128 32 6705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14851x3_5 : Sum (page 14851) 96 64 51992 := join (a:=96) (n:=32) (m:=32) (z:=45287) (w:=6705) p14851x3_4 p14851x4_5
private theorem p14851x5_6 : Sum (page 14851) 160 32 2226 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14851x6_7 : Sum (page 14851) 192 1 1699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14851x5_7 : Sum (page 14851) 160 33 3925 := join (a:=160) (n:=32) (m:=1) (z:=2226) (w:=1699) p14851x5_6 p14851x6_7
private theorem p14851x3_7 : Sum (page 14851) 96 97 55917 := join (a:=96) (n:=64) (m:=33) (z:=51992) (w:=3925) p14851x3_5 p14851x5_7
private theorem p14851x0_7 : Sum (page 14851) 0 193 4114 := join (a:=0) (n:=96) (m:=97) (z:=(-51803)) (w:=55917) p14851x0_3 p14851x3_7
private theorem r14851 : Mixed 14851 14852 := rect_one (certify (K:=340) (blocks:=193) (s:=(-2073)) (t:=4114) (by decide +kernel) s14851x0_2 p14851x0_7 (by decide +kernel))
private theorem g14851 : Mixed 14852 14867 := from_sparse (skip_interval (n:=15) (w:=0x806102c8080e0404808a608028080604) (by decide +kernel))
private theorem s14867x0_1 : Sum (candidate 14867) 1 192 (-679) := checked (by decide +kernel)
private theorem s14867x1_2 : Sum (candidate 14867) 193 148 (-1315) := checked (by decide +kernel)
private theorem s14867x0_2 : Sum (candidate 14867) 1 340 (-1994) := join (a:=1) (n:=192) (m:=148) (z:=(-679)) (w:=(-1315)) s14867x0_1 s14867x1_2
private theorem p14867x0_1 : Sum (page 14867) 0 32 61969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14867x1_2 : Sum (page 14867) 32 32 (-49936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14867x2_3 : Sum (page 14867) 64 32 (-63766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14867x1_3 : Sum (page 14867) 32 64 (-113702) := join (a:=32) (n:=32) (m:=32) (z:=(-49936)) (w:=(-63766)) p14867x1_2 p14867x2_3
private theorem p14867x0_3 : Sum (page 14867) 0 96 (-51733) := join (a:=0) (n:=32) (m:=64) (z:=61969) (w:=(-113702)) p14867x0_1 p14867x1_3
private theorem p14867x3_4 : Sum (page 14867) 96 32 45179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14867x4_5 : Sum (page 14867) 128 32 6694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14867x3_5 : Sum (page 14867) 96 64 51873 := join (a:=96) (n:=32) (m:=32) (z:=45179) (w:=6694) p14867x3_4 p14867x4_5
private theorem p14867x5_6 : Sum (page 14867) 160 32 2188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14867x6_7 : Sum (page 14867) 192 1 1707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14867x5_7 : Sum (page 14867) 160 33 3895 := join (a:=160) (n:=32) (m:=1) (z:=2188) (w:=1707) p14867x5_6 p14867x6_7
private theorem p14867x3_7 : Sum (page 14867) 96 97 55768 := join (a:=96) (n:=64) (m:=33) (z:=51873) (w:=3895) p14867x3_5 p14867x5_7
private theorem p14867x0_7 : Sum (page 14867) 0 193 4035 := join (a:=0) (n:=96) (m:=97) (z:=(-51733)) (w:=55768) p14867x0_3 p14867x3_7
private theorem r14867 : Mixed 14867 14868 := rect_one (certify (K:=340) (blocks:=193) (s:=(-1994)) (t:=4035) (by decide +kernel) s14867x0_2 p14867x0_7 (by decide +kernel))
private theorem g14867 : Mixed 14868 14869 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s14869x0_1 : Sum (candidate 14869) 1 192 (-688) := checked (by decide +kernel)
private theorem s14869x1_2 : Sum (candidate 14869) 193 148 (-1276) := checked (by decide +kernel)
private theorem s14869x0_2 : Sum (candidate 14869) 1 340 (-1964) := join (a:=1) (n:=192) (m:=148) (z:=(-688)) (w:=(-1276)) s14869x0_1 s14869x1_2
private theorem p14869x0_1 : Sum (page 14869) 0 32 62010 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14869x1_2 : Sum (page 14869) 32 32 (-49928) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14869x2_3 : Sum (page 14869) 64 32 (-63807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14869x1_3 : Sum (page 14869) 32 64 (-113735) := join (a:=32) (n:=32) (m:=32) (z:=(-49928)) (w:=(-63807)) p14869x1_2 p14869x2_3
private theorem p14869x0_3 : Sum (page 14869) 0 96 (-51725) := join (a:=0) (n:=32) (m:=64) (z:=62010) (w:=(-113735)) p14869x0_1 p14869x1_3
private theorem p14869x3_4 : Sum (page 14869) 96 32 45176 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14869x4_5 : Sum (page 14869) 128 32 6665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14869x3_5 : Sum (page 14869) 96 64 51841 := join (a:=96) (n:=32) (m:=32) (z:=45176) (w:=6665) p14869x3_4 p14869x4_5
private theorem p14869x5_6 : Sum (page 14869) 160 32 2181 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14869x6_7 : Sum (page 14869) 192 1 1708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14869x5_7 : Sum (page 14869) 160 33 3889 := join (a:=160) (n:=32) (m:=1) (z:=2181) (w:=1708) p14869x5_6 p14869x6_7
private theorem p14869x3_7 : Sum (page 14869) 96 97 55730 := join (a:=96) (n:=64) (m:=33) (z:=51841) (w:=3889) p14869x3_5 p14869x5_7
private theorem p14869x0_7 : Sum (page 14869) 0 193 4005 := join (a:=0) (n:=96) (m:=97) (z:=(-51725)) (w:=55730) p14869x0_3 p14869x3_7
private theorem r14869 : Mixed 14869 14870 := rect_one (certify (K:=340) (blocks:=193) (s:=(-1964)) (t:=4005) (by decide +kernel) s14869x0_2 p14869x0_7 (by decide +kernel))
private theorem g14869 : Mixed 14870 14879 := from_sparse (skip_interval (n:=9) (w:=0x20d810ee02358200602) (by decide +kernel))
private theorem s14879x0_1 : Sum (candidate 14879) 1 192 (-863) := checked (by decide +kernel)
private theorem s14879x1_2 : Sum (candidate 14879) 193 148 (-1397) := checked (by decide +kernel)
private theorem s14879x0_2 : Sum (candidate 14879) 1 340 (-2260) := join (a:=1) (n:=192) (m:=148) (z:=(-863)) (w:=(-1397)) s14879x0_1 s14879x1_2
private theorem p14879x0_1 : Sum (page 14879) 0 32 61959 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14879x1_2 : Sum (page 14879) 32 32 (-49919) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14879x2_3 : Sum (page 14879) 64 32 (-63659) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14879x1_3 : Sum (page 14879) 32 64 (-113578) := join (a:=32) (n:=32) (m:=32) (z:=(-49919)) (w:=(-63659)) p14879x1_2 p14879x2_3
private theorem p14879x0_3 : Sum (page 14879) 0 96 (-51619) := join (a:=0) (n:=32) (m:=64) (z:=61959) (w:=(-113578)) p14879x0_1 p14879x1_3
private theorem p14879x3_4 : Sum (page 14879) 96 32 45274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14879x4_5 : Sum (page 14879) 128 32 6745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14879x3_5 : Sum (page 14879) 96 64 52019 := join (a:=96) (n:=32) (m:=32) (z:=45274) (w:=6745) p14879x3_4 p14879x4_5
private theorem p14879x5_6 : Sum (page 14879) 160 32 2196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14879x6_7 : Sum (page 14879) 192 1 1705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14879x5_7 : Sum (page 14879) 160 33 3901 := join (a:=160) (n:=32) (m:=1) (z:=2196) (w:=1705) p14879x5_6 p14879x6_7
private theorem p14879x3_7 : Sum (page 14879) 96 97 55920 := join (a:=96) (n:=64) (m:=33) (z:=52019) (w:=3901) p14879x3_5 p14879x5_7
private theorem p14879x0_7 : Sum (page 14879) 0 193 4301 := join (a:=0) (n:=96) (m:=97) (z:=(-51619)) (w:=55920) p14879x0_3 p14879x3_7
private theorem r14879 : Mixed 14879 14880 := rect_one (certify (K:=340) (blocks:=193) (s:=(-2260)) (t:=4301) (by decide +kernel) s14879x0_2 p14879x0_7 (by decide +kernel))
private theorem g14879 : Mixed 14880 14887 := from_sparse (skip_interval (n:=7) (w:=0x80a04018082e20) (by decide +kernel))
private theorem s14887x0_1 : Sum (candidate 14887) 1 192 (-716) := checked (by decide +kernel)
private theorem s14887x1_2 : Sum (candidate 14887) 193 147 (-1311) := checked (by decide +kernel)
private theorem s14887x0_2 : Sum (candidate 14887) 1 339 (-2027) := join (a:=1) (n:=192) (m:=147) (z:=(-716)) (w:=(-1311)) s14887x0_1 s14887x1_2
private theorem p14887x0_1 : Sum (page 14887) 0 32 61887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14887x1_2 : Sum (page 14887) 32 32 (-49845) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14887x2_3 : Sum (page 14887) 64 32 (-63726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14887x1_3 : Sum (page 14887) 32 64 (-113571) := join (a:=32) (n:=32) (m:=32) (z:=(-49845)) (w:=(-63726)) p14887x1_2 p14887x2_3
private theorem p14887x0_3 : Sum (page 14887) 0 96 (-51684) := join (a:=0) (n:=32) (m:=64) (z:=61887) (w:=(-113571)) p14887x0_1 p14887x1_3
private theorem p14887x3_4 : Sum (page 14887) 96 32 45155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14887x4_5 : Sum (page 14887) 128 32 6654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14887x3_5 : Sum (page 14887) 96 64 51809 := join (a:=96) (n:=32) (m:=32) (z:=45155) (w:=6654) p14887x3_4 p14887x4_5
private theorem p14887x5_6 : Sum (page 14887) 160 32 2219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14887x6_7 : Sum (page 14887) 192 1 1718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14887x5_7 : Sum (page 14887) 160 33 3937 := join (a:=160) (n:=32) (m:=1) (z:=2219) (w:=1718) p14887x5_6 p14887x6_7
private theorem p14887x3_7 : Sum (page 14887) 96 97 55746 := join (a:=96) (n:=64) (m:=33) (z:=51809) (w:=3937) p14887x3_5 p14887x5_7
private theorem p14887x0_7 : Sum (page 14887) 0 193 4062 := join (a:=0) (n:=96) (m:=97) (z:=(-51684)) (w:=55746) p14887x0_3 p14887x3_7
private theorem r14887 : Mixed 14887 14888 := rect_one (certify (K:=339) (blocks:=193) (s:=(-2027)) (t:=4062) (by decide +kernel) s14887x0_2 p14887x0_7 (by decide +kernel))
private theorem g14887 : Mixed 14888 14891 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s14891x0_1 : Sum (candidate 14891) 1 192 (-764) := checked (by decide +kernel)
private theorem s14891x1_2 : Sum (candidate 14891) 193 147 (-1194) := checked (by decide +kernel)
private theorem s14891x0_2 : Sum (candidate 14891) 1 339 (-1958) := join (a:=1) (n:=192) (m:=147) (z:=(-764)) (w:=(-1194)) s14891x0_1 s14891x1_2
private theorem p14891x0_1 : Sum (page 14891) 0 32 61842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14891x1_2 : Sum (page 14891) 32 32 (-49862) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14891x2_3 : Sum (page 14891) 64 32 (-63731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14891x1_3 : Sum (page 14891) 32 64 (-113593) := join (a:=32) (n:=32) (m:=32) (z:=(-49862)) (w:=(-63731)) p14891x1_2 p14891x2_3
private theorem p14891x0_3 : Sum (page 14891) 0 96 (-51751) := join (a:=0) (n:=32) (m:=64) (z:=61842) (w:=(-113593)) p14891x0_1 p14891x1_3
private theorem p14891x3_4 : Sum (page 14891) 96 32 45115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14891x4_5 : Sum (page 14891) 128 32 6686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14891x3_5 : Sum (page 14891) 96 64 51801 := join (a:=96) (n:=32) (m:=32) (z:=45115) (w:=6686) p14891x3_4 p14891x4_5
private theorem p14891x5_6 : Sum (page 14891) 160 32 2250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14891x6_7 : Sum (page 14891) 192 1 1693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14891x5_7 : Sum (page 14891) 160 33 3943 := join (a:=160) (n:=32) (m:=1) (z:=2250) (w:=1693) p14891x5_6 p14891x6_7
private theorem p14891x3_7 : Sum (page 14891) 96 97 55744 := join (a:=96) (n:=64) (m:=33) (z:=51801) (w:=3943) p14891x3_5 p14891x5_7
private theorem p14891x0_7 : Sum (page 14891) 0 193 3993 := join (a:=0) (n:=96) (m:=97) (z:=(-51751)) (w:=55744) p14891x0_3 p14891x3_7
private theorem r14891 : Mixed 14891 14892 := rect_one (certify (K:=339) (blocks:=193) (s:=(-1958)) (t:=3993) (by decide +kernel) s14891x0_2 p14891x0_7 (by decide +kernel))
private theorem g14891 : Mixed 14892 14897 := from_sparse (skip_interval (n:=5) (w:=0x10048086a04) (by decide +kernel))
private theorem s14897x0_1 : Sum (candidate 14897) 1 192 (-1007) := checked (by decide +kernel)
private theorem s14897x1_2 : Sum (candidate 14897) 193 147 (-1078) := checked (by decide +kernel)
private theorem s14897x0_2 : Sum (candidate 14897) 1 339 (-2085) := join (a:=1) (n:=192) (m:=147) (z:=(-1007)) (w:=(-1078)) s14897x0_1 s14897x1_2
private theorem p14897x0_1 : Sum (page 14897) 0 32 61818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14897x1_2 : Sum (page 14897) 32 32 (-49802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14897x2_3 : Sum (page 14897) 64 32 (-63529) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14897x1_3 : Sum (page 14897) 32 64 (-113331) := join (a:=32) (n:=32) (m:=32) (z:=(-49802)) (w:=(-63529)) p14897x1_2 p14897x2_3
private theorem p14897x0_3 : Sum (page 14897) 0 96 (-51513) := join (a:=0) (n:=32) (m:=64) (z:=61818) (w:=(-113331)) p14897x0_1 p14897x1_3
private theorem p14897x3_4 : Sum (page 14897) 96 32 45133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14897x4_5 : Sum (page 14897) 128 32 6646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14897x3_5 : Sum (page 14897) 96 64 51779 := join (a:=96) (n:=32) (m:=32) (z:=45133) (w:=6646) p14897x3_4 p14897x4_5
private theorem p14897x5_6 : Sum (page 14897) 160 32 2153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14897x6_7 : Sum (page 14897) 192 1 1701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14897x5_7 : Sum (page 14897) 160 33 3854 := join (a:=160) (n:=32) (m:=1) (z:=2153) (w:=1701) p14897x5_6 p14897x6_7
private theorem p14897x3_7 : Sum (page 14897) 96 97 55633 := join (a:=96) (n:=64) (m:=33) (z:=51779) (w:=3854) p14897x3_5 p14897x5_7
private theorem p14897x0_7 : Sum (page 14897) 0 193 4120 := join (a:=0) (n:=96) (m:=97) (z:=(-51513)) (w:=55633) p14897x0_3 p14897x3_7
private theorem r14897 : Mixed 14897 14898 := rect_one (certify (K:=339) (blocks:=193) (s:=(-2085)) (t:=4120) (by decide +kernel) s14897x0_2 p14897x0_7 (by decide +kernel))
private theorem g14897 : Mixed 14898 14923 := from_sparse (skip_interval (n:=25) (w:=0x2158200602038100a02049001a02088100602028200e02018105e02) (by decide +kernel))
private theorem s14923x0_1 : Sum (candidate 14923) 1 192 (-833) := checked (by decide +kernel)
private theorem s14923x1_2 : Sum (candidate 14923) 193 148 (-1185) := checked (by decide +kernel)
private theorem s14923x0_2 : Sum (candidate 14923) 1 340 (-2018) := join (a:=1) (n:=192) (m:=148) (z:=(-833)) (w:=(-1185)) s14923x0_1 s14923x1_2
private theorem p14923x0_1 : Sum (page 14923) 0 32 61716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14923x1_2 : Sum (page 14923) 32 32 (-49740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14923x2_3 : Sum (page 14923) 64 32 (-63506) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14923x1_3 : Sum (page 14923) 32 64 (-113246) := join (a:=32) (n:=32) (m:=32) (z:=(-49740)) (w:=(-63506)) p14923x1_2 p14923x2_3
private theorem p14923x0_3 : Sum (page 14923) 0 96 (-51530) := join (a:=0) (n:=32) (m:=64) (z:=61716) (w:=(-113246)) p14923x0_1 p14923x1_3
private theorem p14923x3_4 : Sum (page 14923) 96 32 45065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14923x4_5 : Sum (page 14923) 128 32 6617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14923x5_6 : Sum (page 14923) 160 32 2207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14923x4_6 : Sum (page 14923) 128 64 8824 := join (a:=128) (n:=32) (m:=32) (z:=6617) (w:=2207) p14923x4_5 p14923x5_6
private theorem p14923x3_6 : Sum (page 14923) 96 96 53889 := join (a:=96) (n:=32) (m:=64) (z:=45065) (w:=8824) p14923x3_4 p14923x4_6
private theorem p14923x0_6 : Sum (page 14923) 0 192 2359 := join (a:=0) (n:=96) (m:=96) (z:=(-51530)) (w:=53889) p14923x0_3 p14923x3_6
private theorem r14923 : Mixed 14923 14924 := rect_one (certify (K:=340) (blocks:=192) (s:=(-2018)) (t:=2359) (by decide +kernel) s14923x0_2 p14923x0_6 (by decide +kernel))
private theorem g14923 : Mixed 14924 14929 := from_sparse (skip_interval (n:=5) (w:=0x10058080604) (by decide +kernel))
private theorem s14929x0_1 : Sum (candidate 14929) 1 192 (-1012) := checked (by decide +kernel)
private theorem s14929x1_2 : Sum (candidate 14929) 193 148 (-1117) := checked (by decide +kernel)
private theorem s14929x0_2 : Sum (candidate 14929) 1 340 (-2129) := join (a:=1) (n:=192) (m:=148) (z:=(-1012)) (w:=(-1117)) s14929x0_1 s14929x1_2
private theorem p14929x0_1 : Sum (page 14929) 0 32 61726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14929x1_2 : Sum (page 14929) 32 32 (-49729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14929x2_3 : Sum (page 14929) 64 32 (-63493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14929x1_3 : Sum (page 14929) 32 64 (-113222) := join (a:=32) (n:=32) (m:=32) (z:=(-49729)) (w:=(-63493)) p14929x1_2 p14929x2_3
private theorem p14929x0_3 : Sum (page 14929) 0 96 (-51496) := join (a:=0) (n:=32) (m:=64) (z:=61726) (w:=(-113222)) p14929x0_1 p14929x1_3
private theorem p14929x3_4 : Sum (page 14929) 96 32 45057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14929x4_5 : Sum (page 14929) 128 32 6693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14929x5_6 : Sum (page 14929) 160 32 2216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14929x4_6 : Sum (page 14929) 128 64 8909 := join (a:=128) (n:=32) (m:=32) (z:=6693) (w:=2216) p14929x4_5 p14929x5_6
private theorem p14929x3_6 : Sum (page 14929) 96 96 53966 := join (a:=96) (n:=32) (m:=64) (z:=45057) (w:=8909) p14929x3_4 p14929x4_6
private theorem p14929x0_6 : Sum (page 14929) 0 192 2470 := join (a:=0) (n:=96) (m:=96) (z:=(-51496)) (w:=53966) p14929x0_3 p14929x3_6
private theorem r14929 : Mixed 14929 14930 := rect_one (certify (K:=340) (blocks:=192) (s:=(-2129)) (t:=2470) (by decide +kernel) s14929x0_2 p14929x0_6 (by decide +kernel))
private theorem g14929 : Mixed 14930 14939 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02368103602) (by decide +kernel))
private theorem s14939x0_1 : Sum (candidate 14939) 1 192 (-847) := checked (by decide +kernel)
private theorem s14939x1_2 : Sum (candidate 14939) 193 148 (-1119) := checked (by decide +kernel)
private theorem s14939x0_2 : Sum (candidate 14939) 1 340 (-1966) := join (a:=1) (n:=192) (m:=148) (z:=(-847)) (w:=(-1119)) s14939x0_1 s14939x1_2
private theorem p14939x0_1 : Sum (page 14939) 0 32 61647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14939x1_2 : Sum (page 14939) 32 32 (-49664) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14939x2_3 : Sum (page 14939) 64 32 (-63446) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14939x1_3 : Sum (page 14939) 32 64 (-113110) := join (a:=32) (n:=32) (m:=32) (z:=(-49664)) (w:=(-63446)) p14939x1_2 p14939x2_3
private theorem p14939x0_3 : Sum (page 14939) 0 96 (-51463) := join (a:=0) (n:=32) (m:=64) (z:=61647) (w:=(-113110)) p14939x0_1 p14939x1_3
private theorem p14939x3_4 : Sum (page 14939) 96 32 45007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14939x4_5 : Sum (page 14939) 128 32 6619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14939x5_6 : Sum (page 14939) 160 32 2144 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14939x4_6 : Sum (page 14939) 128 64 8763 := join (a:=128) (n:=32) (m:=32) (z:=6619) (w:=2144) p14939x4_5 p14939x5_6
private theorem p14939x3_6 : Sum (page 14939) 96 96 53770 := join (a:=96) (n:=32) (m:=64) (z:=45007) (w:=8763) p14939x3_4 p14939x4_6
private theorem p14939x0_6 : Sum (page 14939) 0 192 2307 := join (a:=0) (n:=96) (m:=96) (z:=(-51463)) (w:=53770) p14939x0_3 p14939x3_6
private theorem r14939 : Mixed 14939 14940 := rect_one (certify (K:=340) (blocks:=192) (s:=(-1966)) (t:=2307) (by decide +kernel) s14939x0_2 p14939x0_6 (by decide +kernel))
private theorem g14939 : Mixed 14940 14947 := from_sparse (skip_interval (n:=7) (w:=0x80a20018088604) (by decide +kernel))
private theorem s14947x0_1 : Sum (candidate 14947) 1 192 (-993) := checked (by decide +kernel)
private theorem s14947x1_2 : Sum (candidate 14947) 193 148 (-1078) := checked (by decide +kernel)
private theorem s14947x0_2 : Sum (candidate 14947) 1 340 (-2071) := join (a:=1) (n:=192) (m:=148) (z:=(-993)) (w:=(-1078)) s14947x0_1 s14947x1_2
private theorem p14947x0_1 : Sum (page 14947) 0 32 61634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14947x1_2 : Sum (page 14947) 32 32 (-49655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14947x2_3 : Sum (page 14947) 64 32 (-63375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14947x1_3 : Sum (page 14947) 32 64 (-113030) := join (a:=32) (n:=32) (m:=32) (z:=(-49655)) (w:=(-63375)) p14947x1_2 p14947x2_3
private theorem p14947x0_3 : Sum (page 14947) 0 96 (-51396) := join (a:=0) (n:=32) (m:=64) (z:=61634) (w:=(-113030)) p14947x0_1 p14947x1_3
private theorem p14947x3_4 : Sum (page 14947) 96 32 45000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14947x4_5 : Sum (page 14947) 128 32 6700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14947x5_6 : Sum (page 14947) 160 32 2108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14947x4_6 : Sum (page 14947) 128 64 8808 := join (a:=128) (n:=32) (m:=32) (z:=6700) (w:=2108) p14947x4_5 p14947x5_6
private theorem p14947x3_6 : Sum (page 14947) 96 96 53808 := join (a:=96) (n:=32) (m:=64) (z:=45000) (w:=8808) p14947x3_4 p14947x4_6
private theorem p14947x0_6 : Sum (page 14947) 0 192 2412 := join (a:=0) (n:=96) (m:=96) (z:=(-51396)) (w:=53808) p14947x0_3 p14947x3_6
private theorem r14947 : Mixed 14947 14948 := rect_one (certify (K:=340) (blocks:=192) (s:=(-2071)) (t:=2412) (by decide +kernel) s14947x0_2 p14947x0_6 (by decide +kernel))
private theorem g14947 : Mixed 14948 14951 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s14951x0_1 : Sum (candidate 14951) 1 192 (-1009) := checked (by decide +kernel)
private theorem s14951x1_2 : Sum (candidate 14951) 193 148 (-1051) := checked (by decide +kernel)
private theorem s14951x0_2 : Sum (candidate 14951) 1 340 (-2060) := join (a:=1) (n:=192) (m:=148) (z:=(-1009)) (w:=(-1051)) s14951x0_1 s14951x1_2
private theorem p14951x0_1 : Sum (page 14951) 0 32 61558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14951x1_2 : Sum (page 14951) 32 32 (-49591) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14951x2_3 : Sum (page 14951) 64 32 (-63414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14951x1_3 : Sum (page 14951) 32 64 (-113005) := join (a:=32) (n:=32) (m:=32) (z:=(-49591)) (w:=(-63414)) p14951x1_2 p14951x2_3
private theorem p14951x0_3 : Sum (page 14951) 0 96 (-51447) := join (a:=0) (n:=32) (m:=64) (z:=61558) (w:=(-113005)) p14951x0_1 p14951x1_3
private theorem p14951x3_4 : Sum (page 14951) 96 32 44997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14951x4_5 : Sum (page 14951) 128 32 6674 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14951x5_6 : Sum (page 14951) 160 32 2177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14951x4_6 : Sum (page 14951) 128 64 8851 := join (a:=128) (n:=32) (m:=32) (z:=6674) (w:=2177) p14951x4_5 p14951x5_6
private theorem p14951x3_6 : Sum (page 14951) 96 96 53848 := join (a:=96) (n:=32) (m:=64) (z:=44997) (w:=8851) p14951x3_4 p14951x4_6
private theorem p14951x0_6 : Sum (page 14951) 0 192 2401 := join (a:=0) (n:=96) (m:=96) (z:=(-51447)) (w:=53848) p14951x0_3 p14951x3_6
private theorem r14951 : Mixed 14951 14952 := rect_one (certify (K:=340) (blocks:=192) (s:=(-2060)) (t:=2401) (by decide +kernel) s14951x0_2 p14951x0_6 (by decide +kernel))
private theorem g14951 : Mixed 14952 14957 := from_sparse (skip_interval (n:=5) (w:=0x4018082608) (by decide +kernel))
private theorem s14957x0_1 : Sum (candidate 14957) 1 192 (-896) := checked (by decide +kernel)
private theorem s14957x1_2 : Sum (candidate 14957) 193 148 (-1094) := checked (by decide +kernel)
private theorem s14957x0_2 : Sum (candidate 14957) 1 340 (-1990) := join (a:=1) (n:=192) (m:=148) (z:=(-896)) (w:=(-1094)) s14957x0_1 s14957x1_2
private theorem p14957x0_1 : Sum (page 14957) 0 32 61531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14957x1_2 : Sum (page 14957) 32 32 (-49637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14957x2_3 : Sum (page 14957) 64 32 (-63385) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14957x1_3 : Sum (page 14957) 32 64 (-113022) := join (a:=32) (n:=32) (m:=32) (z:=(-49637)) (w:=(-63385)) p14957x1_2 p14957x2_3
private theorem p14957x0_3 : Sum (page 14957) 0 96 (-51491) := join (a:=0) (n:=32) (m:=64) (z:=61531) (w:=(-113022)) p14957x0_1 p14957x1_3
private theorem p14957x3_4 : Sum (page 14957) 96 32 44991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14957x4_5 : Sum (page 14957) 128 32 6654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14957x5_6 : Sum (page 14957) 160 32 2177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14957x4_6 : Sum (page 14957) 128 64 8831 := join (a:=128) (n:=32) (m:=32) (z:=6654) (w:=2177) p14957x4_5 p14957x5_6
private theorem p14957x3_6 : Sum (page 14957) 96 96 53822 := join (a:=96) (n:=32) (m:=64) (z:=44991) (w:=8831) p14957x3_4 p14957x4_6
private theorem p14957x0_6 : Sum (page 14957) 0 192 2331 := join (a:=0) (n:=96) (m:=96) (z:=(-51491)) (w:=53822) p14957x0_3 p14957x3_6
private theorem r14957 : Mixed 14957 14958 := rect_one (certify (K:=340) (blocks:=192) (s:=(-1990)) (t:=2331) (by decide +kernel) s14957x0_2 p14957x0_6 (by decide +kernel))
private theorem g14957 : Mixed 14958 14969 := from_sparse (skip_interval (n:=11) (w:=0x201202028101a02018400e02) (by decide +kernel))
private theorem s14969x0_1 : Sum (candidate 14969) 1 192 (-1156) := checked (by decide +kernel)
private theorem s14969x1_2 : Sum (candidate 14969) 193 147 (-970) := checked (by decide +kernel)
private theorem s14969x0_2 : Sum (candidate 14969) 1 339 (-2126) := join (a:=1) (n:=192) (m:=147) (z:=(-1156)) (w:=(-970)) s14969x0_1 s14969x1_2
private theorem p14969x0_1 : Sum (page 14969) 0 32 61505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14969x1_2 : Sum (page 14969) 32 32 (-49598) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14969x2_3 : Sum (page 14969) 64 32 (-63266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14969x1_3 : Sum (page 14969) 32 64 (-112864) := join (a:=32) (n:=32) (m:=32) (z:=(-49598)) (w:=(-63266)) p14969x1_2 p14969x2_3
private theorem p14969x0_3 : Sum (page 14969) 0 96 (-51359) := join (a:=0) (n:=32) (m:=64) (z:=61505) (w:=(-112864)) p14969x0_1 p14969x1_3
private theorem p14969x3_4 : Sum (page 14969) 96 32 44908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14969x4_5 : Sum (page 14969) 128 32 6693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14969x5_6 : Sum (page 14969) 160 32 2224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14969x4_6 : Sum (page 14969) 128 64 8917 := join (a:=128) (n:=32) (m:=32) (z:=6693) (w:=2224) p14969x4_5 p14969x5_6
private theorem p14969x3_6 : Sum (page 14969) 96 96 53825 := join (a:=96) (n:=32) (m:=64) (z:=44908) (w:=8917) p14969x3_4 p14969x4_6
private theorem p14969x0_6 : Sum (page 14969) 0 192 2466 := join (a:=0) (n:=96) (m:=96) (z:=(-51359)) (w:=53825) p14969x0_3 p14969x3_6
private theorem r14969 : Mixed 14969 14970 := rect_one (certify (K:=339) (blocks:=192) (s:=(-2126)) (t:=2466) (by decide +kernel) s14969x0_2 p14969x0_6 (by decide +kernel))
private theorem g14969 : Mixed 14970 14983 := from_sparse (skip_interval (n:=13) (w:=0x2238100602089d43202018101602) (by decide +kernel))
private theorem s14983x0_1 : Sum (candidate 14983) 1 192 (-1111) := checked (by decide +kernel)
private theorem s14983x1_2 : Sum (candidate 14983) 193 147 (-922) := checked (by decide +kernel)
private theorem s14983x0_2 : Sum (candidate 14983) 1 339 (-2033) := join (a:=1) (n:=192) (m:=147) (z:=(-1111)) (w:=(-922)) s14983x0_1 s14983x1_2
private theorem p14983x0_1 : Sum (page 14983) 0 32 61501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14983x1_2 : Sum (page 14983) 32 32 (-49504) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14983x2_3 : Sum (page 14983) 64 32 (-63268) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14983x1_3 : Sum (page 14983) 32 64 (-112772) := join (a:=32) (n:=32) (m:=32) (z:=(-49504)) (w:=(-63268)) p14983x1_2 p14983x2_3
private theorem p14983x0_3 : Sum (page 14983) 0 96 (-51271) := join (a:=0) (n:=32) (m:=64) (z:=61501) (w:=(-112772)) p14983x0_1 p14983x1_3
private theorem p14983x3_4 : Sum (page 14983) 96 32 44910 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14983x4_5 : Sum (page 14983) 128 32 6652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14983x5_6 : Sum (page 14983) 160 32 2082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14983x4_6 : Sum (page 14983) 128 64 8734 := join (a:=128) (n:=32) (m:=32) (z:=6652) (w:=2082) p14983x4_5 p14983x5_6
private theorem p14983x3_6 : Sum (page 14983) 96 96 53644 := join (a:=96) (n:=32) (m:=64) (z:=44910) (w:=8734) p14983x3_4 p14983x4_6
private theorem p14983x0_6 : Sum (page 14983) 0 192 2373 := join (a:=0) (n:=96) (m:=96) (z:=(-51271)) (w:=53644) p14983x0_3 p14983x3_6
private theorem r14983 : Mixed 14983 14984 := rect_one (certify (K:=339) (blocks:=192) (s:=(-2033)) (t:=2373) (by decide +kernel) s14983x0_2 p14983x0_6 (by decide +kernel))
private theorem g14983 : Mixed 14984 15013 := from_sparse (skip_interval (n:=29) (w:=0x4088080620158080a04048080e081a8080604028081610018081a0403808a208) (by decide +kernel))
private theorem s15013x0_1 : Sum (candidate 15013) 1 192 (-1179) := checked (by decide +kernel)
private theorem s15013x1_2 : Sum (candidate 15013) 193 146 (-870) := checked (by decide +kernel)
private theorem s15013x0_2 : Sum (candidate 15013) 1 338 (-2049) := join (a:=1) (n:=192) (m:=146) (z:=(-1179)) (w:=(-870)) s15013x0_1 s15013x1_2
private theorem p15013x0_1 : Sum (page 15013) 0 32 61360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15013x1_2 : Sum (page 15013) 32 32 (-49541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15013x2_3 : Sum (page 15013) 64 32 (-63075) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15013x1_3 : Sum (page 15013) 32 64 (-112616) := join (a:=32) (n:=32) (m:=32) (z:=(-49541)) (w:=(-63075)) p15013x1_2 p15013x2_3
private theorem p15013x0_3 : Sum (page 15013) 0 96 (-51256) := join (a:=0) (n:=32) (m:=64) (z:=61360) (w:=(-112616)) p15013x0_1 p15013x1_3
private theorem p15013x3_4 : Sum (page 15013) 96 32 44799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15013x4_5 : Sum (page 15013) 128 32 6639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15013x5_6 : Sum (page 15013) 160 32 2206 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15013x4_6 : Sum (page 15013) 128 64 8845 := join (a:=128) (n:=32) (m:=32) (z:=6639) (w:=2206) p15013x4_5 p15013x5_6
private theorem p15013x3_6 : Sum (page 15013) 96 96 53644 := join (a:=96) (n:=32) (m:=64) (z:=44799) (w:=8845) p15013x3_4 p15013x4_6
private theorem p15013x0_6 : Sum (page 15013) 0 192 2388 := join (a:=0) (n:=96) (m:=96) (z:=(-51256)) (w:=53644) p15013x0_3 p15013x3_6
private theorem r15013 : Mixed 15013 15014 := rect_one (certify (K:=338) (blocks:=192) (s:=(-2049)) (t:=2388) (by decide +kernel) s15013x0_2 p15013x0_6 (by decide +kernel))
private theorem g15013 : Mixed 15014 15017 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s15017x0_1 : Sum (candidate 15017) 1 192 (-1063) := checked (by decide +kernel)
private theorem s15017x1_2 : Sum (candidate 15017) 193 146 (-931) := checked (by decide +kernel)
private theorem s15017x0_2 : Sum (candidate 15017) 1 338 (-1994) := join (a:=1) (n:=192) (m:=146) (z:=(-1063)) (w:=(-931)) s15017x0_1 s15017x1_2
private theorem p15017x0_1 : Sum (page 15017) 0 32 61324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15017x1_2 : Sum (page 15017) 32 32 (-49423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15017x2_3 : Sum (page 15017) 64 32 (-63138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15017x1_3 : Sum (page 15017) 32 64 (-112561) := join (a:=32) (n:=32) (m:=32) (z:=(-49423)) (w:=(-63138)) p15017x1_2 p15017x2_3
private theorem p15017x0_3 : Sum (page 15017) 0 96 (-51237) := join (a:=0) (n:=32) (m:=64) (z:=61324) (w:=(-112561)) p15017x0_1 p15017x1_3
private theorem p15017x3_4 : Sum (page 15017) 96 32 44768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15017x4_5 : Sum (page 15017) 128 32 6608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15017x5_6 : Sum (page 15017) 160 32 2194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15017x4_6 : Sum (page 15017) 128 64 8802 := join (a:=128) (n:=32) (m:=32) (z:=6608) (w:=2194) p15017x4_5 p15017x5_6
private theorem p15017x3_6 : Sum (page 15017) 96 96 53570 := join (a:=96) (n:=32) (m:=64) (z:=44768) (w:=8802) p15017x3_4 p15017x4_6
private theorem p15017x0_6 : Sum (page 15017) 0 192 2333 := join (a:=0) (n:=96) (m:=96) (z:=(-51237)) (w:=53570) p15017x0_3 p15017x3_6
private theorem r15017 : Mixed 15017 15018 := rect_one (certify (K:=338) (blocks:=192) (s:=(-1994)) (t:=2333) (by decide +kernel) s15017x0_2 p15017x0_6 (by decide +kernel))
private theorem g15017 : Mixed 15018 15031 := from_sparse (skip_interval (n:=13) (w:=0x20381006020c840a602048102e02) (by decide +kernel))
private theorem s15031x0_1 : Sum (candidate 15031) 1 192 (-1067) := checked (by decide +kernel)
private theorem s15031x1_2 : Sum (candidate 15031) 193 146 (-936) := checked (by decide +kernel)
private theorem s15031x0_2 : Sum (candidate 15031) 1 338 (-2003) := join (a:=1) (n:=192) (m:=146) (z:=(-1067)) (w:=(-936)) s15031x0_1 s15031x1_2
private theorem p15031x0_1 : Sum (page 15031) 0 32 61299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15031x1_2 : Sum (page 15031) 32 32 (-49360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15031x2_3 : Sum (page 15031) 64 32 (-63000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15031x1_3 : Sum (page 15031) 32 64 (-112360) := join (a:=32) (n:=32) (m:=32) (z:=(-49360)) (w:=(-63000)) p15031x1_2 p15031x2_3
private theorem p15031x0_3 : Sum (page 15031) 0 96 (-51061) := join (a:=0) (n:=32) (m:=64) (z:=61299) (w:=(-112360)) p15031x0_1 p15031x1_3
private theorem p15031x3_4 : Sum (page 15031) 96 32 44714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15031x4_5 : Sum (page 15031) 128 32 6600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15031x5_6 : Sum (page 15031) 160 32 2089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15031x4_6 : Sum (page 15031) 128 64 8689 := join (a:=128) (n:=32) (m:=32) (z:=6600) (w:=2089) p15031x4_5 p15031x5_6
private theorem p15031x3_6 : Sum (page 15031) 96 96 53403 := join (a:=96) (n:=32) (m:=64) (z:=44714) (w:=8689) p15031x3_4 p15031x4_6
private theorem p15031x0_6 : Sum (page 15031) 0 192 2342 := join (a:=0) (n:=96) (m:=96) (z:=(-51061)) (w:=53403) p15031x0_3 p15031x3_6
private theorem r15031 : Mixed 15031 15032 := rect_one (certify (K:=338) (blocks:=192) (s:=(-2003)) (t:=2342) (by decide +kernel) s15031x0_2 p15031x0_6 (by decide +kernel))
private theorem g15031 : Mixed 15032 15053 := from_sparse (skip_interval (n:=21) (w:=0x401808ca0814808060418808b2400d8081604028080608) (by decide +kernel))
private theorem s15053x0_1 : Sum (candidate 15053) 1 192 (-1471) := checked (by decide +kernel)
private theorem s15053x1_2 : Sum (candidate 15053) 193 145 (-643) := checked (by decide +kernel)
private theorem s15053x0_2 : Sum (candidate 15053) 1 337 (-2114) := join (a:=1) (n:=192) (m:=145) (z:=(-1471)) (w:=(-643)) s15053x0_1 s15053x1_2
private theorem p15053x0_1 : Sum (page 15053) 0 32 61174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15053x1_2 : Sum (page 15053) 32 32 (-49266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15053x2_3 : Sum (page 15053) 64 32 (-62948) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15053x1_3 : Sum (page 15053) 32 64 (-112214) := join (a:=32) (n:=32) (m:=32) (z:=(-49266)) (w:=(-62948)) p15053x1_2 p15053x2_3
private theorem p15053x0_3 : Sum (page 15053) 0 96 (-51040) := join (a:=0) (n:=32) (m:=64) (z:=61174) (w:=(-112214)) p15053x0_1 p15053x1_3
private theorem p15053x3_4 : Sum (page 15053) 96 32 44690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15053x4_5 : Sum (page 15053) 128 32 6616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15053x5_6 : Sum (page 15053) 160 32 2186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15053x4_6 : Sum (page 15053) 128 64 8802 := join (a:=128) (n:=32) (m:=32) (z:=6616) (w:=2186) p15053x4_5 p15053x5_6
private theorem p15053x3_6 : Sum (page 15053) 96 96 53492 := join (a:=96) (n:=32) (m:=64) (z:=44690) (w:=8802) p15053x3_4 p15053x4_6
private theorem p15053x0_6 : Sum (page 15053) 0 192 2452 := join (a:=0) (n:=96) (m:=96) (z:=(-51040)) (w:=53492) p15053x0_3 p15053x3_6
private theorem r15053 : Mixed 15053 15054 := rect_one (certify (K:=337) (blocks:=192) (s:=(-2114)) (t:=2452) (by decide +kernel) s15053x0_2 p15053x0_6 (by decide +kernel))
private theorem g15053 : Mixed 15054 15061 := from_sparse (skip_interval (n:=7) (w:=0x101602048400a02) (by decide +kernel))
private theorem s15061x0_1 : Sum (candidate 15061) 1 192 (-1481) := checked (by decide +kernel)
private theorem s15061x1_2 : Sum (candidate 15061) 193 147 (-568) := checked (by decide +kernel)
private theorem s15061x0_2 : Sum (candidate 15061) 1 339 (-2049) := join (a:=1) (n:=192) (m:=147) (z:=(-1481)) (w:=(-568)) s15061x0_1 s15061x1_2
private theorem p15061x0_1 : Sum (page 15061) 0 32 61145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15061x1_2 : Sum (page 15061) 32 32 (-49243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15061x2_3 : Sum (page 15061) 64 32 (-62901) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15061x1_3 : Sum (page 15061) 32 64 (-112144) := join (a:=32) (n:=32) (m:=32) (z:=(-49243)) (w:=(-62901)) p15061x1_2 p15061x2_3
private theorem p15061x0_3 : Sum (page 15061) 0 96 (-50999) := join (a:=0) (n:=32) (m:=64) (z:=61145) (w:=(-112144)) p15061x0_1 p15061x1_3
private theorem p15061x3_4 : Sum (page 15061) 96 32 44629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15061x4_5 : Sum (page 15061) 128 32 6605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15061x5_6 : Sum (page 15061) 160 31 2832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15061x4_6 : Sum (page 15061) 128 63 9437 := join (a:=128) (n:=32) (m:=31) (z:=6605) (w:=2832) p15061x4_5 p15061x5_6
private theorem p15061x3_6 : Sum (page 15061) 96 95 54066 := join (a:=96) (n:=32) (m:=63) (z:=44629) (w:=9437) p15061x3_4 p15061x4_6
private theorem p15061x0_6 : Sum (page 15061) 0 191 3067 := join (a:=0) (n:=96) (m:=95) (z:=(-50999)) (w:=54066) p15061x0_3 p15061x3_6
private theorem r15061 : Mixed 15061 15062 := rect_one (certify (K:=339) (blocks:=191) (s:=(-2049)) (t:=3067) (by decide +kernel) s15061x0_2 p15061x0_6 (by decide +kernel))
private theorem g15061 : Mixed 15062 15073 := from_sparse (skip_interval (n:=11) (w:=0x800e02018101a02028200602) (by decide +kernel))
private theorem s15073x0_1 : Sum (candidate 15073) 1 192 (-1297) := checked (by decide +kernel)
private theorem s15073x1_2 : Sum (candidate 15073) 193 147 (-737) := checked (by decide +kernel)
private theorem s15073x0_2 : Sum (candidate 15073) 1 339 (-2034) := join (a:=1) (n:=192) (m:=147) (z:=(-1297)) (w:=(-737)) s15073x0_1 s15073x1_2
private theorem p15073x0_1 : Sum (page 15073) 0 32 61106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15073x1_2 : Sum (page 15073) 32 32 (-49260) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15073x2_3 : Sum (page 15073) 64 32 (-62871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15073x1_3 : Sum (page 15073) 32 64 (-112131) := join (a:=32) (n:=32) (m:=32) (z:=(-49260)) (w:=(-62871)) p15073x1_2 p15073x2_3
private theorem p15073x0_3 : Sum (page 15073) 0 96 (-51025) := join (a:=0) (n:=32) (m:=64) (z:=61106) (w:=(-112131)) p15073x0_1 p15073x1_3
private theorem p15073x3_4 : Sum (page 15073) 96 32 44614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15073x4_5 : Sum (page 15073) 128 32 6673 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15073x5_6 : Sum (page 15073) 160 31 2790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15073x4_6 : Sum (page 15073) 128 63 9463 := join (a:=128) (n:=32) (m:=31) (z:=6673) (w:=2790) p15073x4_5 p15073x5_6
private theorem p15073x3_6 : Sum (page 15073) 96 95 54077 := join (a:=96) (n:=32) (m:=63) (z:=44614) (w:=9463) p15073x3_4 p15073x4_6
private theorem p15073x0_6 : Sum (page 15073) 0 191 3052 := join (a:=0) (n:=96) (m:=95) (z:=(-51025)) (w:=54077) p15073x0_3 p15073x3_6
private theorem r15073 : Mixed 15073 15074 := rect_one (certify (K:=339) (blocks:=191) (s:=(-2034)) (t:=3052) (by decide +kernel) s15073x0_2 p15073x0_6 (by decide +kernel))
private theorem g15073 : Mixed 15074 15077 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s15077x0_1 : Sum (candidate 15077) 1 192 (-1331) := checked (by decide +kernel)
private theorem s15077x1_2 : Sum (candidate 15077) 193 147 (-735) := checked (by decide +kernel)
private theorem s15077x0_2 : Sum (candidate 15077) 1 339 (-2066) := join (a:=1) (n:=192) (m:=147) (z:=(-1331)) (w:=(-735)) s15077x0_1 s15077x1_2
private theorem p15077x0_1 : Sum (page 15077) 0 32 61051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15077x1_2 : Sum (page 15077) 32 32 (-49255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15077x2_3 : Sum (page 15077) 64 32 (-62757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15077x1_3 : Sum (page 15077) 32 64 (-112012) := join (a:=32) (n:=32) (m:=32) (z:=(-49255)) (w:=(-62757)) p15077x1_2 p15077x2_3
private theorem p15077x0_3 : Sum (page 15077) 0 96 (-50961) := join (a:=0) (n:=32) (m:=64) (z:=61051) (w:=(-112012)) p15077x0_1 p15077x1_3
private theorem p15077x3_4 : Sum (page 15077) 96 32 44659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15077x4_5 : Sum (page 15077) 128 32 6558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15077x5_6 : Sum (page 15077) 160 31 2828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15077x4_6 : Sum (page 15077) 128 63 9386 := join (a:=128) (n:=32) (m:=31) (z:=6558) (w:=2828) p15077x4_5 p15077x5_6
private theorem p15077x3_6 : Sum (page 15077) 96 95 54045 := join (a:=96) (n:=32) (m:=63) (z:=44659) (w:=9386) p15077x3_4 p15077x4_6
private theorem p15077x0_6 : Sum (page 15077) 0 191 3084 := join (a:=0) (n:=96) (m:=95) (z:=(-50961)) (w:=54045) p15077x0_3 p15077x3_6
private theorem r15077 : Mixed 15077 15078 := rect_one (certify (K:=339) (blocks:=191) (s:=(-2066)) (t:=3084) (by decide +kernel) s15077x0_2 p15077x0_6 (by decide +kernel))
private theorem g15077 : Mixed 15078 15083 := from_sparse (skip_interval (n:=5) (w:=0x2018202202) (by decide +kernel))
private theorem s15083x0_1 : Sum (candidate 15083) 1 192 (-1196) := checked (by decide +kernel)
private theorem s15083x1_2 : Sum (candidate 15083) 193 146 (-757) := checked (by decide +kernel)
private theorem s15083x0_2 : Sum (candidate 15083) 1 338 (-1953) := join (a:=1) (n:=192) (m:=146) (z:=(-1196)) (w:=(-757)) s15083x0_1 s15083x1_2
private theorem p15083x0_1 : Sum (page 15083) 0 32 60999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15083x1_2 : Sum (page 15083) 32 32 (-49178) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15083x2_3 : Sum (page 15083) 64 32 (-62923) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15083x1_3 : Sum (page 15083) 32 64 (-112101) := join (a:=32) (n:=32) (m:=32) (z:=(-49178)) (w:=(-62923)) p15083x1_2 p15083x2_3
private theorem p15083x0_3 : Sum (page 15083) 0 96 (-51102) := join (a:=0) (n:=32) (m:=64) (z:=60999) (w:=(-112101)) p15083x0_1 p15083x1_3
private theorem p15083x3_4 : Sum (page 15083) 96 32 44609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15083x4_5 : Sum (page 15083) 128 32 6593 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15083x5_6 : Sum (page 15083) 160 31 2868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15083x4_6 : Sum (page 15083) 128 63 9461 := join (a:=128) (n:=32) (m:=31) (z:=6593) (w:=2868) p15083x4_5 p15083x5_6
private theorem p15083x3_6 : Sum (page 15083) 96 95 54070 := join (a:=96) (n:=32) (m:=63) (z:=44609) (w:=9461) p15083x3_4 p15083x4_6
private theorem p15083x0_6 : Sum (page 15083) 0 191 2968 := join (a:=0) (n:=96) (m:=95) (z:=(-51102)) (w:=54070) p15083x0_3 p15083x3_6
private theorem r15083 : Mixed 15083 15084 := rect_one (certify (K:=338) (blocks:=191) (s:=(-1953)) (t:=2968) (by decide +kernel) s15083x0_2 p15083x0_6 (by decide +kernel))
private theorem g15083 : Mixed 15084 15091 := from_sparse (skip_interval (n:=7) (w:=0x89e10018080a04) (by decide +kernel))
private theorem s15091x0_1 : Sum (candidate 15091) 1 192 (-1206) := checked (by decide +kernel)
private theorem s15091x1_2 : Sum (candidate 15091) 193 146 (-777) := checked (by decide +kernel)
private theorem s15091x0_2 : Sum (candidate 15091) 1 338 (-1983) := join (a:=1) (n:=192) (m:=146) (z:=(-1206)) (w:=(-777)) s15091x0_1 s15091x1_2
private theorem p15091x0_1 : Sum (page 15091) 0 32 61056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15091x1_2 : Sum (page 15091) 32 32 (-49259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15091x2_3 : Sum (page 15091) 64 32 (-62779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15091x1_3 : Sum (page 15091) 32 64 (-112038) := join (a:=32) (n:=32) (m:=32) (z:=(-49259)) (w:=(-62779)) p15091x1_2 p15091x2_3
private theorem p15091x0_3 : Sum (page 15091) 0 96 (-50982) := join (a:=0) (n:=32) (m:=64) (z:=61056) (w:=(-112038)) p15091x0_1 p15091x1_3
private theorem p15091x3_4 : Sum (page 15091) 96 32 44558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15091x4_5 : Sum (page 15091) 128 32 6590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15091x5_6 : Sum (page 15091) 160 31 2832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15091x4_6 : Sum (page 15091) 128 63 9422 := join (a:=128) (n:=32) (m:=31) (z:=6590) (w:=2832) p15091x4_5 p15091x5_6
private theorem p15091x3_6 : Sum (page 15091) 96 95 53980 := join (a:=96) (n:=32) (m:=63) (z:=44558) (w:=9422) p15091x3_4 p15091x4_6
private theorem p15091x0_6 : Sum (page 15091) 0 191 2998 := join (a:=0) (n:=96) (m:=95) (z:=(-50982)) (w:=53980) p15091x0_3 p15091x3_6
private theorem r15091 : Mixed 15091 15092 := rect_one (certify (K:=338) (blocks:=191) (s:=(-1983)) (t:=2998) (by decide +kernel) s15091x0_2 p15091x0_6 (by decide +kernel))
private theorem g15091 : Mixed 15092 15101 := from_sparse (skip_interval (n:=9) (w:=0x4018083e08028083604) (by decide +kernel))
private theorem s15101x0_1 : Sum (candidate 15101) 1 192 (-1374) := checked (by decide +kernel)
private theorem s15101x1_2 : Sum (candidate 15101) 193 146 (-687) := checked (by decide +kernel)
private theorem s15101x0_2 : Sum (candidate 15101) 1 338 (-2061) := join (a:=1) (n:=192) (m:=146) (z:=(-1374)) (w:=(-687)) s15101x0_1 s15101x1_2
private theorem p15101x0_1 : Sum (page 15101) 0 32 61031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15101x1_2 : Sum (page 15101) 32 32 (-49221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15101x2_3 : Sum (page 15101) 64 32 (-62799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15101x1_3 : Sum (page 15101) 32 64 (-112020) := join (a:=32) (n:=32) (m:=32) (z:=(-49221)) (w:=(-62799)) p15101x1_2 p15101x2_3
private theorem p15101x0_3 : Sum (page 15101) 0 96 (-50989) := join (a:=0) (n:=32) (m:=64) (z:=61031) (w:=(-112020)) p15101x0_1 p15101x1_3
private theorem p15101x3_4 : Sum (page 15101) 96 32 44562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15101x4_5 : Sum (page 15101) 128 32 6653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15101x5_6 : Sum (page 15101) 160 31 2850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15101x4_6 : Sum (page 15101) 128 63 9503 := join (a:=128) (n:=32) (m:=31) (z:=6653) (w:=2850) p15101x4_5 p15101x5_6
private theorem p15101x3_6 : Sum (page 15101) 96 95 54065 := join (a:=96) (n:=32) (m:=63) (z:=44562) (w:=9503) p15101x3_4 p15101x4_6
private theorem p15101x0_6 : Sum (page 15101) 0 191 3076 := join (a:=0) (n:=96) (m:=95) (z:=(-50989)) (w:=54065) p15101x0_3 p15101x3_6
private theorem r15101 : Mixed 15101 15102 := rect_one (certify (K:=338) (blocks:=191) (s:=(-2061)) (t:=3076) (by decide +kernel) s15101x0_2 p15101x0_6 (by decide +kernel))
private theorem g15101 : Mixed 15102 15107 := from_sparse (skip_interval (n:=5) (w:=0x2018ec1602) (by decide +kernel))
private theorem s15107x0_1 : Sum (candidate 15107) 1 192 (-1497) := checked (by decide +kernel)
private theorem s15107x1_2 : Sum (candidate 15107) 193 146 (-558) := checked (by decide +kernel)
private theorem s15107x0_2 : Sum (candidate 15107) 1 338 (-2055) := join (a:=1) (n:=192) (m:=146) (z:=(-1497)) (w:=(-558)) s15107x0_1 s15107x1_2
private theorem p15107x0_1 : Sum (page 15107) 0 32 60950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15107x1_2 : Sum (page 15107) 32 32 (-49092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15107x2_3 : Sum (page 15107) 64 32 (-62813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15107x1_3 : Sum (page 15107) 32 64 (-111905) := join (a:=32) (n:=32) (m:=32) (z:=(-49092)) (w:=(-62813)) p15107x1_2 p15107x2_3
private theorem p15107x0_3 : Sum (page 15107) 0 96 (-50955) := join (a:=0) (n:=32) (m:=64) (z:=60950) (w:=(-111905)) p15107x0_1 p15107x1_3
private theorem p15107x3_4 : Sum (page 15107) 96 32 44543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15107x4_5 : Sum (page 15107) 128 32 6622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15107x5_6 : Sum (page 15107) 160 31 2860 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15107x4_6 : Sum (page 15107) 128 63 9482 := join (a:=128) (n:=32) (m:=31) (z:=6622) (w:=2860) p15107x4_5 p15107x5_6
private theorem p15107x3_6 : Sum (page 15107) 96 95 54025 := join (a:=96) (n:=32) (m:=63) (z:=44543) (w:=9482) p15107x3_4 p15107x4_6
private theorem p15107x0_6 : Sum (page 15107) 0 191 3070 := join (a:=0) (n:=96) (m:=95) (z:=(-50955)) (w:=54025) p15107x0_3 p15107x3_6
private theorem r15107 : Mixed 15107 15108 := rect_one (certify (K:=338) (blocks:=191) (s:=(-2055)) (t:=3070) (by decide +kernel) s15107x0_2 p15107x0_6 (by decide +kernel))
private theorem g15107 : Mixed 15108 15121 := from_sparse (skip_interval (n:=13) (w:=0x10068080604028080e08048083a04) (by decide +kernel))
private theorem s15121x0_1 : Sum (candidate 15121) 1 192 (-1449) := checked (by decide +kernel)
private theorem s15121x1_2 : Sum (candidate 15121) 193 146 (-504) := checked (by decide +kernel)
private theorem s15121x0_2 : Sum (candidate 15121) 1 338 (-1953) := join (a:=1) (n:=192) (m:=146) (z:=(-1449)) (w:=(-504)) s15121x0_1 s15121x1_2
private theorem p15121x0_1 : Sum (page 15121) 0 32 60877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15121x1_2 : Sum (page 15121) 32 32 (-49134) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15121x2_3 : Sum (page 15121) 64 32 (-62692) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15121x1_3 : Sum (page 15121) 32 64 (-111826) := join (a:=32) (n:=32) (m:=32) (z:=(-49134)) (w:=(-62692)) p15121x1_2 p15121x2_3
private theorem p15121x0_3 : Sum (page 15121) 0 96 (-50949) := join (a:=0) (n:=32) (m:=64) (z:=60877) (w:=(-111826)) p15121x0_1 p15121x1_3
private theorem p15121x3_4 : Sum (page 15121) 96 32 44491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15121x4_5 : Sum (page 15121) 128 32 6610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15121x5_6 : Sum (page 15121) 160 31 2816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15121x4_6 : Sum (page 15121) 128 63 9426 := join (a:=128) (n:=32) (m:=31) (z:=6610) (w:=2816) p15121x4_5 p15121x5_6
private theorem p15121x3_6 : Sum (page 15121) 96 95 53917 := join (a:=96) (n:=32) (m:=63) (z:=44491) (w:=9426) p15121x3_4 p15121x4_6
private theorem p15121x0_6 : Sum (page 15121) 0 191 2968 := join (a:=0) (n:=96) (m:=95) (z:=(-50949)) (w:=53917) p15121x0_3 p15121x3_6
private theorem r15121 : Mixed 15121 15122 := rect_one (certify (K:=338) (blocks:=191) (s:=(-1953)) (t:=2968) (by decide +kernel) s15121x0_2 p15121x0_6 (by decide +kernel))
private theorem g15121 : Mixed 15122 15131 := from_sparse (skip_interval (n:=9) (w:=0x2048200e023c8100602) (by decide +kernel))
private theorem h0_1 : Mixed 14683 14684 := r14683
private theorem h1_2 : Mixed 14684 14699 := g14683
private theorem h2_3 : Mixed 14699 14700 := r14699
private theorem h1_3 : Mixed 14684 14700 := mixed_join (b:=14699) h1_2 h2_3
private theorem h0_3 : Mixed 14683 14700 := mixed_join (b:=14684) h0_1 h1_3
private theorem h3_4 : Mixed 14700 14713 := g14699
private theorem h4_5 : Mixed 14713 14714 := r14713
private theorem h5_6 : Mixed 14714 14717 := g14713
private theorem h4_6 : Mixed 14713 14717 := mixed_join (b:=14714) h4_5 h5_6
private theorem h3_6 : Mixed 14700 14717 := mixed_join (b:=14713) h3_4 h4_6
private theorem h0_6 : Mixed 14683 14717 := mixed_join (b:=14700) h0_3 h3_6
private theorem h6_7 : Mixed 14717 14718 := r14717
private theorem h7_8 : Mixed 14718 14723 := g14717
private theorem h8_9 : Mixed 14723 14724 := r14723
private theorem h7_9 : Mixed 14718 14724 := mixed_join (b:=14723) h7_8 h8_9
private theorem h6_9 : Mixed 14717 14724 := mixed_join (b:=14718) h6_7 h7_9
private theorem h9_10 : Mixed 14724 14731 := g14723
private theorem h10_11 : Mixed 14731 14732 := r14731
private theorem h11_12 : Mixed 14732 14737 := g14731
private theorem h10_12 : Mixed 14731 14737 := mixed_join (b:=14732) h10_11 h11_12
private theorem h9_12 : Mixed 14724 14737 := mixed_join (b:=14731) h9_10 h10_12
private theorem h6_12 : Mixed 14717 14737 := mixed_join (b:=14724) h6_9 h9_12
private theorem h0_12 : Mixed 14683 14737 := mixed_join (b:=14717) h0_6 h6_12
private theorem h12_13 : Mixed 14737 14738 := r14737
private theorem h13_14 : Mixed 14738 14741 := g14737
private theorem h14_15 : Mixed 14741 14742 := r14741
private theorem h13_15 : Mixed 14738 14742 := mixed_join (b:=14741) h13_14 h14_15
private theorem h12_15 : Mixed 14737 14742 := mixed_join (b:=14738) h12_13 h13_15
private theorem h15_16 : Mixed 14742 14747 := g14741
private theorem h16_17 : Mixed 14747 14748 := r14747
private theorem h17_18 : Mixed 14748 14753 := g14747
private theorem h16_18 : Mixed 14747 14753 := mixed_join (b:=14748) h16_17 h17_18
private theorem h15_18 : Mixed 14742 14753 := mixed_join (b:=14747) h15_16 h16_18
private theorem h12_18 : Mixed 14737 14753 := mixed_join (b:=14742) h12_15 h15_18
private theorem h18_19 : Mixed 14753 14754 := r14753
private theorem h19_20 : Mixed 14754 14759 := g14753
private theorem h20_21 : Mixed 14759 14760 := r14759
private theorem h19_21 : Mixed 14754 14760 := mixed_join (b:=14759) h19_20 h20_21
private theorem h18_21 : Mixed 14753 14760 := mixed_join (b:=14754) h18_19 h19_21
private theorem h21_22 : Mixed 14760 14767 := g14759
private theorem h22_23 : Mixed 14767 14768 := r14767
private theorem h23_24 : Mixed 14768 14771 := g14767
private theorem h22_24 : Mixed 14767 14771 := mixed_join (b:=14768) h22_23 h23_24
private theorem h21_24 : Mixed 14760 14771 := mixed_join (b:=14767) h21_22 h22_24
private theorem h18_24 : Mixed 14753 14771 := mixed_join (b:=14760) h18_21 h21_24
private theorem h12_24 : Mixed 14737 14771 := mixed_join (b:=14753) h12_18 h18_24
private theorem h0_24 : Mixed 14683 14771 := mixed_join (b:=14737) h0_12 h12_24
private theorem h24_25 : Mixed 14771 14772 := r14771
private theorem h25_26 : Mixed 14772 14779 := g14771
private theorem h26_27 : Mixed 14779 14780 := r14779
private theorem h25_27 : Mixed 14772 14780 := mixed_join (b:=14779) h25_26 h26_27
private theorem h24_27 : Mixed 14771 14780 := mixed_join (b:=14772) h24_25 h25_27
private theorem h27_28 : Mixed 14780 14783 := g14779
private theorem h28_29 : Mixed 14783 14784 := r14783
private theorem h29_30 : Mixed 14784 14797 := g14783
private theorem h28_30 : Mixed 14783 14797 := mixed_join (b:=14784) h28_29 h29_30
private theorem h27_30 : Mixed 14780 14797 := mixed_join (b:=14783) h27_28 h28_30
private theorem h24_30 : Mixed 14771 14797 := mixed_join (b:=14780) h24_27 h27_30
private theorem h30_31 : Mixed 14797 14798 := r14797
private theorem h31_32 : Mixed 14798 14813 := g14797
private theorem h32_33 : Mixed 14813 14814 := r14813
private theorem h31_33 : Mixed 14798 14814 := mixed_join (b:=14813) h31_32 h32_33
private theorem h30_33 : Mixed 14797 14814 := mixed_join (b:=14798) h30_31 h31_33
private theorem h33_34 : Mixed 14814 14821 := g14813
private theorem h34_35 : Mixed 14821 14822 := r14821
private theorem h35_36 : Mixed 14822 14827 := g14821
private theorem h34_36 : Mixed 14821 14827 := mixed_join (b:=14822) h34_35 h35_36
private theorem h33_36 : Mixed 14814 14827 := mixed_join (b:=14821) h33_34 h34_36
private theorem h30_36 : Mixed 14797 14827 := mixed_join (b:=14814) h30_33 h33_36
private theorem h24_36 : Mixed 14771 14827 := mixed_join (b:=14797) h24_30 h30_36
private theorem h36_37 : Mixed 14827 14828 := r14827
private theorem h37_38 : Mixed 14828 14831 := g14827
private theorem h38_39 : Mixed 14831 14832 := r14831
private theorem h37_39 : Mixed 14828 14832 := mixed_join (b:=14831) h37_38 h38_39
private theorem h36_39 : Mixed 14827 14832 := mixed_join (b:=14828) h36_37 h37_39
private theorem h39_40 : Mixed 14832 14843 := g14831
private theorem h40_41 : Mixed 14843 14844 := r14843
private theorem h41_42 : Mixed 14844 14851 := g14843
private theorem h40_42 : Mixed 14843 14851 := mixed_join (b:=14844) h40_41 h41_42
private theorem h39_42 : Mixed 14832 14851 := mixed_join (b:=14843) h39_40 h40_42
private theorem h36_42 : Mixed 14827 14851 := mixed_join (b:=14832) h36_39 h39_42
private theorem h42_43 : Mixed 14851 14852 := r14851
private theorem h43_44 : Mixed 14852 14867 := g14851
private theorem h44_45 : Mixed 14867 14868 := r14867
private theorem h43_45 : Mixed 14852 14868 := mixed_join (b:=14867) h43_44 h44_45
private theorem h42_45 : Mixed 14851 14868 := mixed_join (b:=14852) h42_43 h43_45
private theorem h45_46 : Mixed 14868 14869 := g14867
private theorem h46_47 : Mixed 14869 14870 := r14869
private theorem h47_48 : Mixed 14870 14879 := g14869
private theorem h46_48 : Mixed 14869 14879 := mixed_join (b:=14870) h46_47 h47_48
private theorem h45_48 : Mixed 14868 14879 := mixed_join (b:=14869) h45_46 h46_48
private theorem h42_48 : Mixed 14851 14879 := mixed_join (b:=14868) h42_45 h45_48
private theorem h36_48 : Mixed 14827 14879 := mixed_join (b:=14851) h36_42 h42_48
private theorem h24_48 : Mixed 14771 14879 := mixed_join (b:=14827) h24_36 h36_48
private theorem h0_48 : Mixed 14683 14879 := mixed_join (b:=14771) h0_24 h24_48
private theorem h48_49 : Mixed 14879 14880 := r14879
private theorem h49_50 : Mixed 14880 14887 := g14879
private theorem h50_51 : Mixed 14887 14888 := r14887
private theorem h49_51 : Mixed 14880 14888 := mixed_join (b:=14887) h49_50 h50_51
private theorem h48_51 : Mixed 14879 14888 := mixed_join (b:=14880) h48_49 h49_51
private theorem h51_52 : Mixed 14888 14891 := g14887
private theorem h52_53 : Mixed 14891 14892 := r14891
private theorem h53_54 : Mixed 14892 14897 := g14891
private theorem h52_54 : Mixed 14891 14897 := mixed_join (b:=14892) h52_53 h53_54
private theorem h51_54 : Mixed 14888 14897 := mixed_join (b:=14891) h51_52 h52_54
private theorem h48_54 : Mixed 14879 14897 := mixed_join (b:=14888) h48_51 h51_54
private theorem h54_55 : Mixed 14897 14898 := r14897
private theorem h55_56 : Mixed 14898 14923 := g14897
private theorem h56_57 : Mixed 14923 14924 := r14923
private theorem h55_57 : Mixed 14898 14924 := mixed_join (b:=14923) h55_56 h56_57
private theorem h54_57 : Mixed 14897 14924 := mixed_join (b:=14898) h54_55 h55_57
private theorem h57_58 : Mixed 14924 14929 := g14923
private theorem h58_59 : Mixed 14929 14930 := r14929
private theorem h59_60 : Mixed 14930 14939 := g14929
private theorem h58_60 : Mixed 14929 14939 := mixed_join (b:=14930) h58_59 h59_60
private theorem h57_60 : Mixed 14924 14939 := mixed_join (b:=14929) h57_58 h58_60
private theorem h54_60 : Mixed 14897 14939 := mixed_join (b:=14924) h54_57 h57_60
private theorem h48_60 : Mixed 14879 14939 := mixed_join (b:=14897) h48_54 h54_60
private theorem h60_61 : Mixed 14939 14940 := r14939
private theorem h61_62 : Mixed 14940 14947 := g14939
private theorem h62_63 : Mixed 14947 14948 := r14947
private theorem h61_63 : Mixed 14940 14948 := mixed_join (b:=14947) h61_62 h62_63
private theorem h60_63 : Mixed 14939 14948 := mixed_join (b:=14940) h60_61 h61_63
private theorem h63_64 : Mixed 14948 14951 := g14947
private theorem h64_65 : Mixed 14951 14952 := r14951
private theorem h65_66 : Mixed 14952 14957 := g14951
private theorem h64_66 : Mixed 14951 14957 := mixed_join (b:=14952) h64_65 h65_66
private theorem h63_66 : Mixed 14948 14957 := mixed_join (b:=14951) h63_64 h64_66
private theorem h60_66 : Mixed 14939 14957 := mixed_join (b:=14948) h60_63 h63_66
private theorem h66_67 : Mixed 14957 14958 := r14957
private theorem h67_68 : Mixed 14958 14969 := g14957
private theorem h68_69 : Mixed 14969 14970 := r14969
private theorem h67_69 : Mixed 14958 14970 := mixed_join (b:=14969) h67_68 h68_69
private theorem h66_69 : Mixed 14957 14970 := mixed_join (b:=14958) h66_67 h67_69
private theorem h69_70 : Mixed 14970 14983 := g14969
private theorem h70_71 : Mixed 14983 14984 := r14983
private theorem h71_72 : Mixed 14984 15013 := g14983
private theorem h70_72 : Mixed 14983 15013 := mixed_join (b:=14984) h70_71 h71_72
private theorem h69_72 : Mixed 14970 15013 := mixed_join (b:=14983) h69_70 h70_72
private theorem h66_72 : Mixed 14957 15013 := mixed_join (b:=14970) h66_69 h69_72
private theorem h60_72 : Mixed 14939 15013 := mixed_join (b:=14957) h60_66 h66_72
private theorem h48_72 : Mixed 14879 15013 := mixed_join (b:=14939) h48_60 h60_72
private theorem h72_73 : Mixed 15013 15014 := r15013
private theorem h73_74 : Mixed 15014 15017 := g15013
private theorem h74_75 : Mixed 15017 15018 := r15017
private theorem h73_75 : Mixed 15014 15018 := mixed_join (b:=15017) h73_74 h74_75
private theorem h72_75 : Mixed 15013 15018 := mixed_join (b:=15014) h72_73 h73_75
private theorem h75_76 : Mixed 15018 15031 := g15017
private theorem h76_77 : Mixed 15031 15032 := r15031
private theorem h77_78 : Mixed 15032 15053 := g15031
private theorem h76_78 : Mixed 15031 15053 := mixed_join (b:=15032) h76_77 h77_78
private theorem h75_78 : Mixed 15018 15053 := mixed_join (b:=15031) h75_76 h76_78
private theorem h72_78 : Mixed 15013 15053 := mixed_join (b:=15018) h72_75 h75_78
private theorem h78_79 : Mixed 15053 15054 := r15053
private theorem h79_80 : Mixed 15054 15061 := g15053
private theorem h80_81 : Mixed 15061 15062 := r15061
private theorem h79_81 : Mixed 15054 15062 := mixed_join (b:=15061) h79_80 h80_81
private theorem h78_81 : Mixed 15053 15062 := mixed_join (b:=15054) h78_79 h79_81
private theorem h81_82 : Mixed 15062 15073 := g15061
private theorem h82_83 : Mixed 15073 15074 := r15073
private theorem h83_84 : Mixed 15074 15077 := g15073
private theorem h82_84 : Mixed 15073 15077 := mixed_join (b:=15074) h82_83 h83_84
private theorem h81_84 : Mixed 15062 15077 := mixed_join (b:=15073) h81_82 h82_84
private theorem h78_84 : Mixed 15053 15077 := mixed_join (b:=15062) h78_81 h81_84
private theorem h72_84 : Mixed 15013 15077 := mixed_join (b:=15053) h72_78 h78_84
private theorem h84_85 : Mixed 15077 15078 := r15077
private theorem h85_86 : Mixed 15078 15083 := g15077
private theorem h86_87 : Mixed 15083 15084 := r15083
private theorem h85_87 : Mixed 15078 15084 := mixed_join (b:=15083) h85_86 h86_87
private theorem h84_87 : Mixed 15077 15084 := mixed_join (b:=15078) h84_85 h85_87
private theorem h87_88 : Mixed 15084 15091 := g15083
private theorem h88_89 : Mixed 15091 15092 := r15091
private theorem h89_90 : Mixed 15092 15101 := g15091
private theorem h88_90 : Mixed 15091 15101 := mixed_join (b:=15092) h88_89 h89_90
private theorem h87_90 : Mixed 15084 15101 := mixed_join (b:=15091) h87_88 h88_90
private theorem h84_90 : Mixed 15077 15101 := mixed_join (b:=15084) h84_87 h87_90
private theorem h90_91 : Mixed 15101 15102 := r15101
private theorem h91_92 : Mixed 15102 15107 := g15101
private theorem h92_93 : Mixed 15107 15108 := r15107
private theorem h91_93 : Mixed 15102 15108 := mixed_join (b:=15107) h91_92 h92_93
private theorem h90_93 : Mixed 15101 15108 := mixed_join (b:=15102) h90_91 h91_93
private theorem h93_94 : Mixed 15108 15121 := g15107
private theorem h94_95 : Mixed 15121 15122 := r15121
private theorem h95_96 : Mixed 15122 15131 := g15121
private theorem h94_96 : Mixed 15121 15131 := mixed_join (b:=15122) h94_95 h95_96
private theorem h93_96 : Mixed 15108 15131 := mixed_join (b:=15121) h93_94 h94_96
private theorem h90_96 : Mixed 15101 15131 := mixed_join (b:=15108) h90_93 h93_96
private theorem h84_96 : Mixed 15077 15131 := mixed_join (b:=15101) h84_90 h90_96
private theorem h72_96 : Mixed 15013 15131 := mixed_join (b:=15077) h72_84 h84_96
private theorem h48_96 : Mixed 14879 15131 := mixed_join (b:=15013) h48_72 h72_96
private theorem h0_96 : Mixed 14683 15131 := mixed_join (b:=14879) h0_48 h48_96
public theorem rows : Mixed 14683 15131 := h0_96
end ButheNumeric.Rect.RectGroup037
