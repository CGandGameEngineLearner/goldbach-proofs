module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup101
private theorem s46061x0_1 : Sum (candidate 46061) 1 192 455 := checked (by decide +kernel)
private theorem p46061x0_1 : Sum (page 46061) 0 32 19991 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46061x1_2 : Sum (page 46061) 32 32 (-16146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46061x0_2 : Sum (page 46061) 0 64 3845 := join (a:=0) (n:=32) (m:=32) (z:=19991) (w:=(-16146)) p46061x0_1 p46061x1_2
private theorem p46061x2_3 : Sum (page 46061) 64 32 (-20554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46061x3_4 : Sum (page 46061) 96 14 22783 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46061x2_4 : Sum (page 46061) 64 46 2229 := join (a:=64) (n:=32) (m:=14) (z:=(-20554)) (w:=22783) p46061x2_3 p46061x3_4
private theorem p46061x0_4 : Sum (page 46061) 0 110 6074 := join (a:=0) (n:=64) (m:=46) (z:=3845) (w:=2229) p46061x0_2 p46061x2_4
private theorem r46061 : Mixed 46061 46062 := rect_one (certify (K:=192) (blocks:=110) (s:=455) (t:=6074) (by decide +kernel) s46061x0_1 p46061x0_4 (by decide +kernel))
private theorem g46061 : Mixed 46062 46073 := from_sparse (skip_interval (n:=11) (w:=0x2012020b8100e02018409202) (by decide +kernel))
private theorem s46073x0_1 : Sum (candidate 46073) 1 192 441 := checked (by decide +kernel)
private theorem p46073x0_1 : Sum (page 46073) 0 32 19990 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46073x1_2 : Sum (page 46073) 32 32 (-16109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46073x0_2 : Sum (page 46073) 0 64 3881 := join (a:=0) (n:=32) (m:=32) (z:=19990) (w:=(-16109)) p46073x0_1 p46073x1_2
private theorem p46073x2_3 : Sum (page 46073) 64 32 (-20542) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46073x3_4 : Sum (page 46073) 96 14 22749 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46073x2_4 : Sum (page 46073) 64 46 2207 := join (a:=64) (n:=32) (m:=14) (z:=(-20542)) (w:=22749) p46073x2_3 p46073x3_4
private theorem p46073x0_4 : Sum (page 46073) 0 110 6088 := join (a:=0) (n:=64) (m:=46) (z:=3881) (w:=2207) p46073x0_2 p46073x2_4
private theorem r46073 : Mixed 46073 46074 := rect_one (certify (K:=192) (blocks:=110) (s:=441) (t:=6088) (by decide +kernel) s46073x0_1 p46073x0_4 (by decide +kernel))
private theorem g46073 : Mixed 46074 46091 := from_sparse (skip_interval (n:=17) (w:=0x2288202202028100602038b41602018103202) (by decide +kernel))
private theorem s46091x0_1 : Sum (candidate 46091) 1 192 433 := checked (by decide +kernel)
private theorem p46091x0_1 : Sum (page 46091) 0 32 19948 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46091x1_2 : Sum (page 46091) 32 32 (-16057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46091x0_2 : Sum (page 46091) 0 64 3891 := join (a:=0) (n:=32) (m:=32) (z:=19948) (w:=(-16057)) p46091x0_1 p46091x1_2
private theorem p46091x2_3 : Sum (page 46091) 64 32 (-20534) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46091x3_4 : Sum (page 46091) 96 14 22739 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46091x2_4 : Sum (page 46091) 64 46 2205 := join (a:=64) (n:=32) (m:=14) (z:=(-20534)) (w:=22739) p46091x2_3 p46091x3_4
private theorem p46091x0_4 : Sum (page 46091) 0 110 6096 := join (a:=0) (n:=64) (m:=46) (z:=3891) (w:=2205) p46091x0_2 p46091x2_4
private theorem r46091 : Mixed 46091 46092 := rect_one (certify (K:=192) (blocks:=110) (s:=433) (t:=6096) (by decide +kernel) s46091x0_1 p46091x0_4 (by decide +kernel))
private theorem g46091 : Mixed 46092 46093 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s46093x0_1 : Sum (candidate 46093) 1 192 449 := checked (by decide +kernel)
private theorem p46093x0_1 : Sum (page 46093) 0 32 19936 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46093x1_2 : Sum (page 46093) 32 32 (-16057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46093x0_2 : Sum (page 46093) 0 64 3879 := join (a:=0) (n:=32) (m:=32) (z:=19936) (w:=(-16057)) p46093x0_1 p46093x1_2
private theorem p46093x2_3 : Sum (page 46093) 64 32 (-20526) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46093x3_4 : Sum (page 46093) 96 14 22727 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46093x2_4 : Sum (page 46093) 64 46 2201 := join (a:=64) (n:=32) (m:=14) (z:=(-20526)) (w:=22727) p46093x2_3 p46093x3_4
private theorem p46093x0_4 : Sum (page 46093) 0 110 6080 := join (a:=0) (n:=64) (m:=46) (z:=3879) (w:=2201) p46093x0_2 p46093x2_4
private theorem r46093 : Mixed 46093 46094 := rect_one (certify (K:=192) (blocks:=110) (s:=449) (t:=6080) (by decide +kernel) s46093x0_1 p46093x0_4 (by decide +kernel))
private theorem g46093 : Mixed 46094 46099 := from_sparse (skip_interval (n:=5) (w:=0x20f8400602) (by decide +kernel))
private theorem s46099x0_1 : Sum (candidate 46099) 1 192 432 := checked (by decide +kernel)
private theorem p46099x0_1 : Sum (page 46099) 0 32 19960 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46099x1_2 : Sum (page 46099) 32 32 (-16066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46099x0_2 : Sum (page 46099) 0 64 3894 := join (a:=0) (n:=32) (m:=32) (z:=19960) (w:=(-16066)) p46099x0_1 p46099x1_2
private theorem p46099x2_3 : Sum (page 46099) 64 32 (-20528) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46099x3_4 : Sum (page 46099) 96 14 22731 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46099x2_4 : Sum (page 46099) 64 46 2203 := join (a:=64) (n:=32) (m:=14) (z:=(-20528)) (w:=22731) p46099x2_3 p46099x3_4
private theorem p46099x0_4 : Sum (page 46099) 0 110 6097 := join (a:=0) (n:=64) (m:=46) (z:=3894) (w:=2203) p46099x0_2 p46099x2_4
private theorem r46099 : Mixed 46099 46100 := rect_one (certify (K:=192) (blocks:=110) (s:=432) (t:=6097) (by decide +kernel) s46099x0_1 p46099x0_4 (by decide +kernel))
private theorem g46099 : Mixed 46100 46103 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s46103x0_1 : Sum (candidate 46103) 1 192 453 := checked (by decide +kernel)
private theorem p46103x0_1 : Sum (page 46103) 0 32 19984 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46103x1_2 : Sum (page 46103) 32 32 (-16090) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46103x0_2 : Sum (page 46103) 0 64 3894 := join (a:=0) (n:=32) (m:=32) (z:=19984) (w:=(-16090)) p46103x0_1 p46103x1_2
private theorem p46103x2_3 : Sum (page 46103) 64 32 (-20538) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46103x3_4 : Sum (page 46103) 96 14 22720 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46103x2_4 : Sum (page 46103) 64 46 2182 := join (a:=64) (n:=32) (m:=14) (z:=(-20538)) (w:=22720) p46103x2_3 p46103x3_4
private theorem p46103x0_4 : Sum (page 46103) 0 110 6076 := join (a:=0) (n:=64) (m:=46) (z:=3894) (w:=2182) p46103x0_2 p46103x2_4
private theorem r46103 : Mixed 46103 46104 := rect_one (certify (K:=192) (blocks:=110) (s:=453) (t:=6076) (by decide +kernel) s46103x0_1 p46103x0_4 (by decide +kernel))
private theorem g46103 : Mixed 46104 46133 := from_sparse (skip_interval (n:=29) (w:=0x401809461060808120403808220801808d604028080620068086204048080a08) (by decide +kernel))
private theorem s46133x0_1 : Sum (candidate 46133) 1 192 393 := checked (by decide +kernel)
private theorem p46133x0_1 : Sum (page 46133) 0 32 19924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46133x1_2 : Sum (page 46133) 32 32 (-16006) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46133x0_2 : Sum (page 46133) 0 64 3918 := join (a:=0) (n:=32) (m:=32) (z:=19924) (w:=(-16006)) p46133x0_1 p46133x1_2
private theorem p46133x2_3 : Sum (page 46133) 64 32 (-20478) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46133x3_4 : Sum (page 46133) 96 14 22696 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46133x2_4 : Sum (page 46133) 64 46 2218 := join (a:=64) (n:=32) (m:=14) (z:=(-20478)) (w:=22696) p46133x2_3 p46133x3_4
private theorem p46133x0_4 : Sum (page 46133) 0 110 6136 := join (a:=0) (n:=64) (m:=46) (z:=3918) (w:=2218) p46133x0_2 p46133x2_4
private theorem r46133 : Mixed 46133 46134 := rect_one (certify (K:=192) (blocks:=110) (s:=393) (t:=6136) (by decide +kernel) s46133x0_1 p46133x0_4 (by decide +kernel))
private theorem g46133 : Mixed 46134 46141 := from_sparse (skip_interval (n:=7) (w:=0x103a02018200a02) (by decide +kernel))
private theorem s46141x0_1 : Sum (candidate 46141) 1 192 420 := checked (by decide +kernel)
private theorem p46141x0_1 : Sum (page 46141) 0 32 19962 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46141x1_2 : Sum (page 46141) 32 32 (-16039) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46141x0_2 : Sum (page 46141) 0 64 3923 := join (a:=0) (n:=32) (m:=32) (z:=19962) (w:=(-16039)) p46141x0_1 p46141x1_2
private theorem p46141x2_3 : Sum (page 46141) 64 32 (-20512) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46141x3_4 : Sum (page 46141) 96 14 22698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46141x2_4 : Sum (page 46141) 64 46 2186 := join (a:=64) (n:=32) (m:=14) (z:=(-20512)) (w:=22698) p46141x2_3 p46141x3_4
private theorem p46141x0_4 : Sum (page 46141) 0 110 6109 := join (a:=0) (n:=64) (m:=46) (z:=3923) (w:=2186) p46141x0_2 p46141x2_4
private theorem r46141 : Mixed 46141 46142 := rect_one (certify (K:=192) (blocks:=110) (s:=420) (t:=6109) (by decide +kernel) s46141x0_1 p46141x0_4 (by decide +kernel))
private theorem g46141 : Mixed 46142 46147 := from_sparse (skip_interval (n:=5) (w:=0x2029003602) (by decide +kernel))
private theorem s46147x0_1 : Sum (candidate 46147) 1 192 465 := checked (by decide +kernel)
private theorem p46147x0_1 : Sum (page 46147) 0 32 19928 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46147x1_2 : Sum (page 46147) 32 32 (-16058) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46147x0_2 : Sum (page 46147) 0 64 3870 := join (a:=0) (n:=32) (m:=32) (z:=19928) (w:=(-16058)) p46147x0_1 p46147x1_2
private theorem p46147x2_3 : Sum (page 46147) 64 32 (-20523) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46147x3_4 : Sum (page 46147) 96 14 22717 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46147x2_4 : Sum (page 46147) 64 46 2194 := join (a:=64) (n:=32) (m:=14) (z:=(-20523)) (w:=22717) p46147x2_3 p46147x3_4
private theorem p46147x0_4 : Sum (page 46147) 0 110 6064 := join (a:=0) (n:=64) (m:=46) (z:=3870) (w:=2194) p46147x0_2 p46147x2_4
private theorem r46147 : Mixed 46147 46148 := rect_one (certify (K:=192) (blocks:=110) (s:=465) (t:=6064) (by decide +kernel) s46147x0_1 p46147x0_4 (by decide +kernel))
private theorem g46147 : Mixed 46148 46153 := from_sparse (skip_interval (n:=5) (w:=0x8038080604) (by decide +kernel))
private theorem s46153x0_1 : Sum (candidate 46153) 1 192 497 := checked (by decide +kernel)
private theorem p46153x0_1 : Sum (page 46153) 0 32 19970 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46153x1_2 : Sum (page 46153) 32 32 (-16149) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46153x0_2 : Sum (page 46153) 0 64 3821 := join (a:=0) (n:=32) (m:=32) (z:=19970) (w:=(-16149)) p46153x0_1 p46153x1_2
private theorem p46153x2_3 : Sum (page 46153) 64 32 (-20503) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46153x3_4 : Sum (page 46153) 96 14 22714 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46153x2_4 : Sum (page 46153) 64 46 2211 := join (a:=64) (n:=32) (m:=14) (z:=(-20503)) (w:=22714) p46153x2_3 p46153x3_4
private theorem p46153x0_4 : Sum (page 46153) 0 110 6032 := join (a:=0) (n:=64) (m:=46) (z:=3821) (w:=2211) p46153x0_2 p46153x2_4
private theorem r46153 : Mixed 46153 46154 := rect_one (certify (K:=192) (blocks:=110) (s:=497) (t:=6032) (by decide +kernel) s46153x0_1 p46153x0_4 (by decide +kernel))
private theorem g46153 : Mixed 46154 46171 := from_sparse (skip_interval (n:=17) (w:=0x2448200602028101a02048403e02328100602) (by decide +kernel))
private theorem s46171x0_1 : Sum (candidate 46171) 1 192 479 := checked (by decide +kernel)
private theorem p46171x0_1 : Sum (page 46171) 0 32 19914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46171x1_2 : Sum (page 46171) 32 32 (-16079) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46171x0_2 : Sum (page 46171) 0 64 3835 := join (a:=0) (n:=32) (m:=32) (z:=19914) (w:=(-16079)) p46171x0_1 p46171x1_2
private theorem p46171x2_3 : Sum (page 46171) 64 32 (-20499) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46171x3_4 : Sum (page 46171) 96 14 22714 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46171x2_4 : Sum (page 46171) 64 46 2215 := join (a:=64) (n:=32) (m:=14) (z:=(-20499)) (w:=22714) p46171x2_3 p46171x3_4
private theorem p46171x0_4 : Sum (page 46171) 0 110 6050 := join (a:=0) (n:=64) (m:=46) (z:=3835) (w:=2215) p46171x0_2 p46171x2_4
private theorem r46171 : Mixed 46171 46172 := rect_one (certify (K:=192) (blocks:=110) (s:=479) (t:=6050) (by decide +kernel) s46171x0_1 p46171x0_4 (by decide +kernel))
private theorem g46171 : Mixed 46172 46181 := from_sparse (skip_interval (n:=9) (w:=0x4048087a200c8080604) (by decide +kernel))
private theorem s46181x0_1 : Sum (candidate 46181) 1 192 457 := checked (by decide +kernel)
private theorem p46181x0_1 : Sum (page 46181) 0 32 19931 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46181x1_2 : Sum (page 46181) 32 32 (-16099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46181x0_2 : Sum (page 46181) 0 64 3832 := join (a:=0) (n:=32) (m:=32) (z:=19931) (w:=(-16099)) p46181x0_1 p46181x1_2
private theorem p46181x2_3 : Sum (page 46181) 64 32 (-20489) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46181x3_4 : Sum (page 46181) 96 14 22729 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46181x2_4 : Sum (page 46181) 64 46 2240 := join (a:=64) (n:=32) (m:=14) (z:=(-20489)) (w:=22729) p46181x2_3 p46181x3_4
private theorem p46181x0_4 : Sum (page 46181) 0 110 6072 := join (a:=0) (n:=64) (m:=46) (z:=3832) (w:=2240) p46181x0_2 p46181x2_4
private theorem r46181 : Mixed 46181 46182 := rect_one (certify (K:=192) (blocks:=110) (s:=457) (t:=6072) (by decide +kernel) s46181x0_1 p46181x0_4 (by decide +kernel))
private theorem g46181 : Mixed 46182 46183 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s46183x0_1 : Sum (candidate 46183) 1 192 443 := checked (by decide +kernel)
private theorem p46183x0_1 : Sum (page 46183) 0 32 19932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46183x1_2 : Sum (page 46183) 32 32 (-16075) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46183x0_2 : Sum (page 46183) 0 64 3857 := join (a:=0) (n:=32) (m:=32) (z:=19932) (w:=(-16075)) p46183x0_1 p46183x1_2
private theorem p46183x2_3 : Sum (page 46183) 64 32 (-20494) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46183x3_4 : Sum (page 46183) 96 14 22723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46183x2_4 : Sum (page 46183) 64 46 2229 := join (a:=64) (n:=32) (m:=14) (z:=(-20494)) (w:=22723) p46183x2_3 p46183x3_4
private theorem p46183x0_4 : Sum (page 46183) 0 110 6086 := join (a:=0) (n:=64) (m:=46) (z:=3857) (w:=2229) p46183x0_2 p46183x2_4
private theorem r46183 : Mixed 46183 46184 := rect_one (certify (K:=192) (blocks:=110) (s:=443) (t:=6086) (by decide +kernel) s46183x0_1 p46183x0_4 (by decide +kernel))
private theorem g46183 : Mixed 46184 46187 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s46187x0_1 : Sum (candidate 46187) 1 192 455 := checked (by decide +kernel)
private theorem p46187x0_1 : Sum (page 46187) 0 32 19937 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46187x1_2 : Sum (page 46187) 32 32 (-16067) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46187x0_2 : Sum (page 46187) 0 64 3870 := join (a:=0) (n:=32) (m:=32) (z:=19937) (w:=(-16067)) p46187x0_1 p46187x1_2
private theorem p46187x2_3 : Sum (page 46187) 64 32 (-20493) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46187x3_4 : Sum (page 46187) 96 14 22697 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46187x2_4 : Sum (page 46187) 64 46 2204 := join (a:=64) (n:=32) (m:=14) (z:=(-20493)) (w:=22697) p46187x2_3 p46187x3_4
private theorem p46187x0_4 : Sum (page 46187) 0 110 6074 := join (a:=0) (n:=64) (m:=46) (z:=3870) (w:=2204) p46187x0_2 p46187x2_4
private theorem r46187 : Mixed 46187 46188 := rect_one (certify (K:=192) (blocks:=110) (s:=455) (t:=6074) (by decide +kernel) s46187x0_1 p46187x0_4 (by decide +kernel))
private theorem g46187 : Mixed 46188 46199 := from_sparse (skip_interval (n:=11) (w:=0x83604028080e10018081604) (by decide +kernel))
private theorem s46199x0_1 : Sum (candidate 46199) 1 192 446 := checked (by decide +kernel)
private theorem p46199x0_1 : Sum (page 46199) 0 32 19997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46199x1_2 : Sum (page 46199) 32 32 (-16088) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46199x0_2 : Sum (page 46199) 0 64 3909 := join (a:=0) (n:=32) (m:=32) (z:=19997) (w:=(-16088)) p46199x0_1 p46199x1_2
private theorem p46199x2_3 : Sum (page 46199) 64 32 (-20549) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46199x3_4 : Sum (page 46199) 96 14 22723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46199x2_4 : Sum (page 46199) 64 46 2174 := join (a:=64) (n:=32) (m:=14) (z:=(-20549)) (w:=22723) p46199x2_3 p46199x3_4
private theorem p46199x0_4 : Sum (page 46199) 0 110 6083 := join (a:=0) (n:=64) (m:=46) (z:=3909) (w:=2174) p46199x0_2 p46199x2_4
private theorem r46199 : Mixed 46199 46200 := rect_one (certify (K:=192) (blocks:=110) (s:=446) (t:=6083) (by decide +kernel) s46199x0_1 p46199x0_4 (by decide +kernel))
private theorem g46199 : Mixed 46200 46219 := from_sparse (skip_interval (n:=19) (w:=0x8e208048084a04058080680188080a04018085e08) (by decide +kernel))
private theorem s46219x0_1 : Sum (candidate 46219) 1 192 449 := checked (by decide +kernel)
private theorem p46219x0_1 : Sum (page 46219) 0 32 19850 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46219x1_2 : Sum (page 46219) 32 32 (-15987) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46219x0_2 : Sum (page 46219) 0 64 3863 := join (a:=0) (n:=32) (m:=32) (z:=19850) (w:=(-15987)) p46219x0_1 p46219x1_2
private theorem p46219x2_3 : Sum (page 46219) 64 32 (-20502) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46219x3_4 : Sum (page 46219) 96 14 22719 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46219x2_4 : Sum (page 46219) 64 46 2217 := join (a:=64) (n:=32) (m:=14) (z:=(-20502)) (w:=22719) p46219x2_3 p46219x3_4
private theorem p46219x0_4 : Sum (page 46219) 0 110 6080 := join (a:=0) (n:=64) (m:=46) (z:=3863) (w:=2217) p46219x0_2 p46219x2_4
private theorem r46219 : Mixed 46219 46220 := rect_one (certify (K:=192) (blocks:=110) (s:=449) (t:=6080) (by decide +kernel) s46219x0_1 p46219x0_4 (by decide +kernel))
private theorem g46219 : Mixed 46220 46229 := from_sparse (skip_interval (n:=9) (w:=0x4018083210088080604) (by decide +kernel))
private theorem s46229x0_1 : Sum (candidate 46229) 1 192 469 := checked (by decide +kernel)
private theorem s46229x1_2 : Sum (candidate 46229) 193 1 44 := checked (by decide +kernel)
private theorem s46229x0_2 : Sum (candidate 46229) 1 193 513 := join (a:=1) (n:=192) (m:=1) (z:=469) (w:=44) s46229x0_1 s46229x1_2
private theorem p46229x0_1 : Sum (page 46229) 0 32 19917 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46229x1_2 : Sum (page 46229) 32 32 (-16039) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46229x0_2 : Sum (page 46229) 0 64 3878 := join (a:=0) (n:=32) (m:=32) (z:=19917) (w:=(-16039)) p46229x0_1 p46229x1_2
private theorem p46229x2_3 : Sum (page 46229) 64 32 (-20529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46229x3_4 : Sum (page 46229) 96 13 19613 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46229x2_4 : Sum (page 46229) 64 45 (-916) := join (a:=64) (n:=32) (m:=13) (z:=(-20529)) (w:=19613) p46229x2_3 p46229x3_4
private theorem p46229x0_4 : Sum (page 46229) 0 109 2962 := join (a:=0) (n:=64) (m:=45) (z:=3878) (w:=(-916)) p46229x0_2 p46229x2_4
private theorem r46229 : Mixed 46229 46230 := rect_one (certify (K:=193) (blocks:=109) (s:=513) (t:=2962) (by decide +kernel) s46229x0_2 p46229x0_4 (by decide +kernel))
private theorem g46229 : Mixed 46230 46237 := from_sparse (skip_interval (n:=7) (w:=0x100a0204820a602) (by decide +kernel))
private theorem s46237x0_1 : Sum (candidate 46237) 1 192 429 := checked (by decide +kernel)
private theorem s46237x1_2 : Sum (candidate 46237) 193 1 46 := checked (by decide +kernel)
private theorem s46237x0_2 : Sum (candidate 46237) 1 193 475 := join (a:=1) (n:=192) (m:=1) (z:=429) (w:=46) s46237x0_1 s46237x1_2
private theorem p46237x0_1 : Sum (page 46237) 0 32 19917 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46237x1_2 : Sum (page 46237) 32 32 (-16042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46237x0_2 : Sum (page 46237) 0 64 3875 := join (a:=0) (n:=32) (m:=32) (z:=19917) (w:=(-16042)) p46237x0_1 p46237x1_2
private theorem p46237x2_3 : Sum (page 46237) 64 32 (-20493) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46237x3_4 : Sum (page 46237) 96 13 19618 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46237x2_4 : Sum (page 46237) 64 45 (-875) := join (a:=64) (n:=32) (m:=13) (z:=(-20493)) (w:=19618) p46237x2_3 p46237x3_4
private theorem p46237x0_4 : Sum (page 46237) 0 109 3000 := join (a:=0) (n:=64) (m:=45) (z:=3875) (w:=(-875)) p46237x0_2 p46237x2_4
private theorem r46237 : Mixed 46237 46238 := rect_one (certify (K:=193) (blocks:=109) (s:=475) (t:=3000) (by decide +kernel) s46237x0_2 p46237x0_4 (by decide +kernel))
private theorem g46237 : Mixed 46238 46261 := from_sparse (skip_interval (n:=23) (w:=0x114e02018400a020b810a20203820ce02018110602068800602) (by decide +kernel))
private theorem s46261x0_1 : Sum (candidate 46261) 1 192 395 := checked (by decide +kernel)
private theorem s46261x1_2 : Sum (candidate 46261) 193 1 40 := checked (by decide +kernel)
private theorem s46261x0_2 : Sum (candidate 46261) 1 193 435 := join (a:=1) (n:=192) (m:=1) (z:=395) (w:=40) s46261x0_1 s46261x1_2
private theorem p46261x0_1 : Sum (page 46261) 0 32 19884 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46261x1_2 : Sum (page 46261) 32 32 (-15992) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46261x0_2 : Sum (page 46261) 0 64 3892 := join (a:=0) (n:=32) (m:=32) (z:=19884) (w:=(-15992)) p46261x0_1 p46261x1_2
private theorem p46261x2_3 : Sum (page 46261) 64 32 (-20470) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46261x3_4 : Sum (page 46261) 96 13 19618 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46261x2_4 : Sum (page 46261) 64 45 (-852) := join (a:=64) (n:=32) (m:=13) (z:=(-20470)) (w:=19618) p46261x2_3 p46261x3_4
private theorem p46261x0_4 : Sum (page 46261) 0 109 3040 := join (a:=0) (n:=64) (m:=45) (z:=3892) (w:=(-852)) p46261x0_2 p46261x2_4
private theorem r46261 : Mixed 46261 46262 := rect_one (certify (K:=193) (blocks:=109) (s:=435) (t:=3040) (by decide +kernel) s46261x0_2 p46261x0_4 (by decide +kernel))
private theorem g46261 : Mixed 46262 46271 := from_sparse (skip_interval (n:=9) (w:=0x2048101a02028200602) (by decide +kernel))
private theorem s46271x0_1 : Sum (candidate 46271) 1 192 390 := checked (by decide +kernel)
private theorem s46271x1_2 : Sum (candidate 46271) 193 1 37 := checked (by decide +kernel)
private theorem s46271x0_2 : Sum (candidate 46271) 1 193 427 := join (a:=1) (n:=192) (m:=1) (z:=390) (w:=37) s46271x0_1 s46271x1_2
private theorem p46271x0_1 : Sum (page 46271) 0 32 19886 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46271x1_2 : Sum (page 46271) 32 32 (-16009) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46271x0_2 : Sum (page 46271) 0 64 3877 := join (a:=0) (n:=32) (m:=32) (z:=19886) (w:=(-16009)) p46271x0_1 p46271x1_2
private theorem p46271x2_3 : Sum (page 46271) 64 32 (-20430) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46271x3_4 : Sum (page 46271) 96 13 19601 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46271x2_4 : Sum (page 46271) 64 45 (-829) := join (a:=64) (n:=32) (m:=13) (z:=(-20430)) (w:=19601) p46271x2_3 p46271x3_4
private theorem p46271x0_4 : Sum (page 46271) 0 109 3048 := join (a:=0) (n:=64) (m:=45) (z:=3877) (w:=(-829)) p46271x0_2 p46271x2_4
private theorem r46271 : Mixed 46271 46272 := rect_one (certify (K:=193) (blocks:=109) (s:=427) (t:=3048) (by decide +kernel) s46271x0_2 p46271x0_4 (by decide +kernel))
private theorem g46271 : Mixed 46272 46273 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s46273x0_1 : Sum (candidate 46273) 1 192 382 := checked (by decide +kernel)
private theorem s46273x1_2 : Sum (candidate 46273) 193 1 37 := checked (by decide +kernel)
private theorem s46273x0_2 : Sum (candidate 46273) 1 193 419 := join (a:=1) (n:=192) (m:=1) (z:=382) (w:=37) s46273x0_1 s46273x1_2
private theorem p46273x0_1 : Sum (page 46273) 0 32 19889 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46273x1_2 : Sum (page 46273) 32 32 (-16019) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46273x0_2 : Sum (page 46273) 0 64 3870 := join (a:=0) (n:=32) (m:=32) (z:=19889) (w:=(-16019)) p46273x0_1 p46273x1_2
private theorem p46273x2_3 : Sum (page 46273) 64 32 (-20404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46273x3_4 : Sum (page 46273) 96 13 19590 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46273x2_4 : Sum (page 46273) 64 45 (-814) := join (a:=64) (n:=32) (m:=13) (z:=(-20404)) (w:=19590) p46273x2_3 p46273x3_4
private theorem p46273x0_4 : Sum (page 46273) 0 109 3056 := join (a:=0) (n:=64) (m:=45) (z:=3870) (w:=(-814)) p46273x0_2 p46273x2_4
private theorem r46273 : Mixed 46273 46274 := rect_one (certify (K:=193) (blocks:=109) (s:=419) (t:=3056) (by decide +kernel) s46273x0_2 p46273x0_4 (by decide +kernel))
private theorem g46273 : Mixed 46274 46279 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s46279x0_1 : Sum (candidate 46279) 1 192 429 := checked (by decide +kernel)
private theorem s46279x1_2 : Sum (candidate 46279) 193 1 38 := checked (by decide +kernel)
private theorem s46279x0_2 : Sum (candidate 46279) 1 193 467 := join (a:=1) (n:=192) (m:=1) (z:=429) (w:=38) s46279x0_1 s46279x1_2
private theorem p46279x0_1 : Sum (page 46279) 0 32 19896 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46279x1_2 : Sum (page 46279) 32 32 (-16056) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46279x0_2 : Sum (page 46279) 0 64 3840 := join (a:=0) (n:=32) (m:=32) (z:=19896) (w:=(-16056)) p46279x0_1 p46279x1_2
private theorem p46279x2_3 : Sum (page 46279) 64 32 (-20414) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46279x3_4 : Sum (page 46279) 96 13 19582 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46279x2_4 : Sum (page 46279) 64 45 (-832) := join (a:=64) (n:=32) (m:=13) (z:=(-20414)) (w:=19582) p46279x2_3 p46279x3_4
private theorem p46279x0_4 : Sum (page 46279) 0 109 3008 := join (a:=0) (n:=64) (m:=45) (z:=3840) (w:=(-832)) p46279x0_2 p46279x2_4
private theorem r46279 : Mixed 46279 46280 := rect_one (certify (K:=193) (blocks:=109) (s:=467) (t:=3008) (by decide +kernel) s46279x0_2 p46279x0_4 (by decide +kernel))
private theorem g46279 : Mixed 46280 46301 := from_sparse (skip_interval (n:=21) (w:=0x4018088608028080604038085210048080a040f8080608) (by decide +kernel))
private theorem s46301x0_1 : Sum (candidate 46301) 1 192 411 := checked (by decide +kernel)
private theorem s46301x1_2 : Sum (candidate 46301) 193 1 39 := checked (by decide +kernel)
private theorem s46301x0_2 : Sum (candidate 46301) 1 193 450 := join (a:=1) (n:=192) (m:=1) (z:=411) (w:=39) s46301x0_1 s46301x1_2
private theorem p46301x0_1 : Sum (page 46301) 0 32 19881 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46301x1_2 : Sum (page 46301) 32 32 (-16025) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46301x0_2 : Sum (page 46301) 0 64 3856 := join (a:=0) (n:=32) (m:=32) (z:=19881) (w:=(-16025)) p46301x0_1 p46301x1_2
private theorem p46301x2_3 : Sum (page 46301) 64 32 (-20402) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46301x3_4 : Sum (page 46301) 96 13 19571 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46301x2_4 : Sum (page 46301) 64 45 (-831) := join (a:=64) (n:=32) (m:=13) (z:=(-20402)) (w:=19571) p46301x2_3 p46301x3_4
private theorem p46301x0_4 : Sum (page 46301) 0 109 3025 := join (a:=0) (n:=64) (m:=45) (z:=3856) (w:=(-831)) p46301x0_2 p46301x2_4
private theorem r46301 : Mixed 46301 46302 := rect_one (certify (K:=193) (blocks:=109) (s:=450) (t:=3025) (by decide +kernel) s46301x0_2 p46301x0_4 (by decide +kernel))
private theorem g46301 : Mixed 46302 46307 := from_sparse (skip_interval (n:=5) (w:=0x20d8802602) (by decide +kernel))
private theorem s46307x0_1 : Sum (candidate 46307) 1 192 402 := checked (by decide +kernel)
private theorem s46307x1_2 : Sum (candidate 46307) 193 1 36 := checked (by decide +kernel)
private theorem s46307x0_2 : Sum (candidate 46307) 1 193 438 := join (a:=1) (n:=192) (m:=1) (z:=402) (w:=36) s46307x0_1 s46307x1_2
private theorem p46307x0_1 : Sum (page 46307) 0 32 19907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46307x1_2 : Sum (page 46307) 32 32 (-16057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46307x0_2 : Sum (page 46307) 0 64 3850 := join (a:=0) (n:=32) (m:=32) (z:=19907) (w:=(-16057)) p46307x0_1 p46307x1_2
private theorem p46307x2_3 : Sum (page 46307) 64 32 (-20376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46307x3_4 : Sum (page 46307) 96 13 19563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46307x2_4 : Sum (page 46307) 64 45 (-813) := join (a:=64) (n:=32) (m:=13) (z:=(-20376)) (w:=19563) p46307x2_3 p46307x3_4
private theorem p46307x0_4 : Sum (page 46307) 0 109 3037 := join (a:=0) (n:=64) (m:=45) (z:=3850) (w:=(-813)) p46307x0_2 p46307x2_4
private theorem r46307 : Mixed 46307 46308 := rect_one (certify (K:=193) (blocks:=109) (s:=438) (t:=3037) (by decide +kernel) s46307x0_2 p46307x0_4 (by decide +kernel))
private theorem g46307 : Mixed 46308 46309 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s46309x0_1 : Sum (candidate 46309) 1 192 401 := checked (by decide +kernel)
private theorem s46309x1_2 : Sum (candidate 46309) 193 1 32 := checked (by decide +kernel)
private theorem s46309x0_2 : Sum (candidate 46309) 1 193 433 := join (a:=1) (n:=192) (m:=1) (z:=401) (w:=32) s46309x0_1 s46309x1_2
private theorem p46309x0_1 : Sum (page 46309) 0 32 19913 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46309x1_2 : Sum (page 46309) 32 32 (-16058) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46309x0_2 : Sum (page 46309) 0 64 3855 := join (a:=0) (n:=32) (m:=32) (z:=19913) (w:=(-16058)) p46309x0_1 p46309x1_2
private theorem p46309x2_3 : Sum (page 46309) 64 32 (-20386) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46309x3_4 : Sum (page 46309) 96 13 19573 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46309x2_4 : Sum (page 46309) 64 45 (-813) := join (a:=64) (n:=32) (m:=13) (z:=(-20386)) (w:=19573) p46309x2_3 p46309x3_4
private theorem p46309x0_4 : Sum (page 46309) 0 109 3042 := join (a:=0) (n:=64) (m:=45) (z:=3855) (w:=(-813)) p46309x0_2 p46309x2_4
private theorem r46309 : Mixed 46309 46310 := rect_one (certify (K:=193) (blocks:=109) (s:=433) (t:=3042) (by decide +kernel) s46309x0_2 p46309x0_4 (by decide +kernel))
private theorem g46309 : Mixed 46310 46327 := from_sparse (skip_interval (n:=17) (w:=0x20c8101202058400e02018100a020e8200602) (by decide +kernel))
private theorem s46327x0_1 : Sum (candidate 46327) 1 192 497 := checked (by decide +kernel)
private theorem s46327x1_2 : Sum (candidate 46327) 193 1 32 := checked (by decide +kernel)
private theorem s46327x0_2 : Sum (candidate 46327) 1 193 529 := join (a:=1) (n:=192) (m:=1) (z:=497) (w:=32) s46327x0_1 s46327x1_2
private theorem p46327x0_1 : Sum (page 46327) 0 32 19838 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46327x1_2 : Sum (page 46327) 32 32 (-15995) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46327x0_2 : Sum (page 46327) 0 64 3843 := join (a:=0) (n:=32) (m:=32) (z:=19838) (w:=(-15995)) p46327x0_1 p46327x1_2
private theorem p46327x2_3 : Sum (page 46327) 64 32 (-20426) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46327x3_4 : Sum (page 46327) 96 13 19529 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46327x2_4 : Sum (page 46327) 64 45 (-897) := join (a:=64) (n:=32) (m:=13) (z:=(-20426)) (w:=19529) p46327x2_3 p46327x3_4
private theorem p46327x0_4 : Sum (page 46327) 0 109 2946 := join (a:=0) (n:=64) (m:=45) (z:=3843) (w:=(-897)) p46327x0_2 p46327x2_4
private theorem r46327 : Mixed 46327 46328 := rect_one (certify (K:=193) (blocks:=109) (s:=529) (t:=2946) (by decide +kernel) s46327x0_2 p46327x0_4 (by decide +kernel))
private theorem g46327 : Mixed 46328 46337 := from_sparse (skip_interval (n:=9) (w:=0xb5018080e04358080608) (by decide +kernel))
private theorem s46337x0_1 : Sum (candidate 46337) 1 192 500 := checked (by decide +kernel)
private theorem s46337x1_2 : Sum (candidate 46337) 193 1 34 := checked (by decide +kernel)
private theorem s46337x0_2 : Sum (candidate 46337) 1 193 534 := join (a:=1) (n:=192) (m:=1) (z:=500) (w:=34) s46337x0_1 s46337x1_2
private theorem p46337x0_1 : Sum (page 46337) 0 32 19868 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46337x1_2 : Sum (page 46337) 32 32 (-15997) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46337x0_2 : Sum (page 46337) 0 64 3871 := join (a:=0) (n:=32) (m:=32) (z:=19868) (w:=(-15997)) p46337x0_1 p46337x1_2
private theorem p46337x2_3 : Sum (page 46337) 64 32 (-20434) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46337x3_4 : Sum (page 46337) 96 13 19504 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46337x2_4 : Sum (page 46337) 64 45 (-930) := join (a:=64) (n:=32) (m:=13) (z:=(-20434)) (w:=19504) p46337x2_3 p46337x3_4
private theorem p46337x0_4 : Sum (page 46337) 0 109 2941 := join (a:=0) (n:=64) (m:=45) (z:=3871) (w:=(-930)) p46337x0_2 p46337x2_4
private theorem r46337 : Mixed 46337 46338 := rect_one (certify (K:=193) (blocks:=109) (s:=534) (t:=2941) (by decide +kernel) s46337x0_2 p46337x0_4 (by decide +kernel))
private theorem g46337 : Mixed 46338 46349 := from_sparse (skip_interval (n:=11) (w:=0x10060202820f202048112a02) (by decide +kernel))
private theorem s46349x0_1 : Sum (candidate 46349) 1 192 517 := checked (by decide +kernel)
private theorem s46349x1_2 : Sum (candidate 46349) 193 1 25 := checked (by decide +kernel)
private theorem s46349x0_2 : Sum (candidate 46349) 1 193 542 := join (a:=1) (n:=192) (m:=1) (z:=517) (w:=25) s46349x0_1 s46349x1_2
private theorem p46349x0_1 : Sum (page 46349) 0 32 19829 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46349x1_2 : Sum (page 46349) 32 32 (-15916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46349x0_2 : Sum (page 46349) 0 64 3913 := join (a:=0) (n:=32) (m:=32) (z:=19829) (w:=(-15916)) p46349x0_1 p46349x1_2
private theorem p46349x2_3 : Sum (page 46349) 64 32 (-20473) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46349x3_4 : Sum (page 46349) 96 13 19493 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46349x2_4 : Sum (page 46349) 64 45 (-980) := join (a:=64) (n:=32) (m:=13) (z:=(-20473)) (w:=19493) p46349x2_3 p46349x3_4
private theorem p46349x0_4 : Sum (page 46349) 0 109 2933 := join (a:=0) (n:=64) (m:=45) (z:=3913) (w:=(-980)) p46349x0_2 p46349x2_4
private theorem r46349 : Mixed 46349 46350 := rect_one (certify (K:=193) (blocks:=109) (s:=542) (t:=2933) (by decide +kernel) s46349x0_2 p46349x0_4 (by decide +kernel))
private theorem g46349 : Mixed 46350 46351 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s46351x0_1 : Sum (candidate 46351) 1 192 536 := checked (by decide +kernel)
private theorem s46351x1_2 : Sum (candidate 46351) 193 1 23 := checked (by decide +kernel)
private theorem s46351x0_2 : Sum (candidate 46351) 1 193 559 := join (a:=1) (n:=192) (m:=1) (z:=536) (w:=23) s46351x0_1 s46351x1_2
private theorem p46351x0_1 : Sum (page 46351) 0 32 19848 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46351x1_2 : Sum (page 46351) 32 32 (-15943) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46351x0_2 : Sum (page 46351) 0 64 3905 := join (a:=0) (n:=32) (m:=32) (z:=19848) (w:=(-15943)) p46351x0_1 p46351x1_2
private theorem p46351x2_3 : Sum (page 46351) 64 32 (-20488) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46351x3_4 : Sum (page 46351) 96 13 19499 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46351x2_4 : Sum (page 46351) 64 45 (-989) := join (a:=64) (n:=32) (m:=13) (z:=(-20488)) (w:=19499) p46351x2_3 p46351x3_4
private theorem p46351x0_4 : Sum (page 46351) 0 109 2916 := join (a:=0) (n:=64) (m:=45) (z:=3905) (w:=(-989)) p46351x0_2 p46351x2_4
private theorem r46351 : Mixed 46351 46352 := rect_one (certify (K:=193) (blocks:=109) (s:=559) (t:=2916) (by decide +kernel) s46351x0_2 p46351x0_4 (by decide +kernel))
private theorem g46351 : Mixed 46352 46381 := from_sparse (skip_interval (n:=29) (w:=0x40980812083e8089e0401808b220638080604238080e080d8092e04028080610) (by decide +kernel))
private theorem s46381x0_1 : Sum (candidate 46381) 1 192 469 := checked (by decide +kernel)
private theorem s46381x1_2 : Sum (candidate 46381) 193 1 21 := checked (by decide +kernel)
private theorem s46381x0_2 : Sum (candidate 46381) 1 193 490 := join (a:=1) (n:=192) (m:=1) (z:=469) (w:=21) s46381x0_1 s46381x1_2
private theorem p46381x0_1 : Sum (page 46381) 0 32 19856 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46381x1_2 : Sum (page 46381) 32 32 (-16007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46381x0_2 : Sum (page 46381) 0 64 3849 := join (a:=0) (n:=32) (m:=32) (z:=19856) (w:=(-16007)) p46381x0_1 p46381x1_2
private theorem p46381x2_3 : Sum (page 46381) 64 32 (-20398) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46381x3_4 : Sum (page 46381) 96 13 19534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46381x2_4 : Sum (page 46381) 64 45 (-864) := join (a:=64) (n:=32) (m:=13) (z:=(-20398)) (w:=19534) p46381x2_3 p46381x3_4
private theorem p46381x0_4 : Sum (page 46381) 0 109 2985 := join (a:=0) (n:=64) (m:=45) (z:=3849) (w:=(-864)) p46381x0_2 p46381x2_4
private theorem r46381 : Mixed 46381 46382 := rect_one (certify (K:=193) (blocks:=109) (s:=490) (t:=2985) (by decide +kernel) s46381x0_2 p46381x0_4 (by decide +kernel))
private theorem g46381 : Mixed 46382 46399 := from_sparse (skip_interval (n:=17) (w:=0x2068101202088202e02018101602028400602) (by decide +kernel))
private theorem s46399x0_1 : Sum (candidate 46399) 1 192 442 := checked (by decide +kernel)
private theorem s46399x1_2 : Sum (candidate 46399) 193 1 16 := checked (by decide +kernel)
private theorem s46399x0_2 : Sum (candidate 46399) 1 193 458 := join (a:=1) (n:=192) (m:=1) (z:=442) (w:=16) s46399x0_1 s46399x1_2
private theorem p46399x0_1 : Sum (page 46399) 0 32 19830 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46399x1_2 : Sum (page 46399) 32 32 (-15955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46399x0_2 : Sum (page 46399) 0 64 3875 := join (a:=0) (n:=32) (m:=32) (z:=19830) (w:=(-15955)) p46399x0_1 p46399x1_2
private theorem p46399x2_3 : Sum (page 46399) 64 32 (-20399) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46399x3_4 : Sum (page 46399) 96 13 19541 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46399x2_4 : Sum (page 46399) 64 45 (-858) := join (a:=64) (n:=32) (m:=13) (z:=(-20399)) (w:=19541) p46399x2_3 p46399x3_4
private theorem p46399x0_4 : Sum (page 46399) 0 109 3017 := join (a:=0) (n:=64) (m:=45) (z:=3875) (w:=(-858)) p46399x0_2 p46399x2_4
private theorem r46399 : Mixed 46399 46400 := rect_one (certify (K:=193) (blocks:=109) (s:=458) (t:=3017) (by decide +kernel) s46399x0_2 p46399x0_4 (by decide +kernel))
private theorem g46399 : Mixed 46400 46411 := from_sparse (skip_interval (n:=11) (w:=0x81608018080a04188080640) (by decide +kernel))
private theorem s46411x0_1 : Sum (candidate 46411) 1 192 480 := checked (by decide +kernel)
private theorem s46411x1_2 : Sum (candidate 46411) 193 1 14 := checked (by decide +kernel)
private theorem s46411x0_2 : Sum (candidate 46411) 1 193 494 := join (a:=1) (n:=192) (m:=1) (z:=480) (w:=14) s46411x0_1 s46411x1_2
private theorem p46411x0_1 : Sum (page 46411) 0 32 19824 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46411x1_2 : Sum (page 46411) 32 32 (-15994) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46411x0_2 : Sum (page 46411) 0 64 3830 := join (a:=0) (n:=32) (m:=32) (z:=19824) (w:=(-15994)) p46411x0_1 p46411x1_2
private theorem p46411x2_3 : Sum (page 46411) 64 32 (-20376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46411x3_4 : Sum (page 46411) 96 13 19527 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46411x2_4 : Sum (page 46411) 64 45 (-849) := join (a:=64) (n:=32) (m:=13) (z:=(-20376)) (w:=19527) p46411x2_3 p46411x3_4
private theorem p46411x0_4 : Sum (page 46411) 0 109 2981 := join (a:=0) (n:=64) (m:=45) (z:=3830) (w:=(-849)) p46411x0_2 p46411x2_4
private theorem r46411 : Mixed 46411 46412 := rect_one (certify (K:=193) (blocks:=109) (s:=494) (t:=2981) (by decide +kernel) s46411x0_2 p46411x0_4 (by decide +kernel))
private theorem g46411 : Mixed 46412 46439 := from_sparse (skip_interval (n:=27) (w:=0x80604028087620048083a04088080608068087a04018080e10028097e04) (by decide +kernel))
private theorem s46439x0_1 : Sum (candidate 46439) 1 192 479 := checked (by decide +kernel)
private theorem p46439x0_1 : Sum (page 46439) 0 32 19838 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46439x1_2 : Sum (page 46439) 32 32 (-15951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46439x0_2 : Sum (page 46439) 0 64 3887 := join (a:=0) (n:=32) (m:=32) (z:=19838) (w:=(-15951)) p46439x0_1 p46439x1_2
private theorem p46439x2_3 : Sum (page 46439) 64 32 (-20436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46439x3_4 : Sum (page 46439) 96 13 19527 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46439x2_4 : Sum (page 46439) 64 45 (-909) := join (a:=64) (n:=32) (m:=13) (z:=(-20436)) (w:=19527) p46439x2_3 p46439x3_4
private theorem p46439x0_4 : Sum (page 46439) 0 109 2978 := join (a:=0) (n:=64) (m:=45) (z:=3887) (w:=(-909)) p46439x0_2 p46439x2_4
private theorem r46439 : Mixed 46439 46440 := rect_one (certify (K:=192) (blocks:=109) (s:=479) (t:=2978) (by decide +kernel) s46439x0_1 p46439x0_4 (by decide +kernel))
private theorem g46439 : Mixed 46440 46441 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s46441x0_1 : Sum (candidate 46441) 1 192 489 := checked (by decide +kernel)
private theorem p46441x0_1 : Sum (page 46441) 0 32 19850 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46441x1_2 : Sum (page 46441) 32 32 (-15943) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46441x0_2 : Sum (page 46441) 0 64 3907 := join (a:=0) (n:=32) (m:=32) (z:=19850) (w:=(-15943)) p46441x0_1 p46441x1_2
private theorem p46441x2_3 : Sum (page 46441) 64 32 (-20458) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46441x3_4 : Sum (page 46441) 96 13 19519 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46441x2_4 : Sum (page 46441) 64 45 (-939) := join (a:=64) (n:=32) (m:=13) (z:=(-20458)) (w:=19519) p46441x2_3 p46441x3_4
private theorem p46441x0_4 : Sum (page 46441) 0 109 2968 := join (a:=0) (n:=64) (m:=45) (z:=3907) (w:=(-939)) p46441x0_2 p46441x2_4
private theorem r46441 : Mixed 46441 46442 := rect_one (certify (K:=192) (blocks:=109) (s:=489) (t:=2968) (by decide +kernel) s46441x0_1 p46441x0_4 (by decide +kernel))
private theorem g46441 : Mixed 46442 46447 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s46447x0_1 : Sum (candidate 46447) 1 192 514 := checked (by decide +kernel)
private theorem p46447x0_1 : Sum (page 46447) 0 32 19827 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46447x1_2 : Sum (page 46447) 32 32 (-15971) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46447x0_2 : Sum (page 46447) 0 64 3856 := join (a:=0) (n:=32) (m:=32) (z:=19827) (w:=(-15971)) p46447x0_1 p46447x1_2
private theorem p46447x2_3 : Sum (page 46447) 64 32 (-20415) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46447x3_4 : Sum (page 46447) 96 13 19502 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46447x2_4 : Sum (page 46447) 64 45 (-913) := join (a:=64) (n:=32) (m:=13) (z:=(-20415)) (w:=19502) p46447x2_3 p46447x3_4
private theorem p46447x0_4 : Sum (page 46447) 0 109 2943 := join (a:=0) (n:=64) (m:=45) (z:=3856) (w:=(-913)) p46447x0_2 p46447x2_4
private theorem r46447 : Mixed 46447 46448 := rect_one (certify (K:=192) (blocks:=109) (s:=514) (t:=2943) (by decide +kernel) s46447x0_1 p46447x0_4 (by decide +kernel))
private theorem g46447 : Mixed 46448 46451 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s46451x0_1 : Sum (candidate 46451) 1 192 514 := checked (by decide +kernel)
private theorem p46451x0_1 : Sum (page 46451) 0 32 19822 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46451x1_2 : Sum (page 46451) 32 32 (-16003) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46451x0_2 : Sum (page 46451) 0 64 3819 := join (a:=0) (n:=32) (m:=32) (z:=19822) (w:=(-16003)) p46451x0_1 p46451x1_2
private theorem p46451x2_3 : Sum (page 46451) 64 32 (-20366) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46451x3_4 : Sum (page 46451) 96 13 19490 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46451x2_4 : Sum (page 46451) 64 45 (-876) := join (a:=64) (n:=32) (m:=13) (z:=(-20366)) (w:=19490) p46451x2_3 p46451x3_4
private theorem p46451x0_4 : Sum (page 46451) 0 109 2943 := join (a:=0) (n:=64) (m:=45) (z:=3819) (w:=(-876)) p46451x0_2 p46451x2_4
private theorem r46451 : Mixed 46451 46452 := rect_one (certify (K:=192) (blocks:=109) (s:=514) (t:=2943) (by decide +kernel) s46451x0_1 p46451x0_4 (by decide +kernel))
private theorem g46451 : Mixed 46452 46457 := from_sparse (skip_interval (n:=5) (w:=0x8018081604) (by decide +kernel))
private theorem s46457x0_1 : Sum (candidate 46457) 1 192 471 := checked (by decide +kernel)
private theorem p46457x0_1 : Sum (page 46457) 0 32 19821 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46457x1_2 : Sum (page 46457) 32 32 (-16014) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46457x0_2 : Sum (page 46457) 0 64 3807 := join (a:=0) (n:=32) (m:=32) (z:=19821) (w:=(-16014)) p46457x0_1 p46457x1_2
private theorem p46457x2_3 : Sum (page 46457) 64 32 (-20331) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46457x3_4 : Sum (page 46457) 96 13 19510 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46457x2_4 : Sum (page 46457) 64 45 (-821) := join (a:=64) (n:=32) (m:=13) (z:=(-20331)) (w:=19510) p46457x2_3 p46457x3_4
private theorem p46457x0_4 : Sum (page 46457) 0 109 2986 := join (a:=0) (n:=64) (m:=45) (z:=3807) (w:=(-821)) p46457x0_2 p46457x2_4
private theorem r46457 : Mixed 46457 46458 := rect_one (certify (K:=192) (blocks:=109) (s:=471) (t:=2986) (by decide +kernel) s46457x0_1 p46457x0_4 (by decide +kernel))
private theorem g46457 : Mixed 46458 46471 := from_sparse (skip_interval (n:=13) (w:=0x20f810360202a00c202018100e02) (by decide +kernel))
private theorem s46471x0_1 : Sum (candidate 46471) 1 192 470 := checked (by decide +kernel)
private theorem p46471x0_1 : Sum (page 46471) 0 32 19766 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46471x1_2 : Sum (page 46471) 32 32 (-15991) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46471x0_2 : Sum (page 46471) 0 64 3775 := join (a:=0) (n:=32) (m:=32) (z:=19766) (w:=(-15991)) p46471x0_1 p46471x1_2
private theorem p46471x2_3 : Sum (page 46471) 64 32 (-20308) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46471x3_4 : Sum (page 46471) 96 13 19520 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46471x2_4 : Sum (page 46471) 64 45 (-788) := join (a:=64) (n:=32) (m:=13) (z:=(-20308)) (w:=19520) p46471x2_3 p46471x3_4
private theorem p46471x0_4 : Sum (page 46471) 0 109 2987 := join (a:=0) (n:=64) (m:=45) (z:=3775) (w:=(-788)) p46471x0_2 p46471x2_4
private theorem r46471 : Mixed 46471 46472 := rect_one (certify (K:=192) (blocks:=109) (s:=470) (t:=2987) (by decide +kernel) s46471x0_1 p46471x0_4 (by decide +kernel))
private theorem g46471 : Mixed 46472 46477 := from_sparse (skip_interval (n:=5) (w:=0x40c8080608) (by decide +kernel))
private theorem s46477x0_1 : Sum (candidate 46477) 1 192 452 := checked (by decide +kernel)
private theorem p46477x0_1 : Sum (page 46477) 0 32 19798 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46477x1_2 : Sum (page 46477) 32 32 (-16043) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46477x0_2 : Sum (page 46477) 0 64 3755 := join (a:=0) (n:=32) (m:=32) (z:=19798) (w:=(-16043)) p46477x0_1 p46477x1_2
private theorem p46477x2_3 : Sum (page 46477) 64 32 (-20283) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46477x3_4 : Sum (page 46477) 96 13 19533 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46477x2_4 : Sum (page 46477) 64 45 (-750) := join (a:=64) (n:=32) (m:=13) (z:=(-20283)) (w:=19533) p46477x2_3 p46477x3_4
private theorem p46477x0_4 : Sum (page 46477) 0 109 3005 := join (a:=0) (n:=64) (m:=45) (z:=3755) (w:=(-750)) p46477x0_2 p46477x2_4
private theorem r46477 : Mixed 46477 46478 := rect_one (certify (K:=192) (blocks:=109) (s:=452) (t:=3005) (by decide +kernel) s46477x0_1 p46477x0_4 (by decide +kernel))
private theorem g46477 : Mixed 46478 46489 := from_sparse (skip_interval (n:=11) (w:=0x200e02048102e021a8400602) (by decide +kernel))
private theorem s46489x0_1 : Sum (candidate 46489) 1 192 436 := checked (by decide +kernel)
private theorem p46489x0_1 : Sum (page 46489) 0 32 19836 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46489x1_2 : Sum (page 46489) 32 32 (-15980) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46489x0_2 : Sum (page 46489) 0 64 3856 := join (a:=0) (n:=32) (m:=32) (z:=19836) (w:=(-15980)) p46489x0_1 p46489x1_2
private theorem p46489x2_3 : Sum (page 46489) 64 32 (-20363) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46489x3_4 : Sum (page 46489) 96 13 19528 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46489x2_4 : Sum (page 46489) 64 45 (-835) := join (a:=64) (n:=32) (m:=13) (z:=(-20363)) (w:=19528) p46489x2_3 p46489x3_4
private theorem p46489x0_4 : Sum (page 46489) 0 109 3021 := join (a:=0) (n:=64) (m:=45) (z:=3856) (w:=(-835)) p46489x0_2 p46489x2_4
private theorem r46489 : Mixed 46489 46490 := rect_one (certify (K:=192) (blocks:=109) (s:=436) (t:=3021) (by decide +kernel) s46489x0_1 p46489x0_4 (by decide +kernel))
private theorem g46489 : Mixed 46490 46499 := from_sparse (skip_interval (n:=9) (w:=0x2018800a02098100602) (by decide +kernel))
private theorem s46499x0_1 : Sum (candidate 46499) 1 192 531 := checked (by decide +kernel)
private theorem p46499x0_1 : Sum (page 46499) 0 32 19815 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46499x1_2 : Sum (page 46499) 32 32 (-15994) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46499x0_2 : Sum (page 46499) 0 64 3821 := join (a:=0) (n:=32) (m:=32) (z:=19815) (w:=(-15994)) p46499x0_1 p46499x1_2
private theorem p46499x2_3 : Sum (page 46499) 64 32 (-20398) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46499x3_4 : Sum (page 46499) 96 13 19503 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46499x2_4 : Sum (page 46499) 64 45 (-895) := join (a:=64) (n:=32) (m:=13) (z:=(-20398)) (w:=19503) p46499x2_3 p46499x3_4
private theorem p46499x0_4 : Sum (page 46499) 0 109 2926 := join (a:=0) (n:=64) (m:=45) (z:=3821) (w:=(-895)) p46499x0_2 p46499x2_4
private theorem r46499 : Mixed 46499 46500 := rect_one (certify (K:=192) (blocks:=109) (s:=531) (t:=2926) (by decide +kernel) s46499x0_1 p46499x0_4 (by decide +kernel))
private theorem g46499 : Mixed 46500 46507 := from_sparse (skip_interval (n:=7) (w:=0x80a08048086204) (by decide +kernel))
private theorem s46507x0_1 : Sum (candidate 46507) 1 192 500 := checked (by decide +kernel)
private theorem p46507x0_1 : Sum (page 46507) 0 32 19816 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46507x1_2 : Sum (page 46507) 32 32 (-15929) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46507x0_2 : Sum (page 46507) 0 64 3887 := join (a:=0) (n:=32) (m:=32) (z:=19816) (w:=(-15929)) p46507x0_1 p46507x1_2
private theorem p46507x2_3 : Sum (page 46507) 64 32 (-20402) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46507x3_4 : Sum (page 46507) 96 13 19472 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46507x2_4 : Sum (page 46507) 64 45 (-930) := join (a:=64) (n:=32) (m:=13) (z:=(-20402)) (w:=19472) p46507x2_3 p46507x3_4
private theorem p46507x0_4 : Sum (page 46507) 0 109 2957 := join (a:=0) (n:=64) (m:=45) (z:=3887) (w:=(-930)) p46507x0_2 p46507x2_4
private theorem r46507 : Mixed 46507 46508 := rect_one (certify (K:=192) (blocks:=109) (s:=500) (t:=2957) (by decide +kernel) s46507x0_1 p46507x0_4 (by decide +kernel))
private theorem g46507 : Mixed 46508 46511 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s46511x0_1 : Sum (candidate 46511) 1 192 483 := checked (by decide +kernel)
private theorem p46511x0_1 : Sum (page 46511) 0 32 19794 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46511x1_2 : Sum (page 46511) 32 32 (-15912) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46511x0_2 : Sum (page 46511) 0 64 3882 := join (a:=0) (n:=32) (m:=32) (z:=19794) (w:=(-15912)) p46511x0_1 p46511x1_2
private theorem p46511x2_3 : Sum (page 46511) 64 32 (-20378) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46511x3_4 : Sum (page 46511) 96 13 19470 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46511x2_4 : Sum (page 46511) 64 45 (-908) := join (a:=64) (n:=32) (m:=13) (z:=(-20378)) (w:=19470) p46511x2_3 p46511x3_4
private theorem p46511x0_4 : Sum (page 46511) 0 109 2974 := join (a:=0) (n:=64) (m:=45) (z:=3882) (w:=(-908)) p46511x0_2 p46511x2_4
private theorem r46511 : Mixed 46511 46512 := rect_one (certify (K:=192) (blocks:=109) (s:=483) (t:=2974) (by decide +kernel) s46511x0_1 p46511x0_4 (by decide +kernel))
private theorem g46511 : Mixed 46512 46523 := from_sparse (skip_interval (n:=11) (w:=0x83608058096a04018098210) (by decide +kernel))
private theorem s46523x0_1 : Sum (candidate 46523) 1 192 471 := checked (by decide +kernel)
private theorem p46523x0_1 : Sum (page 46523) 0 32 19736 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46523x1_2 : Sum (page 46523) 32 32 (-15860) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46523x0_2 : Sum (page 46523) 0 64 3876 := join (a:=0) (n:=32) (m:=32) (z:=19736) (w:=(-15860)) p46523x0_1 p46523x1_2
private theorem p46523x2_3 : Sum (page 46523) 64 32 (-20375) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46523x3_4 : Sum (page 46523) 96 13 19485 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46523x2_4 : Sum (page 46523) 64 45 (-890) := join (a:=64) (n:=32) (m:=13) (z:=(-20375)) (w:=19485) p46523x2_3 p46523x3_4
private theorem p46523x0_4 : Sum (page 46523) 0 109 2986 := join (a:=0) (n:=64) (m:=45) (z:=3876) (w:=(-890)) p46523x0_2 p46523x2_4
private theorem r46523 : Mixed 46523 46524 := rect_one (certify (K:=192) (blocks:=109) (s:=471) (t:=2986) (by decide +kernel) s46523x0_1 p46523x0_4 (by decide +kernel))
private theorem g46523 : Mixed 46524 46549 := from_sparse (skip_interval (n:=25) (w:=0x42c8080610038081604048095a08028080604098080e40018083204) (by decide +kernel))
private theorem s46549x0_1 : Sum (candidate 46549) 1 192 517 := checked (by decide +kernel)
private theorem p46549x0_1 : Sum (page 46549) 0 32 19819 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46549x1_2 : Sum (page 46549) 32 32 (-16028) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46549x0_2 : Sum (page 46549) 0 64 3791 := join (a:=0) (n:=32) (m:=32) (z:=19819) (w:=(-16028)) p46549x0_1 p46549x1_2
private theorem p46549x2_3 : Sum (page 46549) 64 32 (-20316) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46549x3_4 : Sum (page 46549) 96 13 19465 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46549x2_4 : Sum (page 46549) 64 45 (-851) := join (a:=64) (n:=32) (m:=13) (z:=(-20316)) (w:=19465) p46549x2_3 p46549x3_4
private theorem p46549x0_4 : Sum (page 46549) 0 109 2940 := join (a:=0) (n:=64) (m:=45) (z:=3791) (w:=(-851)) p46549x0_2 p46549x2_4
private theorem r46549 : Mixed 46549 46550 := rect_one (certify (K:=192) (blocks:=109) (s:=517) (t:=2940) (by decide +kernel) s46549x0_1 p46549x0_4 (by decide +kernel))
private theorem g46549 : Mixed 46550 46559 := from_sparse (skip_interval (n:=9) (w:=0x2048100a02068200602) (by decide +kernel))
private theorem s46559x0_1 : Sum (candidate 46559) 1 192 525 := checked (by decide +kernel)
private theorem p46559x0_1 : Sum (page 46559) 0 32 19761 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46559x1_2 : Sum (page 46559) 32 32 (-15971) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46559x0_2 : Sum (page 46559) 0 64 3790 := join (a:=0) (n:=32) (m:=32) (z:=19761) (w:=(-15971)) p46559x0_1 p46559x1_2
private theorem p46559x2_3 : Sum (page 46559) 64 32 (-20302) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46559x3_4 : Sum (page 46559) 96 13 19444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46559x2_4 : Sum (page 46559) 64 45 (-858) := join (a:=64) (n:=32) (m:=13) (z:=(-20302)) (w:=19444) p46559x2_3 p46559x3_4
private theorem p46559x0_4 : Sum (page 46559) 0 109 2932 := join (a:=0) (n:=64) (m:=45) (z:=3790) (w:=(-858)) p46559x0_2 p46559x2_4
private theorem r46559 : Mixed 46559 46560 := rect_one (certify (K:=192) (blocks:=109) (s:=525) (t:=2932) (by decide +kernel) s46559x0_1 p46559x0_4 (by decide +kernel))
private theorem g46559 : Mixed 46560 46567 := from_sparse (skip_interval (n:=7) (w:=0x80a0401808ca20) (by decide +kernel))
private theorem s46567x0_1 : Sum (candidate 46567) 1 192 582 := checked (by decide +kernel)
private theorem p46567x0_1 : Sum (page 46567) 0 32 19710 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46567x1_2 : Sum (page 46567) 32 32 (-15936) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46567x0_2 : Sum (page 46567) 0 64 3774 := join (a:=0) (n:=32) (m:=32) (z:=19710) (w:=(-15936)) p46567x0_1 p46567x1_2
private theorem p46567x2_3 : Sum (page 46567) 64 32 (-20300) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46567x3_4 : Sum (page 46567) 96 13 19401 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46567x2_4 : Sum (page 46567) 64 45 (-899) := join (a:=64) (n:=32) (m:=13) (z:=(-20300)) (w:=19401) p46567x2_3 p46567x3_4
private theorem p46567x0_4 : Sum (page 46567) 0 109 2875 := join (a:=0) (n:=64) (m:=45) (z:=3774) (w:=(-899)) p46567x0_2 p46567x2_4
private theorem r46567 : Mixed 46567 46568 := rect_one (certify (K:=192) (blocks:=109) (s:=582) (t:=2875) (by decide +kernel) s46567x0_1 p46567x0_4 (by decide +kernel))
private theorem g46567 : Mixed 46568 46573 := from_sparse (skip_interval (n:=5) (w:=0x4038080608) (by decide +kernel))
private theorem s46573x0_1 : Sum (candidate 46573) 1 192 568 := checked (by decide +kernel)
private theorem p46573x0_1 : Sum (page 46573) 0 32 19720 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46573x1_2 : Sum (page 46573) 32 32 (-15939) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46573x0_2 : Sum (page 46573) 0 64 3781 := join (a:=0) (n:=32) (m:=32) (z:=19720) (w:=(-15939)) p46573x0_1 p46573x1_2
private theorem p46573x2_3 : Sum (page 46573) 64 32 (-20290) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46573x3_4 : Sum (page 46573) 96 13 19398 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46573x2_4 : Sum (page 46573) 64 45 (-892) := join (a:=64) (n:=32) (m:=13) (z:=(-20290)) (w:=19398) p46573x2_3 p46573x3_4
private theorem p46573x0_4 : Sum (page 46573) 0 109 2889 := join (a:=0) (n:=64) (m:=45) (z:=3781) (w:=(-892)) p46573x0_2 p46573x2_4
private theorem r46573 : Mixed 46573 46574 := rect_one (certify (K:=192) (blocks:=109) (s:=568) (t:=2889) (by decide +kernel) s46573x0_1 p46573x0_4 (by decide +kernel))
private theorem g46573 : Mixed 46574 46589 := from_sparse (skip_interval (n:=15) (w:=0x100602028204a02018101a0217840a202) (by decide +kernel))
private theorem h0_1 : Mixed 46061 46062 := r46061
private theorem h1_2 : Mixed 46062 46073 := g46061
private theorem h2_3 : Mixed 46073 46074 := r46073
private theorem h1_3 : Mixed 46062 46074 := mixed_join (b:=46073) h1_2 h2_3
private theorem h0_3 : Mixed 46061 46074 := mixed_join (b:=46062) h0_1 h1_3
private theorem h3_4 : Mixed 46074 46091 := g46073
private theorem h4_5 : Mixed 46091 46092 := r46091
private theorem h5_6 : Mixed 46092 46093 := g46091
private theorem h4_6 : Mixed 46091 46093 := mixed_join (b:=46092) h4_5 h5_6
private theorem h3_6 : Mixed 46074 46093 := mixed_join (b:=46091) h3_4 h4_6
private theorem h0_6 : Mixed 46061 46093 := mixed_join (b:=46074) h0_3 h3_6
private theorem h6_7 : Mixed 46093 46094 := r46093
private theorem h7_8 : Mixed 46094 46099 := g46093
private theorem h8_9 : Mixed 46099 46100 := r46099
private theorem h7_9 : Mixed 46094 46100 := mixed_join (b:=46099) h7_8 h8_9
private theorem h6_9 : Mixed 46093 46100 := mixed_join (b:=46094) h6_7 h7_9
private theorem h9_10 : Mixed 46100 46103 := g46099
private theorem h10_11 : Mixed 46103 46104 := r46103
private theorem h11_12 : Mixed 46104 46133 := g46103
private theorem h10_12 : Mixed 46103 46133 := mixed_join (b:=46104) h10_11 h11_12
private theorem h9_12 : Mixed 46100 46133 := mixed_join (b:=46103) h9_10 h10_12
private theorem h6_12 : Mixed 46093 46133 := mixed_join (b:=46100) h6_9 h9_12
private theorem h0_12 : Mixed 46061 46133 := mixed_join (b:=46093) h0_6 h6_12
private theorem h12_13 : Mixed 46133 46134 := r46133
private theorem h13_14 : Mixed 46134 46141 := g46133
private theorem h14_15 : Mixed 46141 46142 := r46141
private theorem h13_15 : Mixed 46134 46142 := mixed_join (b:=46141) h13_14 h14_15
private theorem h12_15 : Mixed 46133 46142 := mixed_join (b:=46134) h12_13 h13_15
private theorem h15_16 : Mixed 46142 46147 := g46141
private theorem h16_17 : Mixed 46147 46148 := r46147
private theorem h17_18 : Mixed 46148 46153 := g46147
private theorem h16_18 : Mixed 46147 46153 := mixed_join (b:=46148) h16_17 h17_18
private theorem h15_18 : Mixed 46142 46153 := mixed_join (b:=46147) h15_16 h16_18
private theorem h12_18 : Mixed 46133 46153 := mixed_join (b:=46142) h12_15 h15_18
private theorem h18_19 : Mixed 46153 46154 := r46153
private theorem h19_20 : Mixed 46154 46171 := g46153
private theorem h20_21 : Mixed 46171 46172 := r46171
private theorem h19_21 : Mixed 46154 46172 := mixed_join (b:=46171) h19_20 h20_21
private theorem h18_21 : Mixed 46153 46172 := mixed_join (b:=46154) h18_19 h19_21
private theorem h21_22 : Mixed 46172 46181 := g46171
private theorem h22_23 : Mixed 46181 46182 := r46181
private theorem h23_24 : Mixed 46182 46183 := g46181
private theorem h22_24 : Mixed 46181 46183 := mixed_join (b:=46182) h22_23 h23_24
private theorem h21_24 : Mixed 46172 46183 := mixed_join (b:=46181) h21_22 h22_24
private theorem h18_24 : Mixed 46153 46183 := mixed_join (b:=46172) h18_21 h21_24
private theorem h12_24 : Mixed 46133 46183 := mixed_join (b:=46153) h12_18 h18_24
private theorem h0_24 : Mixed 46061 46183 := mixed_join (b:=46133) h0_12 h12_24
private theorem h24_25 : Mixed 46183 46184 := r46183
private theorem h25_26 : Mixed 46184 46187 := g46183
private theorem h26_27 : Mixed 46187 46188 := r46187
private theorem h25_27 : Mixed 46184 46188 := mixed_join (b:=46187) h25_26 h26_27
private theorem h24_27 : Mixed 46183 46188 := mixed_join (b:=46184) h24_25 h25_27
private theorem h27_28 : Mixed 46188 46199 := g46187
private theorem h28_29 : Mixed 46199 46200 := r46199
private theorem h29_30 : Mixed 46200 46219 := g46199
private theorem h28_30 : Mixed 46199 46219 := mixed_join (b:=46200) h28_29 h29_30
private theorem h27_30 : Mixed 46188 46219 := mixed_join (b:=46199) h27_28 h28_30
private theorem h24_30 : Mixed 46183 46219 := mixed_join (b:=46188) h24_27 h27_30
private theorem h30_31 : Mixed 46219 46220 := r46219
private theorem h31_32 : Mixed 46220 46229 := g46219
private theorem h32_33 : Mixed 46229 46230 := r46229
private theorem h31_33 : Mixed 46220 46230 := mixed_join (b:=46229) h31_32 h32_33
private theorem h30_33 : Mixed 46219 46230 := mixed_join (b:=46220) h30_31 h31_33
private theorem h33_34 : Mixed 46230 46237 := g46229
private theorem h34_35 : Mixed 46237 46238 := r46237
private theorem h35_36 : Mixed 46238 46261 := g46237
private theorem h34_36 : Mixed 46237 46261 := mixed_join (b:=46238) h34_35 h35_36
private theorem h33_36 : Mixed 46230 46261 := mixed_join (b:=46237) h33_34 h34_36
private theorem h30_36 : Mixed 46219 46261 := mixed_join (b:=46230) h30_33 h33_36
private theorem h24_36 : Mixed 46183 46261 := mixed_join (b:=46219) h24_30 h30_36
private theorem h36_37 : Mixed 46261 46262 := r46261
private theorem h37_38 : Mixed 46262 46271 := g46261
private theorem h38_39 : Mixed 46271 46272 := r46271
private theorem h37_39 : Mixed 46262 46272 := mixed_join (b:=46271) h37_38 h38_39
private theorem h36_39 : Mixed 46261 46272 := mixed_join (b:=46262) h36_37 h37_39
private theorem h39_40 : Mixed 46272 46273 := g46271
private theorem h40_41 : Mixed 46273 46274 := r46273
private theorem h41_42 : Mixed 46274 46279 := g46273
private theorem h40_42 : Mixed 46273 46279 := mixed_join (b:=46274) h40_41 h41_42
private theorem h39_42 : Mixed 46272 46279 := mixed_join (b:=46273) h39_40 h40_42
private theorem h36_42 : Mixed 46261 46279 := mixed_join (b:=46272) h36_39 h39_42
private theorem h42_43 : Mixed 46279 46280 := r46279
private theorem h43_44 : Mixed 46280 46301 := g46279
private theorem h44_45 : Mixed 46301 46302 := r46301
private theorem h43_45 : Mixed 46280 46302 := mixed_join (b:=46301) h43_44 h44_45
private theorem h42_45 : Mixed 46279 46302 := mixed_join (b:=46280) h42_43 h43_45
private theorem h45_46 : Mixed 46302 46307 := g46301
private theorem h46_47 : Mixed 46307 46308 := r46307
private theorem h47_48 : Mixed 46308 46309 := g46307
private theorem h46_48 : Mixed 46307 46309 := mixed_join (b:=46308) h46_47 h47_48
private theorem h45_48 : Mixed 46302 46309 := mixed_join (b:=46307) h45_46 h46_48
private theorem h42_48 : Mixed 46279 46309 := mixed_join (b:=46302) h42_45 h45_48
private theorem h36_48 : Mixed 46261 46309 := mixed_join (b:=46279) h36_42 h42_48
private theorem h24_48 : Mixed 46183 46309 := mixed_join (b:=46261) h24_36 h36_48
private theorem h0_48 : Mixed 46061 46309 := mixed_join (b:=46183) h0_24 h24_48
private theorem h48_49 : Mixed 46309 46310 := r46309
private theorem h49_50 : Mixed 46310 46327 := g46309
private theorem h50_51 : Mixed 46327 46328 := r46327
private theorem h49_51 : Mixed 46310 46328 := mixed_join (b:=46327) h49_50 h50_51
private theorem h48_51 : Mixed 46309 46328 := mixed_join (b:=46310) h48_49 h49_51
private theorem h51_52 : Mixed 46328 46337 := g46327
private theorem h52_53 : Mixed 46337 46338 := r46337
private theorem h53_54 : Mixed 46338 46349 := g46337
private theorem h52_54 : Mixed 46337 46349 := mixed_join (b:=46338) h52_53 h53_54
private theorem h51_54 : Mixed 46328 46349 := mixed_join (b:=46337) h51_52 h52_54
private theorem h48_54 : Mixed 46309 46349 := mixed_join (b:=46328) h48_51 h51_54
private theorem h54_55 : Mixed 46349 46350 := r46349
private theorem h55_56 : Mixed 46350 46351 := g46349
private theorem h56_57 : Mixed 46351 46352 := r46351
private theorem h55_57 : Mixed 46350 46352 := mixed_join (b:=46351) h55_56 h56_57
private theorem h54_57 : Mixed 46349 46352 := mixed_join (b:=46350) h54_55 h55_57
private theorem h57_58 : Mixed 46352 46381 := g46351
private theorem h58_59 : Mixed 46381 46382 := r46381
private theorem h59_60 : Mixed 46382 46399 := g46381
private theorem h58_60 : Mixed 46381 46399 := mixed_join (b:=46382) h58_59 h59_60
private theorem h57_60 : Mixed 46352 46399 := mixed_join (b:=46381) h57_58 h58_60
private theorem h54_60 : Mixed 46349 46399 := mixed_join (b:=46352) h54_57 h57_60
private theorem h48_60 : Mixed 46309 46399 := mixed_join (b:=46349) h48_54 h54_60
private theorem h60_61 : Mixed 46399 46400 := r46399
private theorem h61_62 : Mixed 46400 46411 := g46399
private theorem h62_63 : Mixed 46411 46412 := r46411
private theorem h61_63 : Mixed 46400 46412 := mixed_join (b:=46411) h61_62 h62_63
private theorem h60_63 : Mixed 46399 46412 := mixed_join (b:=46400) h60_61 h61_63
private theorem h63_64 : Mixed 46412 46439 := g46411
private theorem h64_65 : Mixed 46439 46440 := r46439
private theorem h65_66 : Mixed 46440 46441 := g46439
private theorem h64_66 : Mixed 46439 46441 := mixed_join (b:=46440) h64_65 h65_66
private theorem h63_66 : Mixed 46412 46441 := mixed_join (b:=46439) h63_64 h64_66
private theorem h60_66 : Mixed 46399 46441 := mixed_join (b:=46412) h60_63 h63_66
private theorem h66_67 : Mixed 46441 46442 := r46441
private theorem h67_68 : Mixed 46442 46447 := g46441
private theorem h68_69 : Mixed 46447 46448 := r46447
private theorem h67_69 : Mixed 46442 46448 := mixed_join (b:=46447) h67_68 h68_69
private theorem h66_69 : Mixed 46441 46448 := mixed_join (b:=46442) h66_67 h67_69
private theorem h69_70 : Mixed 46448 46451 := g46447
private theorem h70_71 : Mixed 46451 46452 := r46451
private theorem h71_72 : Mixed 46452 46457 := g46451
private theorem h70_72 : Mixed 46451 46457 := mixed_join (b:=46452) h70_71 h71_72
private theorem h69_72 : Mixed 46448 46457 := mixed_join (b:=46451) h69_70 h70_72
private theorem h66_72 : Mixed 46441 46457 := mixed_join (b:=46448) h66_69 h69_72
private theorem h60_72 : Mixed 46399 46457 := mixed_join (b:=46441) h60_66 h66_72
private theorem h48_72 : Mixed 46309 46457 := mixed_join (b:=46399) h48_60 h60_72
private theorem h72_73 : Mixed 46457 46458 := r46457
private theorem h73_74 : Mixed 46458 46471 := g46457
private theorem h74_75 : Mixed 46471 46472 := r46471
private theorem h73_75 : Mixed 46458 46472 := mixed_join (b:=46471) h73_74 h74_75
private theorem h72_75 : Mixed 46457 46472 := mixed_join (b:=46458) h72_73 h73_75
private theorem h75_76 : Mixed 46472 46477 := g46471
private theorem h76_77 : Mixed 46477 46478 := r46477
private theorem h77_78 : Mixed 46478 46489 := g46477
private theorem h76_78 : Mixed 46477 46489 := mixed_join (b:=46478) h76_77 h77_78
private theorem h75_78 : Mixed 46472 46489 := mixed_join (b:=46477) h75_76 h76_78
private theorem h72_78 : Mixed 46457 46489 := mixed_join (b:=46472) h72_75 h75_78
private theorem h78_79 : Mixed 46489 46490 := r46489
private theorem h79_80 : Mixed 46490 46499 := g46489
private theorem h80_81 : Mixed 46499 46500 := r46499
private theorem h79_81 : Mixed 46490 46500 := mixed_join (b:=46499) h79_80 h80_81
private theorem h78_81 : Mixed 46489 46500 := mixed_join (b:=46490) h78_79 h79_81
private theorem h81_82 : Mixed 46500 46507 := g46499
private theorem h82_83 : Mixed 46507 46508 := r46507
private theorem h83_84 : Mixed 46508 46511 := g46507
private theorem h82_84 : Mixed 46507 46511 := mixed_join (b:=46508) h82_83 h83_84
private theorem h81_84 : Mixed 46500 46511 := mixed_join (b:=46507) h81_82 h82_84
private theorem h78_84 : Mixed 46489 46511 := mixed_join (b:=46500) h78_81 h81_84
private theorem h72_84 : Mixed 46457 46511 := mixed_join (b:=46489) h72_78 h78_84
private theorem h84_85 : Mixed 46511 46512 := r46511
private theorem h85_86 : Mixed 46512 46523 := g46511
private theorem h86_87 : Mixed 46523 46524 := r46523
private theorem h85_87 : Mixed 46512 46524 := mixed_join (b:=46523) h85_86 h86_87
private theorem h84_87 : Mixed 46511 46524 := mixed_join (b:=46512) h84_85 h85_87
private theorem h87_88 : Mixed 46524 46549 := g46523
private theorem h88_89 : Mixed 46549 46550 := r46549
private theorem h89_90 : Mixed 46550 46559 := g46549
private theorem h88_90 : Mixed 46549 46559 := mixed_join (b:=46550) h88_89 h89_90
private theorem h87_90 : Mixed 46524 46559 := mixed_join (b:=46549) h87_88 h88_90
private theorem h84_90 : Mixed 46511 46559 := mixed_join (b:=46524) h84_87 h87_90
private theorem h90_91 : Mixed 46559 46560 := r46559
private theorem h91_92 : Mixed 46560 46567 := g46559
private theorem h92_93 : Mixed 46567 46568 := r46567
private theorem h91_93 : Mixed 46560 46568 := mixed_join (b:=46567) h91_92 h92_93
private theorem h90_93 : Mixed 46559 46568 := mixed_join (b:=46560) h90_91 h91_93
private theorem h93_94 : Mixed 46568 46573 := g46567
private theorem h94_95 : Mixed 46573 46574 := r46573
private theorem h95_96 : Mixed 46574 46589 := g46573
private theorem h94_96 : Mixed 46573 46589 := mixed_join (b:=46574) h94_95 h95_96
private theorem h93_96 : Mixed 46568 46589 := mixed_join (b:=46573) h93_94 h94_96
private theorem h90_96 : Mixed 46559 46589 := mixed_join (b:=46568) h90_93 h93_96
private theorem h84_96 : Mixed 46511 46589 := mixed_join (b:=46559) h84_90 h90_96
private theorem h72_96 : Mixed 46457 46589 := mixed_join (b:=46511) h72_84 h84_96
private theorem h48_96 : Mixed 46309 46589 := mixed_join (b:=46457) h48_72 h72_96
private theorem h0_96 : Mixed 46061 46589 := mixed_join (b:=46309) h0_48 h48_96
public theorem rows : Mixed 46061 46589 := h0_96
end ButheNumeric.Rect.RectGroup101
