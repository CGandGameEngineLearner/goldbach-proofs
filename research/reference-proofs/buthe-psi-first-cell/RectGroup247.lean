module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup247
private theorem s125101x0_1 : Sum (candidate 125101) 1 116 137 := checked (by decide +kernel)
private theorem p125101x0_1 : Sum (page 125101) 0 32 7344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125101x1_2 : Sum (page 125101) 32 32 (-5924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125101x2_3 : Sum (page 125101) 64 3 4012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125101x1_3 : Sum (page 125101) 32 35 (-1912) := join (a:=32) (n:=32) (m:=3) (z:=(-5924)) (w:=4012) p125101x1_2 p125101x2_3
private theorem p125101x0_3 : Sum (page 125101) 0 67 5432 := join (a:=0) (n:=32) (m:=35) (z:=7344) (w:=(-1912)) p125101x0_1 p125101x1_3
private theorem r125101 : Mixed 125101 125102 := rect_one (certify (K:=116) (blocks:=67) (s:=137) (t:=5432) (by decide +kernel) s125101x0_1 p125101x0_3 (by decide +kernel))
private theorem g125101 : Mixed 125102 125107 := from_sparse (skip_interval (n:=5) (w:=0x2028400602) (by decide +kernel))
private theorem s125107x0_1 : Sum (candidate 125107) 1 116 139 := checked (by decide +kernel)
private theorem p125107x0_1 : Sum (page 125107) 0 32 7354 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125107x1_2 : Sum (page 125107) 32 32 (-5931) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125107x2_3 : Sum (page 125107) 64 3 4007 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125107x1_3 : Sum (page 125107) 32 35 (-1924) := join (a:=32) (n:=32) (m:=3) (z:=(-5931)) (w:=4007) p125107x1_2 p125107x2_3
private theorem p125107x0_3 : Sum (page 125107) 0 67 5430 := join (a:=0) (n:=32) (m:=35) (z:=7354) (w:=(-1924)) p125107x0_1 p125107x1_3
private theorem r125107 : Mixed 125107 125108 := rect_one (certify (K:=116) (blocks:=67) (s:=139) (t:=5430) (by decide +kernel) s125107x0_1 p125107x0_3 (by decide +kernel))
private theorem g125107 : Mixed 125108 125113 := from_sparse (skip_interval (n:=5) (w:=0x8038081204) (by decide +kernel))
private theorem s125113x0_1 : Sum (candidate 125113) 1 116 137 := checked (by decide +kernel)
private theorem p125113x0_1 : Sum (page 125113) 0 32 7367 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125113x1_2 : Sum (page 125113) 32 32 (-5943) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125113x2_3 : Sum (page 125113) 64 3 4008 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125113x1_3 : Sum (page 125113) 32 35 (-1935) := join (a:=32) (n:=32) (m:=3) (z:=(-5943)) (w:=4008) p125113x1_2 p125113x2_3
private theorem p125113x0_3 : Sum (page 125113) 0 67 5432 := join (a:=0) (n:=32) (m:=35) (z:=7367) (w:=(-1935)) p125113x0_1 p125113x1_3
private theorem r125113 : Mixed 125113 125114 := rect_one (certify (K:=116) (blocks:=67) (s:=137) (t:=5432) (by decide +kernel) s125113x0_1 p125113x0_3 (by decide +kernel))
private theorem g125113 : Mixed 125114 125117 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s125117x0_1 : Sum (candidate 125117) 1 116 151 := checked (by decide +kernel)
private theorem p125117x0_1 : Sum (page 125117) 0 32 7370 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125117x1_2 : Sum (page 125117) 32 32 (-5955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125117x2_3 : Sum (page 125117) 64 3 4003 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125117x1_3 : Sum (page 125117) 32 35 (-1952) := join (a:=32) (n:=32) (m:=3) (z:=(-5955)) (w:=4003) p125117x1_2 p125117x2_3
private theorem p125117x0_3 : Sum (page 125117) 0 67 5418 := join (a:=0) (n:=32) (m:=35) (z:=7370) (w:=(-1952)) p125117x0_1 p125117x1_3
private theorem r125117 : Mixed 125117 125118 := rect_one (certify (K:=116) (blocks:=67) (s:=151) (t:=5418) (by decide +kernel) s125117x0_1 p125117x0_3 (by decide +kernel))
private theorem g125117 : Mixed 125118 125119 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s125119x0_1 : Sum (candidate 125119) 1 116 150 := checked (by decide +kernel)
private theorem p125119x0_1 : Sum (page 125119) 0 32 7377 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125119x1_2 : Sum (page 125119) 32 32 (-5960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125119x2_3 : Sum (page 125119) 64 3 4002 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125119x1_3 : Sum (page 125119) 32 35 (-1958) := join (a:=32) (n:=32) (m:=3) (z:=(-5960)) (w:=4002) p125119x1_2 p125119x2_3
private theorem p125119x0_3 : Sum (page 125119) 0 67 5419 := join (a:=0) (n:=32) (m:=35) (z:=7377) (w:=(-1958)) p125119x0_1 p125119x1_3
private theorem r125119 : Mixed 125119 125120 := rect_one (certify (K:=116) (blocks:=67) (s:=150) (t:=5419) (by decide +kernel) s125119x0_1 p125119x0_3 (by decide +kernel))
private theorem g125119 : Mixed 125120 125131 := from_sparse (skip_interval (n:=11) (w:=0x93a0804808fa04698080640) (by decide +kernel))
private theorem s125131x0_1 : Sum (candidate 125131) 1 116 124 := checked (by decide +kernel)
private theorem p125131x0_1 : Sum (page 125131) 0 32 7365 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125131x1_2 : Sum (page 125131) 32 32 (-5923) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125131x2_3 : Sum (page 125131) 64 3 4003 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125131x1_3 : Sum (page 125131) 32 35 (-1920) := join (a:=32) (n:=32) (m:=3) (z:=(-5923)) (w:=4003) p125131x1_2 p125131x2_3
private theorem p125131x0_3 : Sum (page 125131) 0 67 5445 := join (a:=0) (n:=32) (m:=35) (z:=7365) (w:=(-1920)) p125131x0_1 p125131x1_3
private theorem r125131 : Mixed 125131 125132 := rect_one (certify (K:=116) (blocks:=67) (s:=124) (t:=5445) (by decide +kernel) s125131x0_1 p125131x0_3 (by decide +kernel))
private theorem g125131 : Mixed 125132 125141 := from_sparse (skip_interval (n:=9) (w:=0x40180a4210028080604) (by decide +kernel))
private theorem s125141x0_1 : Sum (candidate 125141) 1 116 138 := checked (by decide +kernel)
private theorem p125141x0_1 : Sum (page 125141) 0 32 7337 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125141x1_2 : Sum (page 125141) 32 32 (-5908) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125141x2_3 : Sum (page 125141) 64 3 4002 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125141x1_3 : Sum (page 125141) 32 35 (-1906) := join (a:=32) (n:=32) (m:=3) (z:=(-5908)) (w:=4002) p125141x1_2 p125141x2_3
private theorem p125141x0_3 : Sum (page 125141) 0 67 5431 := join (a:=0) (n:=32) (m:=35) (z:=7337) (w:=(-1906)) p125141x0_1 p125141x1_3
private theorem r125141 : Mixed 125141 125142 := rect_one (certify (K:=116) (blocks:=67) (s:=138) (t:=5431) (by decide +kernel) s125141x0_1 p125141x0_3 (by decide +kernel))
private theorem g125141 : Mixed 125142 125149 := from_sparse (skip_interval (n:=7) (w:=0x101602798202e02) (by decide +kernel))
private theorem s125149x0_1 : Sum (candidate 125149) 1 116 133 := checked (by decide +kernel)
private theorem p125149x0_1 : Sum (page 125149) 0 32 7352 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125149x1_2 : Sum (page 125149) 32 32 (-5916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125149x2_3 : Sum (page 125149) 64 3 4000 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125149x1_3 : Sum (page 125149) 32 35 (-1916) := join (a:=32) (n:=32) (m:=3) (z:=(-5916)) (w:=4000) p125149x1_2 p125149x2_3
private theorem p125149x0_3 : Sum (page 125149) 0 67 5436 := join (a:=0) (n:=32) (m:=35) (z:=7352) (w:=(-1916)) p125149x0_1 p125149x1_3
private theorem r125149 : Mixed 125149 125150 := rect_one (certify (K:=116) (blocks:=67) (s:=133) (t:=5436) (by decide +kernel) s125149x0_1 p125149x0_3 (by decide +kernel))
private theorem g125149 : Mixed 125150 125183 := from_sparse (skip_interval (n:=33) (w:=0x2048112e02068200602148102202018400e02028101202178220202018100a02038800602) (by decide +kernel))
private theorem s125183x0_1 : Sum (candidate 125183) 1 116 82 := checked (by decide +kernel)
private theorem p125183x0_1 : Sum (page 125183) 0 32 7354 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125183x1_2 : Sum (page 125183) 32 32 (-5871) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125183x2_3 : Sum (page 125183) 64 3 4004 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125183x1_3 : Sum (page 125183) 32 35 (-1867) := join (a:=32) (n:=32) (m:=3) (z:=(-5871)) (w:=4004) p125183x1_2 p125183x2_3
private theorem p125183x0_3 : Sum (page 125183) 0 67 5487 := join (a:=0) (n:=32) (m:=35) (z:=7354) (w:=(-1867)) p125183x0_1 p125183x1_3
private theorem r125183 : Mixed 125183 125184 := rect_one (certify (K:=116) (blocks:=67) (s:=82) (t:=5487) (by decide +kernel) s125183x0_1 p125183x0_3 (by decide +kernel))
private theorem g125183 : Mixed 125184 125197 := from_sparse (skip_interval (n:=13) (w:=0x4028080608058082e04018080b00) (by decide +kernel))
private theorem s125197x0_1 : Sum (candidate 125197) 1 116 100 := checked (by decide +kernel)
private theorem p125197x0_1 : Sum (page 125197) 0 32 7335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125197x1_2 : Sum (page 125197) 32 32 (-5870) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125197x2_3 : Sum (page 125197) 64 3 4004 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125197x1_3 : Sum (page 125197) 32 35 (-1866) := join (a:=32) (n:=32) (m:=3) (z:=(-5870)) (w:=4004) p125197x1_2 p125197x2_3
private theorem p125197x0_3 : Sum (page 125197) 0 67 5469 := join (a:=0) (n:=32) (m:=35) (z:=7335) (w:=(-1866)) p125197x0_1 p125197x1_3
private theorem r125197 : Mixed 125197 125198 := rect_one (certify (K:=116) (blocks:=67) (s:=100) (t:=5469) (by decide +kernel) s125197x0_1 p125197x0_3 (by decide +kernel))
private theorem g125197 : Mixed 125198 125201 := from_sparse (skip_interval (n:=3) (w:=0x403602) (by decide +kernel))
private theorem s125201x0_1 : Sum (candidate 125201) 1 116 92 := checked (by decide +kernel)
private theorem p125201x0_1 : Sum (page 125201) 0 32 7348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125201x1_2 : Sum (page 125201) 32 32 (-5879) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125201x2_3 : Sum (page 125201) 64 3 4008 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125201x1_3 : Sum (page 125201) 32 35 (-1871) := join (a:=32) (n:=32) (m:=3) (z:=(-5879)) (w:=4008) p125201x1_2 p125201x2_3
private theorem p125201x0_3 : Sum (page 125201) 0 67 5477 := join (a:=0) (n:=32) (m:=35) (z:=7348) (w:=(-1871)) p125201x0_1 p125201x1_3
private theorem r125201 : Mixed 125201 125202 := rect_one (certify (K:=116) (blocks:=67) (s:=92) (t:=5477) (by decide +kernel) s125201x0_1 p125201x0_3 (by decide +kernel))
private theorem g125201 : Mixed 125202 125207 := from_sparse (skip_interval (n:=5) (w:=0x2018101a02) (by decide +kernel))
private theorem s125207x0_1 : Sum (candidate 125207) 1 116 118 := checked (by decide +kernel)
private theorem p125207x0_1 : Sum (page 125207) 0 32 7349 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125207x1_2 : Sum (page 125207) 32 32 (-5901) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125207x2_3 : Sum (page 125207) 64 3 4003 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125207x1_3 : Sum (page 125207) 32 35 (-1898) := join (a:=32) (n:=32) (m:=3) (z:=(-5901)) (w:=4003) p125207x1_2 p125207x2_3
private theorem p125207x0_3 : Sum (page 125207) 0 67 5451 := join (a:=0) (n:=32) (m:=35) (z:=7349) (w:=(-1898)) p125207x0_1 p125207x1_3
private theorem r125207 : Mixed 125207 125208 := rect_one (certify (K:=116) (blocks:=67) (s:=118) (t:=5451) (by decide +kernel) s125207x0_1 p125207x0_3 (by decide +kernel))
private theorem g125207 : Mixed 125208 125219 := from_sparse (skip_interval (n:=11) (w:=0x81220028081604018080e08) (by decide +kernel))
private theorem s125219x0_1 : Sum (candidate 125219) 1 116 129 := checked (by decide +kernel)
private theorem p125219x0_1 : Sum (page 125219) 0 32 7341 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125219x1_2 : Sum (page 125219) 32 32 (-5907) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125219x2_3 : Sum (page 125219) 64 3 4006 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125219x1_3 : Sum (page 125219) 32 35 (-1901) := join (a:=32) (n:=32) (m:=3) (z:=(-5907)) (w:=4006) p125219x1_2 p125219x2_3
private theorem p125219x0_3 : Sum (page 125219) 0 67 5440 := join (a:=0) (n:=32) (m:=35) (z:=7341) (w:=(-1901)) p125219x0_1 p125219x1_3
private theorem r125219 : Mixed 125219 125220 := rect_one (certify (K:=116) (blocks:=67) (s:=129) (t:=5440) (by decide +kernel) s125219x0_1 p125219x0_3 (by decide +kernel))
private theorem g125219 : Mixed 125220 125221 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s125221x0_1 : Sum (candidate 125221) 1 116 129 := checked (by decide +kernel)
private theorem p125221x0_1 : Sum (page 125221) 0 32 7345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125221x1_2 : Sum (page 125221) 32 32 (-5910) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125221x2_3 : Sum (page 125221) 64 3 4005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125221x1_3 : Sum (page 125221) 32 35 (-1905) := join (a:=32) (n:=32) (m:=3) (z:=(-5910)) (w:=4005) p125221x1_2 p125221x2_3
private theorem p125221x0_3 : Sum (page 125221) 0 67 5440 := join (a:=0) (n:=32) (m:=35) (z:=7345) (w:=(-1905)) p125221x0_1 p125221x1_3
private theorem r125221 : Mixed 125221 125222 := rect_one (certify (K:=116) (blocks:=67) (s:=129) (t:=5440) (by decide +kernel) s125221x0_1 p125221x0_3 (by decide +kernel))
private theorem g125221 : Mixed 125222 125231 := from_sparse (skip_interval (n:=9) (w:=0x201810c2020c8200602) (by decide +kernel))
private theorem s125231x0_1 : Sum (candidate 125231) 1 116 143 := checked (by decide +kernel)
private theorem p125231x0_1 : Sum (page 125231) 0 32 7310 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125231x1_2 : Sum (page 125231) 32 32 (-5882) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125231x2_3 : Sum (page 125231) 64 3 3998 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125231x1_3 : Sum (page 125231) 32 35 (-1884) := join (a:=32) (n:=32) (m:=3) (z:=(-5882)) (w:=3998) p125231x1_2 p125231x2_3
private theorem p125231x0_3 : Sum (page 125231) 0 67 5426 := join (a:=0) (n:=32) (m:=35) (z:=7310) (w:=(-1884)) p125231x0_1 p125231x1_3
private theorem r125231 : Mixed 125231 125232 := rect_one (certify (K:=116) (blocks:=67) (s:=143) (t:=5426) (by decide +kernel) s125231x0_1 p125231x0_3 (by decide +kernel))
private theorem g125231 : Mixed 125232 125243 := from_sparse (skip_interval (n:=11) (w:=0x80608088080e04048087a10) (by decide +kernel))
private theorem s125243x0_1 : Sum (candidate 125243) 1 116 176 := checked (by decide +kernel)
private theorem p125243x0_1 : Sum (page 125243) 0 32 7314 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125243x1_2 : Sum (page 125243) 32 32 (-5916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125243x2_3 : Sum (page 125243) 64 3 3995 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125243x1_3 : Sum (page 125243) 32 35 (-1921) := join (a:=32) (n:=32) (m:=3) (z:=(-5916)) (w:=3995) p125243x1_2 p125243x2_3
private theorem p125243x0_3 : Sum (page 125243) 0 67 5393 := join (a:=0) (n:=32) (m:=35) (z:=7314) (w:=(-1921)) p125243x0_1 p125243x1_3
private theorem r125243 : Mixed 125243 125244 := rect_one (certify (K:=116) (blocks:=67) (s:=176) (t:=5393) (by decide +kernel) s125243x0_1 p125243x0_3 (by decide +kernel))
private theorem g125243 : Mixed 125244 125261 := from_sparse (skip_interval (n:=17) (w:=0x401808160802808360403809f640018080a04) (by decide +kernel))
private theorem s125261x0_1 : Sum (candidate 125261) 1 116 216 := checked (by decide +kernel)
private theorem p125261x0_1 : Sum (page 125261) 0 32 7308 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125261x1_2 : Sum (page 125261) 32 32 (-5952) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125261x2_3 : Sum (page 125261) 64 3 3997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125261x1_3 : Sum (page 125261) 32 35 (-1955) := join (a:=32) (n:=32) (m:=3) (z:=(-5952)) (w:=3997) p125261x1_2 p125261x2_3
private theorem p125261x0_3 : Sum (page 125261) 0 67 5353 := join (a:=0) (n:=32) (m:=35) (z:=7308) (w:=(-1955)) p125261x0_1 p125261x1_3
private theorem r125261 : Mixed 125261 125262 := rect_one (certify (K:=116) (blocks:=67) (s:=216) (t:=5353) (by decide +kernel) s125261x0_1 p125261x0_3 (by decide +kernel))
private theorem g125261 : Mixed 125262 125269 := from_sparse (skip_interval (n:=7) (w:=0x12b60201841ca02) (by decide +kernel))
private theorem s125269x0_1 : Sum (candidate 125269) 1 116 201 := checked (by decide +kernel)
private theorem p125269x0_1 : Sum (page 125269) 0 32 7299 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125269x1_2 : Sum (page 125269) 32 32 (-5924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125269x2_3 : Sum (page 125269) 64 3 3993 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125269x1_3 : Sum (page 125269) 32 35 (-1931) := join (a:=32) (n:=32) (m:=3) (z:=(-5924)) (w:=3993) p125269x1_2 p125269x2_3
private theorem p125269x0_3 : Sum (page 125269) 0 67 5368 := join (a:=0) (n:=32) (m:=35) (z:=7299) (w:=(-1931)) p125269x0_1 p125269x1_3
private theorem r125269 : Mixed 125269 125270 := rect_one (certify (K:=116) (blocks:=67) (s:=201) (t:=5368) (by decide +kernel) s125269x0_1 p125269x0_3 (by decide +kernel))
private theorem g125269 : Mixed 125270 125287 := from_sparse (skip_interval (n:=17) (w:=0x2028100602068800e02018103202088201202) (by decide +kernel))
private theorem s125287x0_1 : Sum (candidate 125287) 1 116 227 := checked (by decide +kernel)
private theorem p125287x0_1 : Sum (page 125287) 0 32 7271 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125287x1_2 : Sum (page 125287) 32 32 (-5926) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125287x2_3 : Sum (page 125287) 64 3 3997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125287x1_3 : Sum (page 125287) 32 35 (-1929) := join (a:=32) (n:=32) (m:=3) (z:=(-5926)) (w:=3997) p125287x1_2 p125287x2_3
private theorem p125287x0_3 : Sum (page 125287) 0 67 5342 := join (a:=0) (n:=32) (m:=35) (z:=7271) (w:=(-1929)) p125287x0_1 p125287x1_3
private theorem r125287 : Mixed 125287 125288 := rect_one (certify (K:=116) (blocks:=67) (s:=227) (t:=5342) (by decide +kernel) s125287x0_1 p125287x0_3 (by decide +kernel))
private theorem g125287 : Mixed 125288 125299 := from_sparse (skip_interval (n:=11) (w:=0x8d610018086204ae8081208) (by decide +kernel))
private theorem s125299x0_1 : Sum (candidate 125299) 1 116 190 := checked (by decide +kernel)
private theorem p125299x0_1 : Sum (page 125299) 0 32 7294 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125299x1_2 : Sum (page 125299) 32 32 (-5914) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125299x2_3 : Sum (page 125299) 64 3 3999 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125299x1_3 : Sum (page 125299) 32 35 (-1915) := join (a:=32) (n:=32) (m:=3) (z:=(-5914)) (w:=3999) p125299x1_2 p125299x2_3
private theorem p125299x0_3 : Sum (page 125299) 0 67 5379 := join (a:=0) (n:=32) (m:=35) (z:=7294) (w:=(-1915)) p125299x0_1 p125299x1_3
private theorem r125299 : Mixed 125299 125300 := rect_one (certify (K:=116) (blocks:=67) (s:=190) (t:=5379) (by decide +kernel) s125299x0_1 p125299x0_3 (by decide +kernel))
private theorem g125299 : Mixed 125300 125303 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s125303x0_1 : Sum (candidate 125303) 1 116 180 := checked (by decide +kernel)
private theorem p125303x0_1 : Sum (page 125303) 0 32 7298 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125303x1_2 : Sum (page 125303) 32 32 (-5909) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125303x2_3 : Sum (page 125303) 64 3 4000 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125303x1_3 : Sum (page 125303) 32 35 (-1909) := join (a:=32) (n:=32) (m:=3) (z:=(-5909)) (w:=4000) p125303x1_2 p125303x2_3
private theorem p125303x0_3 : Sum (page 125303) 0 67 5389 := join (a:=0) (n:=32) (m:=35) (z:=7298) (w:=(-1909)) p125303x0_1 p125303x1_3
private theorem r125303 : Mixed 125303 125304 := rect_one (certify (K:=116) (blocks:=67) (s:=180) (t:=5389) (by decide +kernel) s125303x0_1 p125303x0_3 (by decide +kernel))
private theorem g125303 : Mixed 125304 125311 := from_sparse (skip_interval (n:=7) (w:=0x92a04288080a08) (by decide +kernel))
private theorem s125311x0_1 : Sum (candidate 125311) 1 116 155 := checked (by decide +kernel)
private theorem p125311x0_1 : Sum (page 125311) 0 32 7297 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125311x1_2 : Sum (page 125311) 32 32 (-5887) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125311x2_3 : Sum (page 125311) 64 3 4004 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125311x1_3 : Sum (page 125311) 32 35 (-1883) := join (a:=32) (n:=32) (m:=3) (z:=(-5887)) (w:=4004) p125311x1_2 p125311x2_3
private theorem p125311x0_3 : Sum (page 125311) 0 67 5414 := join (a:=0) (n:=32) (m:=35) (z:=7297) (w:=(-1883)) p125311x0_1 p125311x1_3
private theorem r125311 : Mixed 125311 125312 := rect_one (certify (K:=116) (blocks:=67) (s:=155) (t:=5414) (by decide +kernel) s125311x0_1 p125311x0_3 (by decide +kernel))
private theorem g125311 : Mixed 125312 125329 := from_sparse (skip_interval (n:=17) (w:=0x100b8081204058080e0801808e204028080680) (by decide +kernel))
private theorem s125329x0_1 : Sum (candidate 125329) 1 116 147 := checked (by decide +kernel)
private theorem p125329x0_1 : Sum (page 125329) 0 32 7341 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125329x1_2 : Sum (page 125329) 32 32 (-5916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125329x2_3 : Sum (page 125329) 64 3 3997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125329x1_3 : Sum (page 125329) 32 35 (-1919) := join (a:=32) (n:=32) (m:=3) (z:=(-5916)) (w:=3997) p125329x1_2 p125329x2_3
private theorem p125329x0_3 : Sum (page 125329) 0 67 5422 := join (a:=0) (n:=32) (m:=35) (z:=7341) (w:=(-1919)) p125329x0_1 p125329x1_3
private theorem r125329 : Mixed 125329 125330 := rect_one (certify (K:=116) (blocks:=67) (s:=147) (t:=5422) (by decide +kernel) s125329x0_1 p125329x0_3 (by decide +kernel))
private theorem g125329 : Mixed 125330 125339 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02068100602) (by decide +kernel))
private theorem s125339x0_1 : Sum (candidate 125339) 1 116 159 := checked (by decide +kernel)
private theorem p125339x0_1 : Sum (page 125339) 0 32 7348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125339x1_2 : Sum (page 125339) 32 32 (-5934) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125339x2_3 : Sum (page 125339) 64 3 3996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125339x1_3 : Sum (page 125339) 32 35 (-1938) := join (a:=32) (n:=32) (m:=3) (z:=(-5934)) (w:=3996) p125339x1_2 p125339x2_3
private theorem p125339x0_3 : Sum (page 125339) 0 67 5410 := join (a:=0) (n:=32) (m:=35) (z:=7348) (w:=(-1938)) p125339x0_1 p125339x1_3
private theorem r125339 : Mixed 125339 125340 := rect_one (certify (K:=116) (blocks:=67) (s:=159) (t:=5410) (by decide +kernel) s125339x0_1 p125339x0_3 (by decide +kernel))
private theorem g125339 : Mixed 125340 125353 := from_sparse (skip_interval (n:=13) (w:=0x8338080604518080a20048082204) (by decide +kernel))
private theorem s125353x0_1 : Sum (candidate 125353) 1 116 157 := checked (by decide +kernel)
private theorem p125353x0_1 : Sum (page 125353) 0 32 7369 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125353x1_2 : Sum (page 125353) 32 32 (-5951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125353x2_3 : Sum (page 125353) 64 3 3994 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125353x1_3 : Sum (page 125353) 32 35 (-1957) := join (a:=32) (n:=32) (m:=3) (z:=(-5951)) (w:=3994) p125353x1_2 p125353x2_3
private theorem p125353x0_3 : Sum (page 125353) 0 67 5412 := join (a:=0) (n:=32) (m:=35) (z:=7369) (w:=(-1957)) p125353x0_1 p125353x1_3
private theorem r125353 : Mixed 125353 125354 := rect_one (certify (K:=116) (blocks:=67) (s:=157) (t:=5412) (by decide +kernel) s125353x0_1 p125353x0_3 (by decide +kernel))
private theorem g125353 : Mixed 125354 125371 := from_sparse (skip_interval (n:=17) (w:=0x28d8200602028100e020d8401a02218100602) (by decide +kernel))
private theorem s125371x0_1 : Sum (candidate 125371) 1 116 173 := checked (by decide +kernel)
private theorem p125371x0_1 : Sum (page 125371) 0 32 7378 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125371x1_2 : Sum (page 125371) 32 32 (-5973) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125371x2_3 : Sum (page 125371) 64 3 3991 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125371x1_3 : Sum (page 125371) 32 35 (-1982) := join (a:=32) (n:=32) (m:=3) (z:=(-5973)) (w:=3991) p125371x1_2 p125371x2_3
private theorem p125371x0_3 : Sum (page 125371) 0 67 5396 := join (a:=0) (n:=32) (m:=35) (z:=7378) (w:=(-1982)) p125371x0_1 p125371x1_3
private theorem r125371 : Mixed 125371 125372 := rect_one (certify (K:=116) (blocks:=67) (s:=173) (t:=5396) (by decide +kernel) s125371x0_1 p125371x0_3 (by decide +kernel))
private theorem g125371 : Mixed 125372 125383 := from_sparse (skip_interval (n:=11) (w:=0x82604048080e403e8080604) (by decide +kernel))
private theorem s125383x0_1 : Sum (candidate 125383) 1 116 159 := checked (by decide +kernel)
private theorem p125383x0_1 : Sum (page 125383) 0 32 7401 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125383x1_2 : Sum (page 125383) 32 32 (-5977) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125383x2_3 : Sum (page 125383) 64 3 3986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125383x1_3 : Sum (page 125383) 32 35 (-1991) := join (a:=32) (n:=32) (m:=3) (z:=(-5977)) (w:=3986) p125383x1_2 p125383x2_3
private theorem p125383x0_3 : Sum (page 125383) 0 67 5410 := join (a:=0) (n:=32) (m:=35) (z:=7401) (w:=(-1991)) p125383x0_1 p125383x1_3
private theorem r125383 : Mixed 125383 125384 := rect_one (certify (K:=116) (blocks:=67) (s:=159) (t:=5410) (by decide +kernel) s125383x0_1 p125383x0_3 (by decide +kernel))
private theorem g125383 : Mixed 125384 125387 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s125387x0_1 : Sum (candidate 125387) 1 116 157 := checked (by decide +kernel)
private theorem p125387x0_1 : Sum (page 125387) 0 32 7394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125387x1_2 : Sum (page 125387) 32 32 (-5971) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125387x2_3 : Sum (page 125387) 64 3 3989 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125387x1_3 : Sum (page 125387) 32 35 (-1982) := join (a:=32) (n:=32) (m:=3) (z:=(-5971)) (w:=3989) p125387x1_2 p125387x2_3
private theorem p125387x0_3 : Sum (page 125387) 0 67 5412 := join (a:=0) (n:=32) (m:=35) (z:=7394) (w:=(-1982)) p125387x0_1 p125387x1_3
private theorem r125387 : Mixed 125387 125388 := rect_one (certify (K:=116) (blocks:=67) (s:=157) (t:=5412) (by decide +kernel) s125387x0_1 p125387x0_3 (by decide +kernel))
private theorem g125387 : Mixed 125388 125399 := from_sparse (skip_interval (n:=11) (w:=0x81204028084a10018081604) (by decide +kernel))
private theorem s125399x0_1 : Sum (candidate 125399) 1 116 187 := checked (by decide +kernel)
private theorem p125399x0_1 : Sum (page 125399) 0 32 7370 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125399x1_2 : Sum (page 125399) 32 32 (-5976) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125399x2_3 : Sum (page 125399) 64 3 3988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125399x1_3 : Sum (page 125399) 32 35 (-1988) := join (a:=32) (n:=32) (m:=3) (z:=(-5976)) (w:=3988) p125399x1_2 p125399x2_3
private theorem p125399x0_3 : Sum (page 125399) 0 67 5382 := join (a:=0) (n:=32) (m:=35) (z:=7370) (w:=(-1988)) p125399x0_1 p125399x1_3
private theorem r125399 : Mixed 125399 125400 := rect_one (certify (K:=116) (blocks:=67) (s:=187) (t:=5382) (by decide +kernel) s125399x0_1 p125399x0_3 (by decide +kernel))
private theorem g125399 : Mixed 125400 125407 := from_sparse (skip_interval (n:=7) (w:=0x80a0401808b208) (by decide +kernel))
private theorem s125407x0_1 : Sum (candidate 125407) 1 116 183 := checked (by decide +kernel)
private theorem p125407x0_1 : Sum (page 125407) 0 32 7356 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125407x1_2 : Sum (page 125407) 32 32 (-5965) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125407x2_3 : Sum (page 125407) 64 3 3995 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125407x1_3 : Sum (page 125407) 32 35 (-1970) := join (a:=32) (n:=32) (m:=3) (z:=(-5965)) (w:=3995) p125407x1_2 p125407x2_3
private theorem p125407x0_3 : Sum (page 125407) 0 67 5386 := join (a:=0) (n:=32) (m:=35) (z:=7356) (w:=(-1970)) p125407x0_1 p125407x1_3
private theorem r125407 : Mixed 125407 125408 := rect_one (certify (K:=116) (blocks:=67) (s:=183) (t:=5386) (by decide +kernel) s125407x0_1 p125407x0_3 (by decide +kernel))
private theorem g125407 : Mixed 125408 125423 := from_sparse (skip_interval (n:=15) (w:=0x80604038094e080d808a604058080620) (by decide +kernel))
private theorem s125423x0_1 : Sum (candidate 125423) 1 116 164 := checked (by decide +kernel)
private theorem p125423x0_1 : Sum (page 125423) 0 32 7380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125423x1_2 : Sum (page 125423) 32 32 (-5970) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125423x2_3 : Sum (page 125423) 64 3 3995 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125423x1_3 : Sum (page 125423) 32 35 (-1975) := join (a:=32) (n:=32) (m:=3) (z:=(-5970)) (w:=3995) p125423x1_2 p125423x2_3
private theorem p125423x0_3 : Sum (page 125423) 0 67 5405 := join (a:=0) (n:=32) (m:=35) (z:=7380) (w:=(-1975)) p125423x0_1 p125423x1_3
private theorem r125423 : Mixed 125423 125424 := rect_one (certify (K:=116) (blocks:=67) (s:=164) (t:=5405) (by decide +kernel) s125423x0_1 p125423x0_3 (by decide +kernel))
private theorem g125423 : Mixed 125424 125429 := from_sparse (skip_interval (n:=5) (w:=0x4018083210) (by decide +kernel))
private theorem s125429x0_1 : Sum (candidate 125429) 1 116 185 := checked (by decide +kernel)
private theorem p125429x0_1 : Sum (page 125429) 0 32 7354 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125429x1_2 : Sum (page 125429) 32 32 (-5966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125429x2_3 : Sum (page 125429) 64 3 3996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125429x1_3 : Sum (page 125429) 32 35 (-1970) := join (a:=32) (n:=32) (m:=3) (z:=(-5966)) (w:=3996) p125429x1_2 p125429x2_3
private theorem p125429x0_3 : Sum (page 125429) 0 67 5384 := join (a:=0) (n:=32) (m:=35) (z:=7354) (w:=(-1970)) p125429x0_1 p125429x1_3
private theorem r125429 : Mixed 125429 125430 := rect_one (certify (K:=116) (blocks:=67) (s:=185) (t:=5384) (by decide +kernel) s125429x0_1 p125429x0_3 (by decide +kernel))
private theorem g125429 : Mixed 125430 125441 := from_sparse (skip_interval (n:=11) (w:=0x3d40602068100a02048205602) (by decide +kernel))
private theorem s125441x0_1 : Sum (candidate 125441) 1 116 201 := checked (by decide +kernel)
private theorem p125441x0_1 : Sum (page 125441) 0 32 7351 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125441x1_2 : Sum (page 125441) 32 32 (-5969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125441x2_3 : Sum (page 125441) 64 3 3986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125441x1_3 : Sum (page 125441) 32 35 (-1983) := join (a:=32) (n:=32) (m:=3) (z:=(-5969)) (w:=3986) p125441x1_2 p125441x2_3
private theorem p125441x0_3 : Sum (page 125441) 0 67 5368 := join (a:=0) (n:=32) (m:=35) (z:=7351) (w:=(-1983)) p125441x0_1 p125441x1_3
private theorem r125441 : Mixed 125441 125442 := rect_one (certify (K:=116) (blocks:=67) (s:=201) (t:=5368) (by decide +kernel) s125441x0_1 p125441x0_3 (by decide +kernel))
private theorem g125441 : Mixed 125442 125453 := from_sparse (skip_interval (n:=11) (w:=0x101202a58200e02018102202) (by decide +kernel))
private theorem s125453x0_1 : Sum (candidate 125453) 1 116 234 := checked (by decide +kernel)
private theorem p125453x0_1 : Sum (page 125453) 0 32 7331 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125453x1_2 : Sum (page 125453) 32 32 (-5980) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125453x2_3 : Sum (page 125453) 64 3 3984 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125453x1_3 : Sum (page 125453) 32 35 (-1996) := join (a:=32) (n:=32) (m:=3) (z:=(-5980)) (w:=3984) p125453x1_2 p125453x2_3
private theorem p125453x0_3 : Sum (page 125453) 0 67 5335 := join (a:=0) (n:=32) (m:=35) (z:=7331) (w:=(-1996)) p125453x0_1 p125453x1_3
private theorem r125453 : Mixed 125453 125454 := rect_one (certify (K:=116) (blocks:=67) (s:=234) (t:=5335) (by decide +kernel) s125453x0_1 p125453x0_3 (by decide +kernel))
private theorem g125453 : Mixed 125454 125471 := from_sparse (skip_interval (n:=17) (w:=0x2288104a0202820060203810da02018400a02) (by decide +kernel))
private theorem s125471x0_1 : Sum (candidate 125471) 1 116 230 := checked (by decide +kernel)
private theorem p125471x0_1 : Sum (page 125471) 0 32 7322 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125471x1_2 : Sum (page 125471) 32 32 (-5961) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125471x2_3 : Sum (page 125471) 64 3 3978 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125471x1_3 : Sum (page 125471) 32 35 (-1983) := join (a:=32) (n:=32) (m:=3) (z:=(-5961)) (w:=3978) p125471x1_2 p125471x2_3
private theorem p125471x0_3 : Sum (page 125471) 0 67 5339 := join (a:=0) (n:=32) (m:=35) (z:=7322) (w:=(-1983)) p125471x0_1 p125471x1_3
private theorem r125471 : Mixed 125471 125472 := rect_one (certify (K:=116) (blocks:=67) (s:=230) (t:=5339) (by decide +kernel) s125471x0_1 p125471x0_3 (by decide +kernel))
private theorem g125471 : Mixed 125472 125497 := from_sparse (skip_interval (n:=25) (w:=0x8028080604218086210048080a040e808060859808f2040180a1e20) (by decide +kernel))
private theorem s125497x0_1 : Sum (candidate 125497) 1 116 205 := checked (by decide +kernel)
private theorem p125497x0_1 : Sum (page 125497) 0 32 7314 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125497x1_2 : Sum (page 125497) 32 32 (-5932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125497x2_3 : Sum (page 125497) 64 3 3982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125497x1_3 : Sum (page 125497) 32 35 (-1950) := join (a:=32) (n:=32) (m:=3) (z:=(-5932)) (w:=3982) p125497x1_2 p125497x2_3
private theorem p125497x0_3 : Sum (page 125497) 0 67 5364 := join (a:=0) (n:=32) (m:=35) (z:=7314) (w:=(-1950)) p125497x0_1 p125497x1_3
private theorem r125497 : Mixed 125497 125498 := rect_one (certify (K:=116) (blocks:=67) (s:=205) (t:=5364) (by decide +kernel) s125497x0_1 p125497x0_3 (by decide +kernel))
private theorem g125497 : Mixed 125498 125507 := from_sparse (skip_interval (n:=9) (w:=0x2049000e02148100602) (by decide +kernel))
private theorem s125507x0_1 : Sum (candidate 125507) 1 116 205 := checked (by decide +kernel)
private theorem p125507x0_1 : Sum (page 125507) 0 32 7312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125507x1_2 : Sum (page 125507) 32 32 (-5935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125507x2_3 : Sum (page 125507) 64 3 3987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125507x1_3 : Sum (page 125507) 32 35 (-1948) := join (a:=32) (n:=32) (m:=3) (z:=(-5935)) (w:=3987) p125507x1_2 p125507x2_3
private theorem p125507x0_3 : Sum (page 125507) 0 67 5364 := join (a:=0) (n:=32) (m:=35) (z:=7312) (w:=(-1948)) p125507x0_1 p125507x1_3
private theorem r125507 : Mixed 125507 125508 := rect_one (certify (K:=116) (blocks:=67) (s:=205) (t:=5364) (by decide +kernel) s125507x0_1 p125507x0_3 (by decide +kernel))
private theorem g125507 : Mixed 125508 125509 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s125509x0_1 : Sum (candidate 125509) 1 116 212 := checked (by decide +kernel)
private theorem p125509x0_1 : Sum (page 125509) 0 32 7313 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125509x1_2 : Sum (page 125509) 32 32 (-5944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125509x2_3 : Sum (page 125509) 64 3 3988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125509x1_3 : Sum (page 125509) 32 35 (-1956) := join (a:=32) (n:=32) (m:=3) (z:=(-5944)) (w:=3988) p125509x1_2 p125509x2_3
private theorem p125509x0_3 : Sum (page 125509) 0 67 5357 := join (a:=0) (n:=32) (m:=35) (z:=7313) (w:=(-1956)) p125509x0_1 p125509x1_3
private theorem r125509 : Mixed 125509 125510 := rect_one (certify (K:=116) (blocks:=67) (s:=212) (t:=5357) (by decide +kernel) s125509x0_1 p125509x0_3 (by decide +kernel))
private theorem g125509 : Mixed 125510 125527 := from_sparse (skip_interval (n:=17) (w:=0x20c8103602058403e02018100a029c8200602) (by decide +kernel))
private theorem s125527x0_1 : Sum (candidate 125527) 1 116 215 := checked (by decide +kernel)
private theorem p125527x0_1 : Sum (page 125527) 0 32 7319 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125527x1_2 : Sum (page 125527) 32 32 (-5951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125527x2_3 : Sum (page 125527) 64 3 3986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125527x1_3 : Sum (page 125527) 32 35 (-1965) := join (a:=32) (n:=32) (m:=3) (z:=(-5951)) (w:=3986) p125527x1_2 p125527x2_3
private theorem p125527x0_3 : Sum (page 125527) 0 67 5354 := join (a:=0) (n:=32) (m:=35) (z:=7319) (w:=(-1965)) p125527x0_1 p125527x1_3
private theorem r125527 : Mixed 125527 125528 := rect_one (certify (K:=116) (blocks:=67) (s:=215) (t:=5354) (by decide +kernel) s125527x0_1 p125527x0_3 (by decide +kernel))
private theorem g125527 : Mixed 125528 125539 := from_sparse (skip_interval (n:=11) (w:=0x85e20018082604038080608) (by decide +kernel))
private theorem s125539x0_1 : Sum (candidate 125539) 1 116 189 := checked (by decide +kernel)
private theorem p125539x0_1 : Sum (page 125539) 0 32 7321 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125539x1_2 : Sum (page 125539) 32 32 (-5932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125539x2_3 : Sum (page 125539) 64 3 3991 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125539x1_3 : Sum (page 125539) 32 35 (-1941) := join (a:=32) (n:=32) (m:=3) (z:=(-5932)) (w:=3991) p125539x1_2 p125539x2_3
private theorem p125539x0_3 : Sum (page 125539) 0 67 5380 := join (a:=0) (n:=32) (m:=35) (z:=7321) (w:=(-1941)) p125539x0_1 p125539x1_3
private theorem r125539 : Mixed 125539 125540 := rect_one (certify (K:=116) (blocks:=67) (s:=189) (t:=5380) (by decide +kernel) s125539x0_1 p125539x0_3 (by decide +kernel))
private theorem g125539 : Mixed 125540 125551 := from_sparse (skip_interval (n:=11) (w:=0x9be04018080a08058081204) (by decide +kernel))
private theorem s125551x0_1 : Sum (candidate 125551) 1 116 169 := checked (by decide +kernel)
private theorem p125551x0_1 : Sum (page 125551) 0 32 7331 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125551x1_2 : Sum (page 125551) 32 32 (-5919) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125551x2_3 : Sum (page 125551) 64 3 3988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125551x1_3 : Sum (page 125551) 32 35 (-1931) := join (a:=32) (n:=32) (m:=3) (z:=(-5919)) (w:=3988) p125551x1_2 p125551x2_3
private theorem p125551x0_3 : Sum (page 125551) 0 67 5400 := join (a:=0) (n:=32) (m:=35) (z:=7331) (w:=(-1931)) p125551x0_1 p125551x1_3
private theorem r125551 : Mixed 125551 125552 := rect_one (certify (K:=116) (blocks:=67) (s:=169) (t:=5400) (by decide +kernel) s125551x0_1 p125551x0_3 (by decide +kernel))
private theorem g125551 : Mixed 125552 125591 := from_sparse (skip_interval (n:=39) (w:=0x80604188080a10018083e040880836080c8080e04018098e8054808060499809e208048082e04028080610) (by decide +kernel))
private theorem s125591x0_1 : Sum (candidate 125591) 1 116 144 := checked (by decide +kernel)
private theorem p125591x0_1 : Sum (page 125591) 0 32 7308 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125591x1_2 : Sum (page 125591) 32 32 (-5873) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125591x2_3 : Sum (page 125591) 64 3 3990 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125591x1_3 : Sum (page 125591) 32 35 (-1883) := join (a:=32) (n:=32) (m:=3) (z:=(-5873)) (w:=3990) p125591x1_2 p125591x2_3
private theorem p125591x0_3 : Sum (page 125591) 0 67 5425 := join (a:=0) (n:=32) (m:=35) (z:=7308) (w:=(-1883)) p125591x0_1 p125591x1_3
private theorem r125591 : Mixed 125591 125592 := rect_one (certify (K:=116) (blocks:=67) (s:=144) (t:=5425) (by decide +kernel) s125591x0_1 p125591x0_3 (by decide +kernel))
private theorem g125591 : Mixed 125592 125597 := from_sparse (skip_interval (n:=5) (w:=0x4048081a08) (by decide +kernel))
private theorem s125597x0_1 : Sum (candidate 125597) 1 116 132 := checked (by decide +kernel)
private theorem p125597x0_1 : Sum (page 125597) 0 32 7316 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125597x1_2 : Sum (page 125597) 32 32 (-5871) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125597x2_3 : Sum (page 125597) 64 3 3992 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125597x1_3 : Sum (page 125597) 32 35 (-1879) := join (a:=32) (n:=32) (m:=3) (z:=(-5871)) (w:=3992) p125597x1_2 p125597x2_3
private theorem p125597x0_3 : Sum (page 125597) 0 67 5437 := join (a:=0) (n:=32) (m:=35) (z:=7316) (w:=(-1879)) p125597x0_1 p125597x1_3
private theorem r125597 : Mixed 125597 125598 := rect_one (certify (K:=116) (blocks:=67) (s:=132) (t:=5437) (by decide +kernel) s125597x0_1 p125597x0_3 (by decide +kernel))
private theorem g125597 : Mixed 125598 125617 := from_sparse (skip_interval (n:=19) (w:=0x400a02048107602058200602028102e02018803a02) (by decide +kernel))
private theorem s125617x0_1 : Sum (candidate 125617) 1 116 93 := checked (by decide +kernel)
private theorem p125617x0_1 : Sum (page 125617) 0 32 7338 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125617x1_2 : Sum (page 125617) 32 32 (-5858) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125617x2_3 : Sum (page 125617) 64 3 3996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125617x1_3 : Sum (page 125617) 32 35 (-1862) := join (a:=32) (n:=32) (m:=3) (z:=(-5858)) (w:=3996) p125617x1_2 p125617x2_3
private theorem p125617x0_3 : Sum (page 125617) 0 67 5476 := join (a:=0) (n:=32) (m:=35) (z:=7338) (w:=(-1862)) p125617x0_1 p125617x1_3
private theorem r125617 : Mixed 125617 125618 := rect_one (certify (K:=116) (blocks:=67) (s:=93) (t:=5476) (by decide +kernel) s125617x0_1 p125617x0_3 (by decide +kernel))
private theorem g125617 : Mixed 125618 125621 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s125621x0_1 : Sum (candidate 125621) 1 116 115 := checked (by decide +kernel)
private theorem p125621x0_1 : Sum (page 125621) 0 32 7334 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125621x1_2 : Sum (page 125621) 32 32 (-5878) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125621x2_3 : Sum (page 125621) 64 3 3998 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125621x1_3 : Sum (page 125621) 32 35 (-1880) := join (a:=32) (n:=32) (m:=3) (z:=(-5878)) (w:=3998) p125621x1_2 p125621x2_3
private theorem p125621x0_3 : Sum (page 125621) 0 67 5454 := join (a:=0) (n:=32) (m:=35) (z:=7334) (w:=(-1880)) p125621x0_1 p125621x1_3
private theorem r125621 : Mixed 125621 125622 := rect_one (certify (K:=116) (blocks:=67) (s:=115) (t:=5454) (by decide +kernel) s125621x0_1 p125621x0_3 (by decide +kernel))
private theorem g125621 : Mixed 125622 125627 := from_sparse (skip_interval (n:=5) (w:=0x2018221a02) (by decide +kernel))
private theorem s125627x0_1 : Sum (candidate 125627) 1 116 128 := checked (by decide +kernel)
private theorem p125627x0_1 : Sum (page 125627) 0 32 7302 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125627x1_2 : Sum (page 125627) 32 32 (-5859) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125627x2_3 : Sum (page 125627) 64 3 3998 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125627x1_3 : Sum (page 125627) 32 35 (-1861) := join (a:=32) (n:=32) (m:=3) (z:=(-5859)) (w:=3998) p125627x1_2 p125627x2_3
private theorem p125627x0_3 : Sum (page 125627) 0 67 5441 := join (a:=0) (n:=32) (m:=35) (z:=7302) (w:=(-1861)) p125627x0_1 p125627x1_3
private theorem r125627 : Mixed 125627 125628 := rect_one (certify (K:=116) (blocks:=67) (s:=128) (t:=5441) (by decide +kernel) s125627x0_1 p125627x0_3 (by decide +kernel))
private theorem g125627 : Mixed 125628 125639 := from_sparse (skip_interval (n:=11) (w:=0x80604028089240798080e04) (by decide +kernel))
private theorem s125639x0_1 : Sum (candidate 125639) 1 116 151 := checked (by decide +kernel)
private theorem p125639x0_1 : Sum (page 125639) 0 32 7303 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125639x1_2 : Sum (page 125639) 32 32 (-5886) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125639x2_3 : Sum (page 125639) 64 3 4001 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125639x1_3 : Sum (page 125639) 32 35 (-1885) := join (a:=32) (n:=32) (m:=3) (z:=(-5886)) (w:=4001) p125639x1_2 p125639x2_3
private theorem p125639x0_3 : Sum (page 125639) 0 67 5418 := join (a:=0) (n:=32) (m:=35) (z:=7303) (w:=(-1885)) p125639x0_1 p125639x1_3
private theorem r125639 : Mixed 125639 125640 := rect_one (certify (K:=116) (blocks:=67) (s:=151) (t:=5418) (by decide +kernel) s125639x0_1 p125639x0_3 (by decide +kernel))
private theorem g125639 : Mixed 125640 125641 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s125641x0_1 : Sum (candidate 125641) 1 116 171 := checked (by decide +kernel)
private theorem p125641x0_1 : Sum (page 125641) 0 32 7299 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125641x1_2 : Sum (page 125641) 32 32 (-5899) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125641x2_3 : Sum (page 125641) 64 3 3998 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125641x1_3 : Sum (page 125641) 32 35 (-1901) := join (a:=32) (n:=32) (m:=3) (z:=(-5899)) (w:=3998) p125641x1_2 p125641x2_3
private theorem p125641x0_3 : Sum (page 125641) 0 67 5398 := join (a:=0) (n:=32) (m:=35) (z:=7299) (w:=(-1901)) p125641x0_1 p125641x1_3
private theorem r125641 : Mixed 125641 125642 := rect_one (certify (K:=116) (blocks:=67) (s:=171) (t:=5398) (by decide +kernel) s125641x0_1 p125641x0_3 (by decide +kernel))
private theorem g125641 : Mixed 125642 125651 := from_sparse (skip_interval (n:=9) (w:=0x2048402202028100602) (by decide +kernel))
private theorem h0_1 : Mixed 125101 125102 := r125101
private theorem h1_2 : Mixed 125102 125107 := g125101
private theorem h2_3 : Mixed 125107 125108 := r125107
private theorem h1_3 : Mixed 125102 125108 := mixed_join (b:=125107) h1_2 h2_3
private theorem h0_3 : Mixed 125101 125108 := mixed_join (b:=125102) h0_1 h1_3
private theorem h3_4 : Mixed 125108 125113 := g125107
private theorem h4_5 : Mixed 125113 125114 := r125113
private theorem h5_6 : Mixed 125114 125117 := g125113
private theorem h4_6 : Mixed 125113 125117 := mixed_join (b:=125114) h4_5 h5_6
private theorem h3_6 : Mixed 125108 125117 := mixed_join (b:=125113) h3_4 h4_6
private theorem h0_6 : Mixed 125101 125117 := mixed_join (b:=125108) h0_3 h3_6
private theorem h6_7 : Mixed 125117 125118 := r125117
private theorem h7_8 : Mixed 125118 125119 := g125117
private theorem h8_9 : Mixed 125119 125120 := r125119
private theorem h7_9 : Mixed 125118 125120 := mixed_join (b:=125119) h7_8 h8_9
private theorem h6_9 : Mixed 125117 125120 := mixed_join (b:=125118) h6_7 h7_9
private theorem h9_10 : Mixed 125120 125131 := g125119
private theorem h10_11 : Mixed 125131 125132 := r125131
private theorem h11_12 : Mixed 125132 125141 := g125131
private theorem h10_12 : Mixed 125131 125141 := mixed_join (b:=125132) h10_11 h11_12
private theorem h9_12 : Mixed 125120 125141 := mixed_join (b:=125131) h9_10 h10_12
private theorem h6_12 : Mixed 125117 125141 := mixed_join (b:=125120) h6_9 h9_12
private theorem h0_12 : Mixed 125101 125141 := mixed_join (b:=125117) h0_6 h6_12
private theorem h12_13 : Mixed 125141 125142 := r125141
private theorem h13_14 : Mixed 125142 125149 := g125141
private theorem h14_15 : Mixed 125149 125150 := r125149
private theorem h13_15 : Mixed 125142 125150 := mixed_join (b:=125149) h13_14 h14_15
private theorem h12_15 : Mixed 125141 125150 := mixed_join (b:=125142) h12_13 h13_15
private theorem h15_16 : Mixed 125150 125183 := g125149
private theorem h16_17 : Mixed 125183 125184 := r125183
private theorem h17_18 : Mixed 125184 125197 := g125183
private theorem h16_18 : Mixed 125183 125197 := mixed_join (b:=125184) h16_17 h17_18
private theorem h15_18 : Mixed 125150 125197 := mixed_join (b:=125183) h15_16 h16_18
private theorem h12_18 : Mixed 125141 125197 := mixed_join (b:=125150) h12_15 h15_18
private theorem h18_19 : Mixed 125197 125198 := r125197
private theorem h19_20 : Mixed 125198 125201 := g125197
private theorem h20_21 : Mixed 125201 125202 := r125201
private theorem h19_21 : Mixed 125198 125202 := mixed_join (b:=125201) h19_20 h20_21
private theorem h18_21 : Mixed 125197 125202 := mixed_join (b:=125198) h18_19 h19_21
private theorem h21_22 : Mixed 125202 125207 := g125201
private theorem h22_23 : Mixed 125207 125208 := r125207
private theorem h23_24 : Mixed 125208 125219 := g125207
private theorem h22_24 : Mixed 125207 125219 := mixed_join (b:=125208) h22_23 h23_24
private theorem h21_24 : Mixed 125202 125219 := mixed_join (b:=125207) h21_22 h22_24
private theorem h18_24 : Mixed 125197 125219 := mixed_join (b:=125202) h18_21 h21_24
private theorem h12_24 : Mixed 125141 125219 := mixed_join (b:=125197) h12_18 h18_24
private theorem h0_24 : Mixed 125101 125219 := mixed_join (b:=125141) h0_12 h12_24
private theorem h24_25 : Mixed 125219 125220 := r125219
private theorem h25_26 : Mixed 125220 125221 := g125219
private theorem h26_27 : Mixed 125221 125222 := r125221
private theorem h25_27 : Mixed 125220 125222 := mixed_join (b:=125221) h25_26 h26_27
private theorem h24_27 : Mixed 125219 125222 := mixed_join (b:=125220) h24_25 h25_27
private theorem h27_28 : Mixed 125222 125231 := g125221
private theorem h28_29 : Mixed 125231 125232 := r125231
private theorem h29_30 : Mixed 125232 125243 := g125231
private theorem h28_30 : Mixed 125231 125243 := mixed_join (b:=125232) h28_29 h29_30
private theorem h27_30 : Mixed 125222 125243 := mixed_join (b:=125231) h27_28 h28_30
private theorem h24_30 : Mixed 125219 125243 := mixed_join (b:=125222) h24_27 h27_30
private theorem h30_31 : Mixed 125243 125244 := r125243
private theorem h31_32 : Mixed 125244 125261 := g125243
private theorem h32_33 : Mixed 125261 125262 := r125261
private theorem h31_33 : Mixed 125244 125262 := mixed_join (b:=125261) h31_32 h32_33
private theorem h30_33 : Mixed 125243 125262 := mixed_join (b:=125244) h30_31 h31_33
private theorem h33_34 : Mixed 125262 125269 := g125261
private theorem h34_35 : Mixed 125269 125270 := r125269
private theorem h35_36 : Mixed 125270 125287 := g125269
private theorem h34_36 : Mixed 125269 125287 := mixed_join (b:=125270) h34_35 h35_36
private theorem h33_36 : Mixed 125262 125287 := mixed_join (b:=125269) h33_34 h34_36
private theorem h30_36 : Mixed 125243 125287 := mixed_join (b:=125262) h30_33 h33_36
private theorem h24_36 : Mixed 125219 125287 := mixed_join (b:=125243) h24_30 h30_36
private theorem h36_37 : Mixed 125287 125288 := r125287
private theorem h37_38 : Mixed 125288 125299 := g125287
private theorem h38_39 : Mixed 125299 125300 := r125299
private theorem h37_39 : Mixed 125288 125300 := mixed_join (b:=125299) h37_38 h38_39
private theorem h36_39 : Mixed 125287 125300 := mixed_join (b:=125288) h36_37 h37_39
private theorem h39_40 : Mixed 125300 125303 := g125299
private theorem h40_41 : Mixed 125303 125304 := r125303
private theorem h41_42 : Mixed 125304 125311 := g125303
private theorem h40_42 : Mixed 125303 125311 := mixed_join (b:=125304) h40_41 h41_42
private theorem h39_42 : Mixed 125300 125311 := mixed_join (b:=125303) h39_40 h40_42
private theorem h36_42 : Mixed 125287 125311 := mixed_join (b:=125300) h36_39 h39_42
private theorem h42_43 : Mixed 125311 125312 := r125311
private theorem h43_44 : Mixed 125312 125329 := g125311
private theorem h44_45 : Mixed 125329 125330 := r125329
private theorem h43_45 : Mixed 125312 125330 := mixed_join (b:=125329) h43_44 h44_45
private theorem h42_45 : Mixed 125311 125330 := mixed_join (b:=125312) h42_43 h43_45
private theorem h45_46 : Mixed 125330 125339 := g125329
private theorem h46_47 : Mixed 125339 125340 := r125339
private theorem h47_48 : Mixed 125340 125353 := g125339
private theorem h46_48 : Mixed 125339 125353 := mixed_join (b:=125340) h46_47 h47_48
private theorem h45_48 : Mixed 125330 125353 := mixed_join (b:=125339) h45_46 h46_48
private theorem h42_48 : Mixed 125311 125353 := mixed_join (b:=125330) h42_45 h45_48
private theorem h36_48 : Mixed 125287 125353 := mixed_join (b:=125311) h36_42 h42_48
private theorem h24_48 : Mixed 125219 125353 := mixed_join (b:=125287) h24_36 h36_48
private theorem h0_48 : Mixed 125101 125353 := mixed_join (b:=125219) h0_24 h24_48
private theorem h48_49 : Mixed 125353 125354 := r125353
private theorem h49_50 : Mixed 125354 125371 := g125353
private theorem h50_51 : Mixed 125371 125372 := r125371
private theorem h49_51 : Mixed 125354 125372 := mixed_join (b:=125371) h49_50 h50_51
private theorem h48_51 : Mixed 125353 125372 := mixed_join (b:=125354) h48_49 h49_51
private theorem h51_52 : Mixed 125372 125383 := g125371
private theorem h52_53 : Mixed 125383 125384 := r125383
private theorem h53_54 : Mixed 125384 125387 := g125383
private theorem h52_54 : Mixed 125383 125387 := mixed_join (b:=125384) h52_53 h53_54
private theorem h51_54 : Mixed 125372 125387 := mixed_join (b:=125383) h51_52 h52_54
private theorem h48_54 : Mixed 125353 125387 := mixed_join (b:=125372) h48_51 h51_54
private theorem h54_55 : Mixed 125387 125388 := r125387
private theorem h55_56 : Mixed 125388 125399 := g125387
private theorem h56_57 : Mixed 125399 125400 := r125399
private theorem h55_57 : Mixed 125388 125400 := mixed_join (b:=125399) h55_56 h56_57
private theorem h54_57 : Mixed 125387 125400 := mixed_join (b:=125388) h54_55 h55_57
private theorem h57_58 : Mixed 125400 125407 := g125399
private theorem h58_59 : Mixed 125407 125408 := r125407
private theorem h59_60 : Mixed 125408 125423 := g125407
private theorem h58_60 : Mixed 125407 125423 := mixed_join (b:=125408) h58_59 h59_60
private theorem h57_60 : Mixed 125400 125423 := mixed_join (b:=125407) h57_58 h58_60
private theorem h54_60 : Mixed 125387 125423 := mixed_join (b:=125400) h54_57 h57_60
private theorem h48_60 : Mixed 125353 125423 := mixed_join (b:=125387) h48_54 h54_60
private theorem h60_61 : Mixed 125423 125424 := r125423
private theorem h61_62 : Mixed 125424 125429 := g125423
private theorem h62_63 : Mixed 125429 125430 := r125429
private theorem h61_63 : Mixed 125424 125430 := mixed_join (b:=125429) h61_62 h62_63
private theorem h60_63 : Mixed 125423 125430 := mixed_join (b:=125424) h60_61 h61_63
private theorem h63_64 : Mixed 125430 125441 := g125429
private theorem h64_65 : Mixed 125441 125442 := r125441
private theorem h65_66 : Mixed 125442 125453 := g125441
private theorem h64_66 : Mixed 125441 125453 := mixed_join (b:=125442) h64_65 h65_66
private theorem h63_66 : Mixed 125430 125453 := mixed_join (b:=125441) h63_64 h64_66
private theorem h60_66 : Mixed 125423 125453 := mixed_join (b:=125430) h60_63 h63_66
private theorem h66_67 : Mixed 125453 125454 := r125453
private theorem h67_68 : Mixed 125454 125471 := g125453
private theorem h68_69 : Mixed 125471 125472 := r125471
private theorem h67_69 : Mixed 125454 125472 := mixed_join (b:=125471) h67_68 h68_69
private theorem h66_69 : Mixed 125453 125472 := mixed_join (b:=125454) h66_67 h67_69
private theorem h69_70 : Mixed 125472 125497 := g125471
private theorem h70_71 : Mixed 125497 125498 := r125497
private theorem h71_72 : Mixed 125498 125507 := g125497
private theorem h70_72 : Mixed 125497 125507 := mixed_join (b:=125498) h70_71 h71_72
private theorem h69_72 : Mixed 125472 125507 := mixed_join (b:=125497) h69_70 h70_72
private theorem h66_72 : Mixed 125453 125507 := mixed_join (b:=125472) h66_69 h69_72
private theorem h60_72 : Mixed 125423 125507 := mixed_join (b:=125453) h60_66 h66_72
private theorem h48_72 : Mixed 125353 125507 := mixed_join (b:=125423) h48_60 h60_72
private theorem h72_73 : Mixed 125507 125508 := r125507
private theorem h73_74 : Mixed 125508 125509 := g125507
private theorem h74_75 : Mixed 125509 125510 := r125509
private theorem h73_75 : Mixed 125508 125510 := mixed_join (b:=125509) h73_74 h74_75
private theorem h72_75 : Mixed 125507 125510 := mixed_join (b:=125508) h72_73 h73_75
private theorem h75_76 : Mixed 125510 125527 := g125509
private theorem h76_77 : Mixed 125527 125528 := r125527
private theorem h77_78 : Mixed 125528 125539 := g125527
private theorem h76_78 : Mixed 125527 125539 := mixed_join (b:=125528) h76_77 h77_78
private theorem h75_78 : Mixed 125510 125539 := mixed_join (b:=125527) h75_76 h76_78
private theorem h72_78 : Mixed 125507 125539 := mixed_join (b:=125510) h72_75 h75_78
private theorem h78_79 : Mixed 125539 125540 := r125539
private theorem h79_80 : Mixed 125540 125551 := g125539
private theorem h80_81 : Mixed 125551 125552 := r125551
private theorem h79_81 : Mixed 125540 125552 := mixed_join (b:=125551) h79_80 h80_81
private theorem h78_81 : Mixed 125539 125552 := mixed_join (b:=125540) h78_79 h79_81
private theorem h81_82 : Mixed 125552 125591 := g125551
private theorem h82_83 : Mixed 125591 125592 := r125591
private theorem h83_84 : Mixed 125592 125597 := g125591
private theorem h82_84 : Mixed 125591 125597 := mixed_join (b:=125592) h82_83 h83_84
private theorem h81_84 : Mixed 125552 125597 := mixed_join (b:=125591) h81_82 h82_84
private theorem h78_84 : Mixed 125539 125597 := mixed_join (b:=125552) h78_81 h81_84
private theorem h72_84 : Mixed 125507 125597 := mixed_join (b:=125539) h72_78 h78_84
private theorem h84_85 : Mixed 125597 125598 := r125597
private theorem h85_86 : Mixed 125598 125617 := g125597
private theorem h86_87 : Mixed 125617 125618 := r125617
private theorem h85_87 : Mixed 125598 125618 := mixed_join (b:=125617) h85_86 h86_87
private theorem h84_87 : Mixed 125597 125618 := mixed_join (b:=125598) h84_85 h85_87
private theorem h87_88 : Mixed 125618 125621 := g125617
private theorem h88_89 : Mixed 125621 125622 := r125621
private theorem h89_90 : Mixed 125622 125627 := g125621
private theorem h88_90 : Mixed 125621 125627 := mixed_join (b:=125622) h88_89 h89_90
private theorem h87_90 : Mixed 125618 125627 := mixed_join (b:=125621) h87_88 h88_90
private theorem h84_90 : Mixed 125597 125627 := mixed_join (b:=125618) h84_87 h87_90
private theorem h90_91 : Mixed 125627 125628 := r125627
private theorem h91_92 : Mixed 125628 125639 := g125627
private theorem h92_93 : Mixed 125639 125640 := r125639
private theorem h91_93 : Mixed 125628 125640 := mixed_join (b:=125639) h91_92 h92_93
private theorem h90_93 : Mixed 125627 125640 := mixed_join (b:=125628) h90_91 h91_93
private theorem h93_94 : Mixed 125640 125641 := g125639
private theorem h94_95 : Mixed 125641 125642 := r125641
private theorem h95_96 : Mixed 125642 125651 := g125641
private theorem h94_96 : Mixed 125641 125651 := mixed_join (b:=125642) h94_95 h95_96
private theorem h93_96 : Mixed 125640 125651 := mixed_join (b:=125641) h93_94 h94_96
private theorem h90_96 : Mixed 125627 125651 := mixed_join (b:=125640) h90_93 h93_96
private theorem h84_96 : Mixed 125597 125651 := mixed_join (b:=125627) h84_90 h90_96
private theorem h72_96 : Mixed 125507 125651 := mixed_join (b:=125597) h72_84 h84_96
private theorem h48_96 : Mixed 125353 125651 := mixed_join (b:=125507) h48_72 h72_96
private theorem h0_96 : Mixed 125101 125651 := mixed_join (b:=125353) h0_48 h48_96
public theorem rows : Mixed 125101 125651 := h0_96
end ButheNumeric.Rect.RectGroup247
