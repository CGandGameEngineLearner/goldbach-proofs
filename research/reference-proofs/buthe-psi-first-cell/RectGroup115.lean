module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup115
private theorem s53269x0_1 : Sum (candidate 53269) 1 179 345 := checked (by decide +kernel)
private theorem p53269x0_1 : Sum (page 53269) 0 32 17285 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53269x1_2 : Sum (page 53269) 32 32 (-13932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53269x0_2 : Sum (page 53269) 0 64 3353 := join (a:=0) (n:=32) (m:=32) (z:=17285) (w:=(-13932)) p53269x0_1 p53269x1_2
private theorem p53269x2_3 : Sum (page 53269) 64 32 (-17783) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53269x3_4 : Sum (page 53269) 96 6 13907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53269x2_4 : Sum (page 53269) 64 38 (-3876) := join (a:=64) (n:=32) (m:=6) (z:=(-17783)) (w:=13907) p53269x2_3 p53269x3_4
private theorem p53269x0_4 : Sum (page 53269) 0 102 (-523) := join (a:=0) (n:=64) (m:=38) (z:=3353) (w:=(-3876)) p53269x0_2 p53269x2_4
private theorem r53269 : Mixed 53269 53270 := rect_one (certify (K:=179) (blocks:=102) (s:=345) (t:=(-523)) (by decide +kernel) s53269x0_1 p53269x0_4 (by decide +kernel))
private theorem g53269 : Mixed 53270 53279 := from_sparse (skip_interval (n:=9) (w:=0x2018103202058203602) (by decide +kernel))
private theorem s53279x0_1 : Sum (candidate 53279) 1 179 344 := checked (by decide +kernel)
private theorem p53279x0_1 : Sum (page 53279) 0 32 17272 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53279x1_2 : Sum (page 53279) 32 32 (-13954) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53279x0_2 : Sum (page 53279) 0 64 3318 := join (a:=0) (n:=32) (m:=32) (z:=17272) (w:=(-13954)) p53279x0_1 p53279x1_2
private theorem p53279x2_3 : Sum (page 53279) 64 32 (-17756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53279x3_4 : Sum (page 53279) 96 6 13916 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53279x2_4 : Sum (page 53279) 64 38 (-3840) := join (a:=64) (n:=32) (m:=6) (z:=(-17756)) (w:=13916) p53279x2_3 p53279x3_4
private theorem p53279x0_4 : Sum (page 53279) 0 102 (-522) := join (a:=0) (n:=64) (m:=38) (z:=3318) (w:=(-3840)) p53279x0_2 p53279x2_4
private theorem r53279 : Mixed 53279 53280 := rect_one (certify (K:=179) (blocks:=102) (s:=344) (t:=(-522)) (by decide +kernel) s53279x0_1 p53279x0_4 (by decide +kernel))
private theorem g53279 : Mixed 53280 53281 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s53281x0_1 : Sum (candidate 53281) 1 179 353 := checked (by decide +kernel)
private theorem p53281x0_1 : Sum (page 53281) 0 32 17291 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53281x1_2 : Sum (page 53281) 32 32 (-13959) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53281x0_2 : Sum (page 53281) 0 64 3332 := join (a:=0) (n:=32) (m:=32) (z:=17291) (w:=(-13959)) p53281x0_1 p53281x1_2
private theorem p53281x2_3 : Sum (page 53281) 64 32 (-17777) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53281x3_4 : Sum (page 53281) 96 6 13914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53281x2_4 : Sum (page 53281) 64 38 (-3863) := join (a:=64) (n:=32) (m:=6) (z:=(-17777)) (w:=13914) p53281x2_3 p53281x3_4
private theorem p53281x0_4 : Sum (page 53281) 0 102 (-531) := join (a:=0) (n:=64) (m:=38) (z:=3332) (w:=(-3863)) p53281x0_2 p53281x2_4
private theorem r53281 : Mixed 53281 53282 := rect_one (certify (K:=179) (blocks:=102) (s:=353) (t:=(-531)) (by decide +kernel) s53281x0_1 p53281x0_4 (by decide +kernel))
private theorem g53281 : Mixed 53282 53299 := from_sparse (skip_interval (n:=17) (w:=0x26f8400602448100e02048201a02028100602) (by decide +kernel))
private theorem s53299x0_1 : Sum (candidate 53299) 1 179 330 := checked (by decide +kernel)
private theorem p53299x0_1 : Sum (page 53299) 0 32 17259 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53299x1_2 : Sum (page 53299) 32 32 (-13932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53299x0_2 : Sum (page 53299) 0 64 3327 := join (a:=0) (n:=32) (m:=32) (z:=17259) (w:=(-13932)) p53299x0_1 p53299x1_2
private theorem p53299x2_3 : Sum (page 53299) 64 32 (-17743) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53299x3_4 : Sum (page 53299) 96 6 13908 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53299x2_4 : Sum (page 53299) 64 38 (-3835) := join (a:=64) (n:=32) (m:=6) (z:=(-17743)) (w:=13908) p53299x2_3 p53299x3_4
private theorem p53299x0_4 : Sum (page 53299) 0 102 (-508) := join (a:=0) (n:=64) (m:=38) (z:=3327) (w:=(-3835)) p53299x0_2 p53299x2_4
private theorem r53299 : Mixed 53299 53300 := rect_one (certify (K:=179) (blocks:=102) (s:=330) (t:=(-508)) (by decide +kernel) s53299x0_1 p53299x0_4 (by decide +kernel))
private theorem g53299 : Mixed 53300 53309 := from_sparse (skip_interval (n:=9) (w:=0x4048080a084b8080604) (by decide +kernel))
private theorem s53309x0_1 : Sum (candidate 53309) 1 179 342 := checked (by decide +kernel)
private theorem p53309x0_1 : Sum (page 53309) 0 32 17271 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53309x1_2 : Sum (page 53309) 32 32 (-13926) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53309x0_2 : Sum (page 53309) 0 64 3345 := join (a:=0) (n:=32) (m:=32) (z:=17271) (w:=(-13926)) p53309x0_1 p53309x1_2
private theorem p53309x2_3 : Sum (page 53309) 64 32 (-17760) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53309x3_4 : Sum (page 53309) 96 6 13895 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53309x2_4 : Sum (page 53309) 64 38 (-3865) := join (a:=64) (n:=32) (m:=6) (z:=(-17760)) (w:=13895) p53309x2_3 p53309x3_4
private theorem p53309x0_4 : Sum (page 53309) 0 102 (-520) := join (a:=0) (n:=64) (m:=38) (z:=3345) (w:=(-3865)) p53309x0_2 p53309x2_4
private theorem r53309 : Mixed 53309 53310 := rect_one (certify (K:=179) (blocks:=102) (s:=342) (t:=(-520)) (by decide +kernel) s53309x0_1 p53309x0_4 (by decide +kernel))
private theorem g53309 : Mixed 53310 53323 := from_sparse (skip_interval (n:=13) (w:=0x2238200602058100a0201900b202) (by decide +kernel))
private theorem s53323x0_1 : Sum (candidate 53323) 1 179 259 := checked (by decide +kernel)
private theorem p53323x0_1 : Sum (page 53323) 0 32 17278 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53323x1_2 : Sum (page 53323) 32 32 (-13906) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53323x0_2 : Sum (page 53323) 0 64 3372 := join (a:=0) (n:=32) (m:=32) (z:=17278) (w:=(-13906)) p53323x0_1 p53323x1_2
private theorem p53323x2_3 : Sum (page 53323) 64 32 (-17700) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53323x3_4 : Sum (page 53323) 96 6 13891 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53323x2_4 : Sum (page 53323) 64 38 (-3809) := join (a:=64) (n:=32) (m:=6) (z:=(-17700)) (w:=13891) p53323x2_3 p53323x3_4
private theorem p53323x0_4 : Sum (page 53323) 0 102 (-437) := join (a:=0) (n:=64) (m:=38) (z:=3372) (w:=(-3809)) p53323x0_2 p53323x2_4
private theorem r53323 : Mixed 53323 53324 := rect_one (certify (K:=179) (blocks:=102) (s:=259) (t:=(-437)) (by decide +kernel) s53323x0_1 p53323x0_4 (by decide +kernel))
private theorem g53323 : Mixed 53324 53327 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s53327x0_1 : Sum (candidate 53327) 1 179 273 := checked (by decide +kernel)
private theorem p53327x0_1 : Sum (page 53327) 0 32 17186 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53327x1_2 : Sum (page 53327) 32 32 (-13874) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53327x0_2 : Sum (page 53327) 0 64 3312 := join (a:=0) (n:=32) (m:=32) (z:=17186) (w:=(-13874)) p53327x0_1 p53327x1_2
private theorem p53327x2_3 : Sum (page 53327) 64 32 (-17652) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53327x3_4 : Sum (page 53327) 96 6 13889 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53327x2_4 : Sum (page 53327) 64 38 (-3763) := join (a:=64) (n:=32) (m:=6) (z:=(-17652)) (w:=13889) p53327x2_3 p53327x3_4
private theorem p53327x0_4 : Sum (page 53327) 0 102 (-451) := join (a:=0) (n:=64) (m:=38) (z:=3312) (w:=(-3763)) p53327x0_2 p53327x2_4
private theorem r53327 : Mixed 53327 53328 := rect_one (certify (K:=179) (blocks:=102) (s:=273) (t:=(-451)) (by decide +kernel) s53327x0_1 p53327x0_4 (by decide +kernel))
private theorem g53327 : Mixed 53328 53353 := from_sparse (skip_interval (n:=25) (w:=0x80f8080604038080a20048085204058080608028080e04018082210) (by decide +kernel))
private theorem s53353x0_1 : Sum (candidate 53353) 1 179 286 := checked (by decide +kernel)
private theorem p53353x0_1 : Sum (page 53353) 0 32 17254 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53353x1_2 : Sum (page 53353) 32 32 (-13876) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53353x0_2 : Sum (page 53353) 0 64 3378 := join (a:=0) (n:=32) (m:=32) (z:=17254) (w:=(-13876)) p53353x0_1 p53353x1_2
private theorem p53353x2_3 : Sum (page 53353) 64 32 (-17715) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53353x3_4 : Sum (page 53353) 96 6 13873 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53353x2_4 : Sum (page 53353) 64 38 (-3842) := join (a:=64) (n:=32) (m:=6) (z:=(-17715)) (w:=13873) p53353x2_3 p53353x3_4
private theorem p53353x0_4 : Sum (page 53353) 0 102 (-464) := join (a:=0) (n:=64) (m:=38) (z:=3378) (w:=(-3842)) p53353x0_2 p53353x2_4
private theorem r53353 : Mixed 53353 53354 := rect_one (certify (K:=179) (blocks:=102) (s:=286) (t:=(-464)) (by decide +kernel) s53353x0_1 p53353x0_4 (by decide +kernel))
private theorem g53353 : Mixed 53354 53359 := from_sparse (skip_interval (n:=5) (w:=0x2728100602) (by decide +kernel))
private theorem s53359x0_1 : Sum (candidate 53359) 1 179 276 := checked (by decide +kernel)
private theorem p53359x0_1 : Sum (page 53359) 0 32 17281 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53359x1_2 : Sum (page 53359) 32 32 (-13896) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53359x0_2 : Sum (page 53359) 0 64 3385 := join (a:=0) (n:=32) (m:=32) (z:=17281) (w:=(-13896)) p53359x0_1 p53359x1_2
private theorem p53359x2_3 : Sum (page 53359) 64 32 (-17720) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53359x3_4 : Sum (page 53359) 96 6 13881 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53359x2_4 : Sum (page 53359) 64 38 (-3839) := join (a:=64) (n:=32) (m:=6) (z:=(-17720)) (w:=13881) p53359x2_3 p53359x3_4
private theorem p53359x0_4 : Sum (page 53359) 0 102 (-454) := join (a:=0) (n:=64) (m:=38) (z:=3385) (w:=(-3839)) p53359x0_2 p53359x2_4
private theorem r53359 : Mixed 53359 53360 := rect_one (certify (K:=179) (blocks:=102) (s:=276) (t:=(-454)) (by decide +kernel) s53359x0_1 p53359x0_4 (by decide +kernel))
private theorem g53359 : Mixed 53360 53377 := from_sparse (skip_interval (n:=17) (w:=0x803e808060409808a608018080a04088081210) (by decide +kernel))
private theorem s53377x0_1 : Sum (candidate 53377) 1 179 296 := checked (by decide +kernel)
private theorem p53377x0_1 : Sum (page 53377) 0 32 17262 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53377x1_2 : Sum (page 53377) 32 32 (-13911) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53377x0_2 : Sum (page 53377) 0 64 3351 := join (a:=0) (n:=32) (m:=32) (z:=17262) (w:=(-13911)) p53377x0_1 p53377x1_2
private theorem p53377x2_3 : Sum (page 53377) 64 32 (-17682) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53377x3_4 : Sum (page 53377) 96 6 13857 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53377x2_4 : Sum (page 53377) 64 38 (-3825) := join (a:=64) (n:=32) (m:=6) (z:=(-17682)) (w:=13857) p53377x2_3 p53377x3_4
private theorem p53377x0_4 : Sum (page 53377) 0 102 (-474) := join (a:=0) (n:=64) (m:=38) (z:=3351) (w:=(-3825)) p53377x0_2 p53377x2_4
private theorem r53377 : Mixed 53377 53378 := rect_one (certify (K:=179) (blocks:=102) (s:=296) (t:=(-474)) (by decide +kernel) s53377x0_1 p53377x0_4 (by decide +kernel))
private theorem g53377 : Mixed 53378 53381 := from_sparse (skip_interval (n:=3) (w:=0x10a202) (by decide +kernel))
private theorem s53381x0_1 : Sum (candidate 53381) 1 179 330 := checked (by decide +kernel)
private theorem p53381x0_1 : Sum (page 53381) 0 32 17233 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53381x1_2 : Sum (page 53381) 32 32 (-13908) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53381x0_2 : Sum (page 53381) 0 64 3325 := join (a:=0) (n:=32) (m:=32) (z:=17233) (w:=(-13908)) p53381x0_1 p53381x1_2
private theorem p53381x2_3 : Sum (page 53381) 64 32 (-17688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53381x3_4 : Sum (page 53381) 96 6 13855 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53381x2_4 : Sum (page 53381) 64 38 (-3833) := join (a:=64) (n:=32) (m:=6) (z:=(-17688)) (w:=13855) p53381x2_3 p53381x3_4
private theorem p53381x0_4 : Sum (page 53381) 0 102 (-508) := join (a:=0) (n:=64) (m:=38) (z:=3325) (w:=(-3833)) p53381x0_2 p53381x2_4
private theorem r53381 : Mixed 53381 53382 := rect_one (certify (K:=179) (blocks:=102) (s:=330) (t:=(-508)) (by decide +kernel) s53381x0_1 p53381x0_4 (by decide +kernel))
private theorem g53381 : Mixed 53382 53401 := from_sparse (skip_interval (n:=19) (w:=0x208602048100a02358400602038118a02018201602) (by decide +kernel))
private theorem s53401x0_1 : Sum (candidate 53401) 1 179 388 := checked (by decide +kernel)
private theorem p53401x0_1 : Sum (page 53401) 0 32 17219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53401x1_2 : Sum (page 53401) 32 32 (-13889) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53401x0_2 : Sum (page 53401) 0 64 3330 := join (a:=0) (n:=32) (m:=32) (z:=17219) (w:=(-13889)) p53401x0_1 p53401x1_2
private theorem p53401x2_3 : Sum (page 53401) 64 32 (-17722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53401x3_4 : Sum (page 53401) 96 6 13826 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53401x2_4 : Sum (page 53401) 64 38 (-3896) := join (a:=64) (n:=32) (m:=6) (z:=(-17722)) (w:=13826) p53401x2_3 p53401x3_4
private theorem p53401x0_4 : Sum (page 53401) 0 102 (-566) := join (a:=0) (n:=64) (m:=38) (z:=3330) (w:=(-3896)) p53401x0_2 p53401x2_4
private theorem r53401 : Mixed 53401 53402 := rect_one (certify (K:=179) (blocks:=102) (s:=388) (t:=(-566)) (by decide +kernel) s53401x0_1 p53401x0_4 (by decide +kernel))
private theorem g53401 : Mixed 53402 53407 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s53407x0_1 : Sum (candidate 53407) 1 179 430 := checked (by decide +kernel)
private theorem p53407x0_1 : Sum (page 53407) 0 32 17195 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53407x1_2 : Sum (page 53407) 32 32 (-13885) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53407x0_2 : Sum (page 53407) 0 64 3310 := join (a:=0) (n:=32) (m:=32) (z:=17195) (w:=(-13885)) p53407x0_1 p53407x1_2
private theorem p53407x2_3 : Sum (page 53407) 64 32 (-17742) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53407x3_4 : Sum (page 53407) 96 6 13824 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53407x2_4 : Sum (page 53407) 64 38 (-3918) := join (a:=64) (n:=32) (m:=6) (z:=(-17742)) (w:=13824) p53407x2_3 p53407x3_4
private theorem p53407x0_4 : Sum (page 53407) 0 102 (-608) := join (a:=0) (n:=64) (m:=38) (z:=3310) (w:=(-3918)) p53407x0_2 p53407x2_4
private theorem r53407 : Mixed 53407 53408 := rect_one (certify (K:=179) (blocks:=102) (s:=430) (t:=(-608)) (by decide +kernel) s53407x0_1 p53407x0_4 (by decide +kernel))
private theorem g53407 : Mixed 53408 53411 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s53411x0_1 : Sum (candidate 53411) 1 179 440 := checked (by decide +kernel)
private theorem p53411x0_1 : Sum (page 53411) 0 32 17209 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53411x1_2 : Sum (page 53411) 32 32 (-13901) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53411x0_2 : Sum (page 53411) 0 64 3308 := join (a:=0) (n:=32) (m:=32) (z:=17209) (w:=(-13901)) p53411x0_1 p53411x1_2
private theorem p53411x2_3 : Sum (page 53411) 64 32 (-17755) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53411x3_4 : Sum (page 53411) 96 6 13829 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53411x2_4 : Sum (page 53411) 64 38 (-3926) := join (a:=64) (n:=32) (m:=6) (z:=(-17755)) (w:=13829) p53411x2_3 p53411x3_4
private theorem p53411x0_4 : Sum (page 53411) 0 102 (-618) := join (a:=0) (n:=64) (m:=38) (z:=3308) (w:=(-3926)) p53411x0_2 p53411x2_4
private theorem r53411 : Mixed 53411 53412 := rect_one (certify (K:=179) (blocks:=102) (s:=440) (t:=(-618)) (by decide +kernel) s53411x0_1 p53411x0_4 (by decide +kernel))
private theorem g53411 : Mixed 53412 53419 := from_sparse (skip_interval (n:=7) (w:=0x80e08048083e04) (by decide +kernel))
private theorem s53419x0_1 : Sum (candidate 53419) 1 179 369 := checked (by decide +kernel)
private theorem p53419x0_1 : Sum (page 53419) 0 32 17261 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53419x1_2 : Sum (page 53419) 32 32 (-13921) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53419x0_2 : Sum (page 53419) 0 64 3340 := join (a:=0) (n:=32) (m:=32) (z:=17261) (w:=(-13921)) p53419x0_1 p53419x1_2
private theorem p53419x2_3 : Sum (page 53419) 64 32 (-17722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53419x3_4 : Sum (page 53419) 96 6 13835 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53419x2_4 : Sum (page 53419) 64 38 (-3887) := join (a:=64) (n:=32) (m:=6) (z:=(-17722)) (w:=13835) p53419x2_3 p53419x3_4
private theorem p53419x0_4 : Sum (page 53419) 0 102 (-547) := join (a:=0) (n:=64) (m:=38) (z:=3340) (w:=(-3887)) p53419x0_2 p53419x2_4
private theorem r53419 : Mixed 53419 53420 := rect_one (certify (K:=179) (blocks:=102) (s:=369) (t:=(-547)) (by decide +kernel) s53419x0_1 p53419x0_4 (by decide +kernel))
private theorem g53419 : Mixed 53420 53437 := from_sparse (skip_interval (n:=17) (w:=0x402808360803808ca04018083210148080604) (by decide +kernel))
private theorem s53437x0_1 : Sum (candidate 53437) 1 179 371 := checked (by decide +kernel)
private theorem p53437x0_1 : Sum (page 53437) 0 32 17218 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53437x1_2 : Sum (page 53437) 32 32 (-13842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53437x0_2 : Sum (page 53437) 0 64 3376 := join (a:=0) (n:=32) (m:=32) (z:=17218) (w:=(-13842)) p53437x0_1 p53437x1_2
private theorem p53437x2_3 : Sum (page 53437) 64 32 (-17755) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53437x3_4 : Sum (page 53437) 96 6 13830 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53437x2_4 : Sum (page 53437) 64 38 (-3925) := join (a:=64) (n:=32) (m:=6) (z:=(-17755)) (w:=13830) p53437x2_3 p53437x3_4
private theorem p53437x0_4 : Sum (page 53437) 0 102 (-549) := join (a:=0) (n:=64) (m:=38) (z:=3376) (w:=(-3925)) p53437x0_2 p53437x2_4
private theorem r53437 : Mixed 53437 53438 := rect_one (certify (K:=179) (blocks:=102) (s:=371) (t:=(-549)) (by decide +kernel) s53437x0_1 p53437x0_4 (by decide +kernel))
private theorem g53437 : Mixed 53438 53441 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s53441x0_1 : Sum (candidate 53441) 1 179 357 := checked (by decide +kernel)
private theorem p53441x0_1 : Sum (page 53441) 0 32 17235 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53441x1_2 : Sum (page 53441) 32 32 (-13849) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53441x0_2 : Sum (page 53441) 0 64 3386 := join (a:=0) (n:=32) (m:=32) (z:=17235) (w:=(-13849)) p53441x0_1 p53441x1_2
private theorem p53441x2_3 : Sum (page 53441) 64 32 (-17756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53441x3_4 : Sum (page 53441) 96 6 13835 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53441x2_4 : Sum (page 53441) 64 38 (-3921) := join (a:=64) (n:=32) (m:=6) (z:=(-17756)) (w:=13835) p53441x2_3 p53441x3_4
private theorem p53441x0_4 : Sum (page 53441) 0 102 (-535) := join (a:=0) (n:=64) (m:=38) (z:=3386) (w:=(-3921)) p53441x0_2 p53441x2_4
private theorem r53441 : Mixed 53441 53442 := rect_one (certify (K:=179) (blocks:=102) (s:=357) (t:=(-535)) (by decide +kernel) s53441x0_1 p53441x0_4 (by decide +kernel))
private theorem g53441 : Mixed 53442 53453 := from_sparse (skip_interval (n:=11) (w:=0x101202058202602018101a02) (by decide +kernel))
private theorem s53453x0_1 : Sum (candidate 53453) 1 179 390 := checked (by decide +kernel)
private theorem p53453x0_1 : Sum (page 53453) 0 32 17234 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53453x1_2 : Sum (page 53453) 32 32 (-13883) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53453x0_2 : Sum (page 53453) 0 64 3351 := join (a:=0) (n:=32) (m:=32) (z:=17234) (w:=(-13883)) p53453x0_1 p53453x1_2
private theorem p53453x2_3 : Sum (page 53453) 64 32 (-17752) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53453x3_4 : Sum (page 53453) 96 6 13833 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53453x2_4 : Sum (page 53453) 64 38 (-3919) := join (a:=64) (n:=32) (m:=6) (z:=(-17752)) (w:=13833) p53453x2_3 p53453x3_4
private theorem p53453x0_4 : Sum (page 53453) 0 102 (-568) := join (a:=0) (n:=64) (m:=38) (z:=3351) (w:=(-3919)) p53453x0_2 p53453x2_4
private theorem r53453 : Mixed 53453 53454 := rect_one (certify (K:=179) (blocks:=102) (s:=390) (t:=(-568)) (by decide +kernel) s53453x0_1 p53453x0_4 (by decide +kernel))
private theorem g53453 : Mixed 53454 53479 := from_sparse (skip_interval (n:=25) (w:=0x21a810060203880160204810fe02028200602608106202018400a02) (by decide +kernel))
private theorem s53479x0_1 : Sum (candidate 53479) 1 179 399 := checked (by decide +kernel)
private theorem p53479x0_1 : Sum (page 53479) 0 32 17215 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53479x1_2 : Sum (page 53479) 32 32 (-13866) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53479x0_2 : Sum (page 53479) 0 64 3349 := join (a:=0) (n:=32) (m:=32) (z:=17215) (w:=(-13866)) p53479x0_1 p53479x1_2
private theorem p53479x2_3 : Sum (page 53479) 64 32 (-17743) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53479x3_4 : Sum (page 53479) 96 6 13817 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53479x2_4 : Sum (page 53479) 64 38 (-3926) := join (a:=64) (n:=32) (m:=6) (z:=(-17743)) (w:=13817) p53479x2_3 p53479x3_4
private theorem p53479x0_4 : Sum (page 53479) 0 102 (-577) := join (a:=0) (n:=64) (m:=38) (z:=3349) (w:=(-3926)) p53479x0_2 p53479x2_4
private theorem r53479 : Mixed 53479 53480 := rect_one (certify (K:=179) (blocks:=102) (s:=399) (t:=(-577)) (by decide +kernel) s53479x0_1 p53479x0_4 (by decide +kernel))
private theorem g53479 : Mixed 53480 53503 := from_sparse (skip_interval (n:=23) (w:=0x80e04018087a080280806044a808b2100d8080a04278080608) (by decide +kernel))
private theorem s53503x0_1 : Sum (candidate 53503) 1 178 361 := checked (by decide +kernel)
private theorem p53503x0_1 : Sum (page 53503) 0 32 17202 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53503x1_2 : Sum (page 53503) 32 32 (-13864) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53503x0_2 : Sum (page 53503) 0 64 3338 := join (a:=0) (n:=32) (m:=32) (z:=17202) (w:=(-13864)) p53503x0_1 p53503x1_2
private theorem p53503x2_3 : Sum (page 53503) 64 32 (-17683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53503x3_4 : Sum (page 53503) 96 6 13807 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53503x2_4 : Sum (page 53503) 64 38 (-3876) := join (a:=64) (n:=32) (m:=6) (z:=(-17683)) (w:=13807) p53503x2_3 p53503x3_4
private theorem p53503x0_4 : Sum (page 53503) 0 102 (-538) := join (a:=0) (n:=64) (m:=38) (z:=3338) (w:=(-3876)) p53503x0_2 p53503x2_4
private theorem r53503 : Mixed 53503 53504 := rect_one (certify (K:=178) (blocks:=102) (s:=361) (t:=(-538)) (by decide +kernel) s53503x0_1 p53503x0_4 (by decide +kernel))
private theorem g53503 : Mixed 53504 53507 := from_sparse (skip_interval (n:=3) (w:=0x812d1) (by decide +kernel))
private theorem s53507x0_1 : Sum (candidate 53507) 1 178 384 := checked (by decide +kernel)
private theorem p53507x0_1 : Sum (page 53507) 0 32 17239 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53507x1_2 : Sum (page 53507) 32 32 (-13928) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53507x0_2 : Sum (page 53507) 0 64 3311 := join (a:=0) (n:=32) (m:=32) (z:=17239) (w:=(-13928)) p53507x0_1 p53507x1_2
private theorem p53507x2_3 : Sum (page 53507) 64 32 (-17673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53507x3_4 : Sum (page 53507) 96 6 13801 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53507x2_4 : Sum (page 53507) 64 38 (-3872) := join (a:=64) (n:=32) (m:=6) (z:=(-17673)) (w:=13801) p53507x2_3 p53507x3_4
private theorem p53507x0_4 : Sum (page 53507) 0 102 (-561) := join (a:=0) (n:=64) (m:=38) (z:=3311) (w:=(-3872)) p53507x0_2 p53507x2_4
private theorem r53507 : Mixed 53507 53508 := rect_one (certify (K:=178) (blocks:=102) (s:=384) (t:=(-561)) (by decide +kernel) s53507x0_1 p53507x0_4 (by decide +kernel))
private theorem g53507 : Mixed 53508 53527 := from_sparse (skip_interval (n:=19) (w:=0x83204048081a10368080604028087608018089204) (by decide +kernel))
private theorem s53527x0_1 : Sum (candidate 53527) 1 178 350 := checked (by decide +kernel)
private theorem p53527x0_1 : Sum (page 53527) 0 32 17182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53527x1_2 : Sum (page 53527) 32 32 (-13870) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53527x0_2 : Sum (page 53527) 0 64 3312 := join (a:=0) (n:=32) (m:=32) (z:=17182) (w:=(-13870)) p53527x0_1 p53527x1_2
private theorem p53527x2_3 : Sum (page 53527) 64 32 (-17661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53527x3_4 : Sum (page 53527) 96 6 13822 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53527x2_4 : Sum (page 53527) 64 38 (-3839) := join (a:=64) (n:=32) (m:=6) (z:=(-17661)) (w:=13822) p53527x2_3 p53527x3_4
private theorem p53527x0_4 : Sum (page 53527) 0 102 (-527) := join (a:=0) (n:=64) (m:=38) (z:=3312) (w:=(-3839)) p53527x0_2 p53527x2_4
private theorem r53527 : Mixed 53527 53528 := rect_one (certify (K:=178) (blocks:=102) (s:=350) (t:=(-527)) (by decide +kernel) s53527x0_1 p53527x0_4 (by decide +kernel))
private theorem g53527 : Mixed 53528 53549 := from_sparse (skip_interval (n:=21) (w:=0x4018080a0803808a204128081620018082204638080608) (by decide +kernel))
private theorem s53549x0_1 : Sum (candidate 53549) 1 178 279 := checked (by decide +kernel)
private theorem p53549x0_1 : Sum (page 53549) 0 32 17212 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53549x1_2 : Sum (page 53549) 32 32 (-13842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53549x0_2 : Sum (page 53549) 0 64 3370 := join (a:=0) (n:=32) (m:=32) (z:=17212) (w:=(-13842)) p53549x0_1 p53549x1_2
private theorem p53549x2_3 : Sum (page 53549) 64 32 (-17646) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53549x3_4 : Sum (page 53549) 96 6 13820 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53549x2_4 : Sum (page 53549) 64 38 (-3826) := join (a:=64) (n:=32) (m:=6) (z:=(-17646)) (w:=13820) p53549x2_3 p53549x3_4
private theorem p53549x0_4 : Sum (page 53549) 0 102 (-456) := join (a:=0) (n:=64) (m:=38) (z:=3370) (w:=(-3826)) p53549x0_2 p53549x2_4
private theorem r53549 : Mixed 53549 53550 := rect_one (certify (K:=178) (blocks:=102) (s:=279) (t:=(-456)) (by decide +kernel) s53549x0_1 p53549x0_4 (by decide +kernel))
private theorem g53549 : Mixed 53550 53551 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s53551x0_1 : Sum (candidate 53551) 1 178 282 := checked (by decide +kernel)
private theorem p53551x0_1 : Sum (page 53551) 0 32 17194 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53551x1_2 : Sum (page 53551) 32 32 (-13843) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53551x0_2 : Sum (page 53551) 0 64 3351 := join (a:=0) (n:=32) (m:=32) (z:=17194) (w:=(-13843)) p53551x0_1 p53551x1_2
private theorem p53551x2_3 : Sum (page 53551) 64 32 (-17627) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53551x3_4 : Sum (page 53551) 96 6 13817 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53551x2_4 : Sum (page 53551) 64 38 (-3810) := join (a:=64) (n:=32) (m:=6) (z:=(-17627)) (w:=13817) p53551x2_3 p53551x3_4
private theorem p53551x0_4 : Sum (page 53551) 0 102 (-459) := join (a:=0) (n:=64) (m:=38) (z:=3351) (w:=(-3810)) p53551x0_2 p53551x2_4
private theorem r53551 : Mixed 53551 53552 := rect_one (certify (K:=178) (blocks:=102) (s:=282) (t:=(-459)) (by decide +kernel) s53551x0_1 p53551x0_4 (by decide +kernel))
private theorem g53551 : Mixed 53552 53569 := from_sparse (skip_interval (n:=17) (w:=0x400880806040e8082608048086204028080610) (by decide +kernel))
private theorem s53569x0_1 : Sum (candidate 53569) 1 178 285 := checked (by decide +kernel)
private theorem p53569x0_1 : Sum (page 53569) 0 32 17173 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53569x1_2 : Sum (page 53569) 32 32 (-13869) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53569x0_2 : Sum (page 53569) 0 64 3304 := join (a:=0) (n:=32) (m:=32) (z:=17173) (w:=(-13869)) p53569x0_1 p53569x1_2
private theorem p53569x2_3 : Sum (page 53569) 64 32 (-17603) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53569x3_4 : Sum (page 53569) 96 6 13837 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53569x2_4 : Sum (page 53569) 64 38 (-3766) := join (a:=64) (n:=32) (m:=6) (z:=(-17603)) (w:=13837) p53569x2_3 p53569x3_4
private theorem p53569x0_4 : Sum (page 53569) 0 102 (-462) := join (a:=0) (n:=64) (m:=38) (z:=3304) (w:=(-3766)) p53569x0_2 p53569x2_4
private theorem r53569 : Mixed 53569 53570 := rect_one (certify (K:=178) (blocks:=102) (s:=285) (t:=(-462)) (by decide +kernel) s53569x0_1 p53569x0_4 (by decide +kernel))
private theorem g53569 : Mixed 53570 53591 := from_sparse (skip_interval (n:=21) (w:=0x2018105202028400602058110602048203202548100602) (by decide +kernel))
private theorem s53591x0_1 : Sum (candidate 53591) 1 178 275 := checked (by decide +kernel)
private theorem p53591x0_1 : Sum (page 53591) 0 32 17185 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53591x1_2 : Sum (page 53591) 32 32 (-13853) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53591x0_2 : Sum (page 53591) 0 64 3332 := join (a:=0) (n:=32) (m:=32) (z:=17185) (w:=(-13853)) p53591x0_1 p53591x1_2
private theorem p53591x2_3 : Sum (page 53591) 64 32 (-17610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53591x3_4 : Sum (page 53591) 96 6 13826 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53591x2_4 : Sum (page 53591) 64 38 (-3784) := join (a:=64) (n:=32) (m:=6) (z:=(-17610)) (w:=13826) p53591x2_3 p53591x3_4
private theorem p53591x0_4 : Sum (page 53591) 0 102 (-452) := join (a:=0) (n:=64) (m:=38) (z:=3332) (w:=(-3784)) p53591x0_2 p53591x2_4
private theorem r53591 : Mixed 53591 53592 := rect_one (certify (K:=178) (blocks:=102) (s:=275) (t:=(-452)) (by decide +kernel) s53591x0_1 p53591x0_4 (by decide +kernel))
private theorem g53591 : Mixed 53592 53593 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s53593x0_1 : Sum (candidate 53593) 1 178 279 := checked (by decide +kernel)
private theorem p53593x0_1 : Sum (page 53593) 0 32 17177 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53593x1_2 : Sum (page 53593) 32 32 (-13834) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53593x0_2 : Sum (page 53593) 0 64 3343 := join (a:=0) (n:=32) (m:=32) (z:=17177) (w:=(-13834)) p53593x0_1 p53593x1_2
private theorem p53593x2_3 : Sum (page 53593) 64 32 (-17628) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53593x3_4 : Sum (page 53593) 96 6 13829 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53593x2_4 : Sum (page 53593) 64 38 (-3799) := join (a:=64) (n:=32) (m:=6) (z:=(-17628)) (w:=13829) p53593x2_3 p53593x3_4
private theorem p53593x0_4 : Sum (page 53593) 0 102 (-456) := join (a:=0) (n:=64) (m:=38) (z:=3343) (w:=(-3799)) p53593x0_2 p53593x2_4
private theorem r53593 : Mixed 53593 53594 := rect_one (certify (K:=178) (blocks:=102) (s:=279) (t:=(-456)) (by decide +kernel) s53593x0_1 p53593x0_4 (by decide +kernel))
private theorem g53593 : Mixed 53594 53597 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s53597x0_1 : Sum (candidate 53597) 1 178 249 := checked (by decide +kernel)
private theorem p53597x0_1 : Sum (page 53597) 0 32 17154 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53597x1_2 : Sum (page 53597) 32 32 (-13780) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53597x0_2 : Sum (page 53597) 0 64 3374 := join (a:=0) (n:=32) (m:=32) (z:=17154) (w:=(-13780)) p53597x0_1 p53597x1_2
private theorem p53597x2_3 : Sum (page 53597) 64 32 (-17631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53597x3_4 : Sum (page 53597) 96 6 13831 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53597x2_4 : Sum (page 53597) 64 38 (-3800) := join (a:=64) (n:=32) (m:=6) (z:=(-17631)) (w:=13831) p53597x2_3 p53597x3_4
private theorem p53597x0_4 : Sum (page 53597) 0 102 (-426) := join (a:=0) (n:=64) (m:=38) (z:=3374) (w:=(-3800)) p53597x0_2 p53597x2_4
private theorem r53597 : Mixed 53597 53598 := rect_one (certify (K:=178) (blocks:=102) (s:=249) (t:=(-426)) (by decide +kernel) s53597x0_1 p53597x0_4 (by decide +kernel))
private theorem g53597 : Mixed 53598 53609 := from_sparse (skip_interval (n:=11) (w:=0x20060202810f202018800e02) (by decide +kernel))
private theorem s53609x0_1 : Sum (candidate 53609) 1 178 277 := checked (by decide +kernel)
private theorem p53609x0_1 : Sum (page 53609) 0 32 17195 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53609x1_2 : Sum (page 53609) 32 32 (-13808) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53609x0_2 : Sum (page 53609) 0 64 3387 := join (a:=0) (n:=32) (m:=32) (z:=17195) (w:=(-13808)) p53609x0_1 p53609x1_2
private theorem p53609x2_3 : Sum (page 53609) 64 32 (-17661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53609x3_4 : Sum (page 53609) 96 6 13820 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53609x2_4 : Sum (page 53609) 64 38 (-3841) := join (a:=64) (n:=32) (m:=6) (z:=(-17661)) (w:=13820) p53609x2_3 p53609x3_4
private theorem p53609x0_4 : Sum (page 53609) 0 102 (-454) := join (a:=0) (n:=64) (m:=38) (z:=3387) (w:=(-3841)) p53609x0_2 p53609x2_4
private theorem r53609 : Mixed 53609 53610 := rect_one (certify (K:=178) (blocks:=102) (s:=277) (t:=(-454)) (by decide +kernel) s53609x0_1 p53609x0_4 (by decide +kernel))
private theorem g53609 : Mixed 53610 53611 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s53611x0_1 : Sum (candidate 53611) 1 178 285 := checked (by decide +kernel)
private theorem p53611x0_1 : Sum (page 53611) 0 32 17197 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53611x1_2 : Sum (page 53611) 32 32 (-13818) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53611x0_2 : Sum (page 53611) 0 64 3379 := join (a:=0) (n:=32) (m:=32) (z:=17197) (w:=(-13818)) p53611x0_1 p53611x1_2
private theorem p53611x2_3 : Sum (page 53611) 64 32 (-17657) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53611x3_4 : Sum (page 53611) 96 6 13816 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53611x2_4 : Sum (page 53611) 64 38 (-3841) := join (a:=64) (n:=32) (m:=6) (z:=(-17657)) (w:=13816) p53611x2_3 p53611x3_4
private theorem p53611x0_4 : Sum (page 53611) 0 102 (-462) := join (a:=0) (n:=64) (m:=38) (z:=3379) (w:=(-3841)) p53611x0_2 p53611x2_4
private theorem r53611 : Mixed 53611 53612 := rect_one (certify (K:=178) (blocks:=102) (s:=285) (t:=(-462)) (by decide +kernel) s53611x0_1 p53611x0_4 (by decide +kernel))
private theorem g53611 : Mixed 53612 53617 := from_sparse (skip_interval (n:=5) (w:=0x10028081204) (by decide +kernel))
private theorem s53617x0_1 : Sum (candidate 53617) 1 178 271 := checked (by decide +kernel)
private theorem p53617x0_1 : Sum (page 53617) 0 32 17247 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53617x1_2 : Sum (page 53617) 32 32 (-13860) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53617x0_2 : Sum (page 53617) 0 64 3387 := join (a:=0) (n:=32) (m:=32) (z:=17247) (w:=(-13860)) p53617x0_1 p53617x1_2
private theorem p53617x2_3 : Sum (page 53617) 64 32 (-17646) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53617x3_4 : Sum (page 53617) 96 6 13811 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53617x2_4 : Sum (page 53617) 64 38 (-3835) := join (a:=64) (n:=32) (m:=6) (z:=(-17646)) (w:=13811) p53617x2_3 p53617x3_4
private theorem p53617x0_4 : Sum (page 53617) 0 102 (-448) := join (a:=0) (n:=64) (m:=38) (z:=3387) (w:=(-3835)) p53617x0_2 p53617x2_4
private theorem r53617 : Mixed 53617 53618 := rect_one (certify (K:=178) (blocks:=102) (s:=271) (t:=(-448)) (by decide +kernel) s53617x0_1 p53617x0_4 (by decide +kernel))
private theorem g53617 : Mixed 53618 53623 := from_sparse (skip_interval (n:=5) (w:=0x20e8100602) (by decide +kernel))
private theorem s53623x0_1 : Sum (candidate 53623) 1 178 289 := checked (by decide +kernel)
private theorem p53623x0_1 : Sum (page 53623) 0 32 17206 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53623x1_2 : Sum (page 53623) 32 32 (-13833) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53623x0_2 : Sum (page 53623) 0 64 3373 := join (a:=0) (n:=32) (m:=32) (z:=17206) (w:=(-13833)) p53623x0_1 p53623x1_2
private theorem p53623x2_3 : Sum (page 53623) 64 32 (-17631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53623x3_4 : Sum (page 53623) 96 6 13792 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53623x2_4 : Sum (page 53623) 64 38 (-3839) := join (a:=64) (n:=32) (m:=6) (z:=(-17631)) (w:=13792) p53623x2_3 p53623x3_4
private theorem p53623x0_4 : Sum (page 53623) 0 102 (-466) := join (a:=0) (n:=64) (m:=38) (z:=3373) (w:=(-3839)) p53623x0_2 p53623x2_4
private theorem r53623 : Mixed 53623 53624 := rect_one (certify (K:=178) (blocks:=102) (s:=289) (t:=(-466)) (by decide +kernel) s53623x0_1 p53623x0_4 (by decide +kernel))
private theorem g53623 : Mixed 53624 53629 := from_sparse (skip_interval (n:=5) (w:=0x4038080608) (by decide +kernel))
private theorem s53629x0_1 : Sum (candidate 53629) 1 178 331 := checked (by decide +kernel)
private theorem p53629x0_1 : Sum (page 53629) 0 32 17150 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53629x1_2 : Sum (page 53629) 32 32 (-13801) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53629x0_2 : Sum (page 53629) 0 64 3349 := join (a:=0) (n:=32) (m:=32) (z:=17150) (w:=(-13801)) p53629x0_1 p53629x1_2
private theorem p53629x2_3 : Sum (page 53629) 64 32 (-17644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53629x3_4 : Sum (page 53629) 96 6 13787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53629x2_4 : Sum (page 53629) 64 38 (-3857) := join (a:=64) (n:=32) (m:=6) (z:=(-17644)) (w:=13787) p53629x2_3 p53629x3_4
private theorem p53629x0_4 : Sum (page 53629) 0 102 (-508) := join (a:=0) (n:=64) (m:=38) (z:=3349) (w:=(-3857)) p53629x0_2 p53629x2_4
private theorem r53629 : Mixed 53629 53630 := rect_one (certify (K:=178) (blocks:=102) (s:=331) (t:=(-508)) (by decide +kernel) s53629x0_1 p53629x0_4 (by decide +kernel))
private theorem g53629 : Mixed 53630 53633 := from_sparse (skip_interval (n:=3) (w:=0x2001202) (by decide +kernel))
private theorem s53633x0_1 : Sum (candidate 53633) 1 178 341 := checked (by decide +kernel)
private theorem p53633x0_1 : Sum (page 53633) 0 32 17149 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53633x1_2 : Sum (page 53633) 32 32 (-13818) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53633x0_2 : Sum (page 53633) 0 64 3331 := join (a:=0) (n:=32) (m:=32) (z:=17149) (w:=(-13818)) p53633x0_1 p53633x1_2
private theorem p53633x2_3 : Sum (page 53633) 64 32 (-17645) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53633x3_4 : Sum (page 53633) 96 6 13796 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53633x2_4 : Sum (page 53633) 64 38 (-3849) := join (a:=64) (n:=32) (m:=6) (z:=(-17645)) (w:=13796) p53633x2_3 p53633x3_4
private theorem p53633x0_4 : Sum (page 53633) 0 102 (-518) := join (a:=0) (n:=64) (m:=38) (z:=3331) (w:=(-3849)) p53633x0_2 p53633x2_4
private theorem r53633 : Mixed 53633 53634 := rect_one (certify (K:=178) (blocks:=102) (s:=341) (t:=(-518)) (by decide +kernel) s53633x0_1 p53633x0_4 (by decide +kernel))
private theorem g53633 : Mixed 53634 53639 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s53639x0_1 : Sum (candidate 53639) 1 178 339 := checked (by decide +kernel)
private theorem p53639x0_1 : Sum (page 53639) 0 32 17134 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53639x1_2 : Sum (page 53639) 32 32 (-13817) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53639x0_2 : Sum (page 53639) 0 64 3317 := join (a:=0) (n:=32) (m:=32) (z:=17134) (w:=(-13817)) p53639x0_1 p53639x1_2
private theorem p53639x2_3 : Sum (page 53639) 64 32 (-17636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53639x3_4 : Sum (page 53639) 96 6 13803 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53639x2_4 : Sum (page 53639) 64 38 (-3833) := join (a:=64) (n:=32) (m:=6) (z:=(-17636)) (w:=13803) p53639x2_3 p53639x3_4
private theorem p53639x0_4 : Sum (page 53639) 0 102 (-516) := join (a:=0) (n:=64) (m:=38) (z:=3317) (w:=(-3833)) p53639x0_2 p53639x2_4
private theorem r53639 : Mixed 53639 53640 := rect_one (certify (K:=178) (blocks:=102) (s:=339) (t:=(-516)) (by decide +kernel) s53639x0_1 p53639x0_4 (by decide +kernel))
private theorem g53639 : Mixed 53640 53653 := from_sparse (skip_interval (n:=13) (w:=0x4068083610058080a04018080e08) (by decide +kernel))
private theorem s53653x0_1 : Sum (candidate 53653) 1 178 366 := checked (by decide +kernel)
private theorem p53653x0_1 : Sum (page 53653) 0 32 17077 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53653x1_2 : Sum (page 53653) 32 32 (-13813) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53653x0_2 : Sum (page 53653) 0 64 3264 := join (a:=0) (n:=32) (m:=32) (z:=17077) (w:=(-13813)) p53653x0_1 p53653x1_2
private theorem p53653x2_3 : Sum (page 53653) 64 32 (-17612) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53653x3_4 : Sum (page 53653) 96 6 13805 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53653x2_4 : Sum (page 53653) 64 38 (-3807) := join (a:=64) (n:=32) (m:=6) (z:=(-17612)) (w:=13805) p53653x2_3 p53653x3_4
private theorem p53653x0_4 : Sum (page 53653) 0 102 (-543) := join (a:=0) (n:=64) (m:=38) (z:=3264) (w:=(-3807)) p53653x0_2 p53653x2_4
private theorem r53653 : Mixed 53653 53654 := rect_one (certify (K:=178) (blocks:=102) (s:=366) (t:=(-543)) (by decide +kernel) s53653x0_1 p53653x0_4 (by decide +kernel))
private theorem g53653 : Mixed 53654 53657 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s53657x0_1 : Sum (candidate 53657) 1 178 374 := checked (by decide +kernel)
private theorem p53657x0_1 : Sum (page 53657) 0 32 17102 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53657x1_2 : Sum (page 53657) 32 32 (-13850) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53657x0_2 : Sum (page 53657) 0 64 3252 := join (a:=0) (n:=32) (m:=32) (z:=17102) (w:=(-13850)) p53657x0_1 p53657x1_2
private theorem p53657x2_3 : Sum (page 53657) 64 32 (-17610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53657x3_4 : Sum (page 53657) 96 6 13807 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53657x2_4 : Sum (page 53657) 64 38 (-3803) := join (a:=64) (n:=32) (m:=6) (z:=(-17610)) (w:=13807) p53657x2_3 p53657x3_4
private theorem p53657x0_4 : Sum (page 53657) 0 102 (-551) := join (a:=0) (n:=64) (m:=38) (z:=3252) (w:=(-3803)) p53657x0_2 p53657x2_4
private theorem r53657 : Mixed 53657 53658 := rect_one (certify (K:=178) (blocks:=102) (s:=374) (t:=(-551)) (by decide +kernel) s53657x0_1 p53657x0_4 (by decide +kernel))
private theorem g53657 : Mixed 53658 53681 := from_sparse (skip_interval (n:=23) (w:=0x400602068103202018217e0203810120202880ce02018102e02) (by decide +kernel))
private theorem s53681x0_1 : Sum (candidate 53681) 1 178 425 := checked (by decide +kernel)
private theorem p53681x0_1 : Sum (page 53681) 0 32 17201 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53681x1_2 : Sum (page 53681) 32 32 (-13850) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53681x0_2 : Sum (page 53681) 0 64 3351 := join (a:=0) (n:=32) (m:=32) (z:=17201) (w:=(-13850)) p53681x0_1 p53681x1_2
private theorem p53681x2_3 : Sum (page 53681) 64 32 (-17729) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53681x3_4 : Sum (page 53681) 96 6 13776 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53681x2_4 : Sum (page 53681) 64 38 (-3953) := join (a:=64) (n:=32) (m:=6) (z:=(-17729)) (w:=13776) p53681x2_3 p53681x3_4
private theorem p53681x0_4 : Sum (page 53681) 0 102 (-602) := join (a:=0) (n:=64) (m:=38) (z:=3351) (w:=(-3953)) p53681x0_2 p53681x2_4
private theorem r53681 : Mixed 53681 53682 := rect_one (certify (K:=178) (blocks:=102) (s:=425) (t:=(-602)) (by decide +kernel) s53681x0_1 p53681x0_4 (by decide +kernel))
private theorem g53681 : Mixed 53682 53693 := from_sparse (skip_interval (n:=11) (w:=0x1006021a8204a02048100e02) (by decide +kernel))
private theorem s53693x0_1 : Sum (candidate 53693) 1 178 475 := checked (by decide +kernel)
private theorem p53693x0_1 : Sum (page 53693) 0 32 17143 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53693x1_2 : Sum (page 53693) 32 32 (-13858) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53693x0_2 : Sum (page 53693) 0 64 3285 := join (a:=0) (n:=32) (m:=32) (z:=17143) (w:=(-13858)) p53693x0_1 p53693x1_2
private theorem p53693x2_3 : Sum (page 53693) 64 32 (-17689) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53693x3_4 : Sum (page 53693) 96 6 13752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53693x2_4 : Sum (page 53693) 64 38 (-3937) := join (a:=64) (n:=32) (m:=6) (z:=(-17689)) (w:=13752) p53693x2_3 p53693x3_4
private theorem p53693x0_4 : Sum (page 53693) 0 102 (-652) := join (a:=0) (n:=64) (m:=38) (z:=3285) (w:=(-3937)) p53693x0_2 p53693x2_4
private theorem r53693 : Mixed 53693 53694 := rect_one (certify (K:=178) (blocks:=102) (s:=475) (t:=(-652)) (by decide +kernel) s53693x0_1 p53693x0_4 (by decide +kernel))
private theorem g53693 : Mixed 53694 53699 := from_sparse (skip_interval (n:=5) (w:=0x2019000a02) (by decide +kernel))
private theorem s53699x0_1 : Sum (candidate 53699) 1 178 487 := checked (by decide +kernel)
private theorem p53699x0_1 : Sum (page 53699) 0 32 17119 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53699x1_2 : Sum (page 53699) 32 32 (-13840) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53699x0_2 : Sum (page 53699) 0 64 3279 := join (a:=0) (n:=32) (m:=32) (z:=17119) (w:=(-13840)) p53699x0_1 p53699x1_2
private theorem p53699x2_3 : Sum (page 53699) 64 32 (-17688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53699x3_4 : Sum (page 53699) 96 6 13745 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53699x2_4 : Sum (page 53699) 64 38 (-3943) := join (a:=64) (n:=32) (m:=6) (z:=(-17688)) (w:=13745) p53699x2_3 p53699x3_4
private theorem p53699x0_4 : Sum (page 53699) 0 102 (-664) := join (a:=0) (n:=64) (m:=38) (z:=3279) (w:=(-3943)) p53699x0_2 p53699x2_4
private theorem r53699 : Mixed 53699 53700 := rect_one (certify (K:=178) (blocks:=102) (s:=487) (t:=(-664)) (by decide +kernel) s53699x0_1 p53699x0_4 (by decide +kernel))
private theorem g53699 : Mixed 53700 53717 := from_sparse (skip_interval (n:=17) (w:=0x4018081610038080604158080a086e808a604) (by decide +kernel))
private theorem s53717x0_1 : Sum (candidate 53717) 1 178 376 := checked (by decide +kernel)
private theorem p53717x0_1 : Sum (page 53717) 0 32 17156 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53717x1_2 : Sum (page 53717) 32 32 (-13824) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53717x0_2 : Sum (page 53717) 0 64 3332 := join (a:=0) (n:=32) (m:=32) (z:=17156) (w:=(-13824)) p53717x0_1 p53717x1_2
private theorem p53717x2_3 : Sum (page 53717) 64 32 (-17627) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53717x3_4 : Sum (page 53717) 96 6 13742 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53717x2_4 : Sum (page 53717) 64 38 (-3885) := join (a:=64) (n:=32) (m:=6) (z:=(-17627)) (w:=13742) p53717x2_3 p53717x3_4
private theorem p53717x0_4 : Sum (page 53717) 0 102 (-553) := join (a:=0) (n:=64) (m:=38) (z:=3332) (w:=(-3885)) p53717x0_2 p53717x2_4
private theorem r53717 : Mixed 53717 53718 := rect_one (certify (K:=178) (blocks:=102) (s:=376) (t:=(-553)) (by decide +kernel) s53717x0_1 p53717x0_4 (by decide +kernel))
private theorem g53717 : Mixed 53718 53719 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s53719x0_1 : Sum (candidate 53719) 1 178 383 := checked (by decide +kernel)
private theorem p53719x0_1 : Sum (page 53719) 0 32 17144 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53719x1_2 : Sum (page 53719) 32 32 (-13830) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53719x0_2 : Sum (page 53719) 0 64 3314 := join (a:=0) (n:=32) (m:=32) (z:=17144) (w:=(-13830)) p53719x0_1 p53719x1_2
private theorem p53719x2_3 : Sum (page 53719) 64 32 (-17618) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53719x3_4 : Sum (page 53719) 96 6 13744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53719x2_4 : Sum (page 53719) 64 38 (-3874) := join (a:=64) (n:=32) (m:=6) (z:=(-17618)) (w:=13744) p53719x2_3 p53719x3_4
private theorem p53719x0_4 : Sum (page 53719) 0 102 (-560) := join (a:=0) (n:=64) (m:=38) (z:=3314) (w:=(-3874)) p53719x0_2 p53719x2_4
private theorem r53719 : Mixed 53719 53720 := rect_one (certify (K:=178) (blocks:=102) (s:=383) (t:=(-560)) (by decide +kernel) s53719x0_1 p53719x0_4 (by decide +kernel))
private theorem g53719 : Mixed 53720 53731 := from_sparse (skip_interval (n:=11) (w:=0x81a200180832040f8081208) (by decide +kernel))
private theorem s53731x0_1 : Sum (candidate 53731) 1 178 307 := checked (by decide +kernel)
private theorem p53731x0_1 : Sum (page 53731) 0 32 17139 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53731x1_2 : Sum (page 53731) 32 32 (-13791) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53731x0_2 : Sum (page 53731) 0 64 3348 := join (a:=0) (n:=32) (m:=32) (z:=17139) (w:=(-13791)) p53731x0_1 p53731x1_2
private theorem p53731x2_3 : Sum (page 53731) 64 32 (-17592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53731x3_4 : Sum (page 53731) 96 6 13760 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53731x2_4 : Sum (page 53731) 64 38 (-3832) := join (a:=64) (n:=32) (m:=6) (z:=(-17592)) (w:=13760) p53731x2_3 p53731x3_4
private theorem p53731x0_4 : Sum (page 53731) 0 102 (-484) := join (a:=0) (n:=64) (m:=38) (z:=3348) (w:=(-3832)) p53731x0_2 p53731x2_4
private theorem r53731 : Mixed 53731 53732 := rect_one (certify (K:=178) (blocks:=102) (s:=307) (t:=(-484)) (by decide +kernel) s53731x0_1 p53731x0_4 (by decide +kernel))
private theorem g53731 : Mixed 53732 53759 := from_sparse (skip_interval (n:=27) (w:=0x836040280862080180876042380806106f8087a04048082208028080604) (by decide +kernel))
private theorem s53759x0_1 : Sum (candidate 53759) 1 178 324 := checked (by decide +kernel)
private theorem p53759x0_1 : Sum (page 53759) 0 32 17110 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53759x1_2 : Sum (page 53759) 32 32 (-13789) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53759x0_2 : Sum (page 53759) 0 64 3321 := join (a:=0) (n:=32) (m:=32) (z:=17110) (w:=(-13789)) p53759x0_1 p53759x1_2
private theorem p53759x2_3 : Sum (page 53759) 64 32 (-17559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53759x3_4 : Sum (page 53759) 96 6 13737 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53759x2_4 : Sum (page 53759) 64 38 (-3822) := join (a:=64) (n:=32) (m:=6) (z:=(-17559)) (w:=13737) p53759x2_3 p53759x3_4
private theorem p53759x0_4 : Sum (page 53759) 0 102 (-501) := join (a:=0) (n:=64) (m:=38) (z:=3321) (w:=(-3822)) p53759x0_2 p53759x2_4
private theorem r53759 : Mixed 53759 53760 := rect_one (certify (K:=178) (blocks:=102) (s:=324) (t:=(-501)) (by decide +kernel) s53759x0_1 p53759x0_4 (by decide +kernel))
private theorem g53759 : Mixed 53760 53773 := from_sparse (skip_interval (n:=13) (w:=0x4088080608038080a04018084a69) (by decide +kernel))
private theorem s53773x0_1 : Sum (candidate 53773) 1 178 306 := checked (by decide +kernel)
private theorem p53773x0_1 : Sum (page 53773) 0 32 17144 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53773x1_2 : Sum (page 53773) 32 32 (-13792) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53773x0_2 : Sum (page 53773) 0 64 3352 := join (a:=0) (n:=32) (m:=32) (z:=17144) (w:=(-13792)) p53773x0_1 p53773x1_2
private theorem p53773x2_3 : Sum (page 53773) 64 32 (-17559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53773x3_4 : Sum (page 53773) 96 6 13724 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53773x2_4 : Sum (page 53773) 64 38 (-3835) := join (a:=64) (n:=32) (m:=6) (z:=(-17559)) (w:=13724) p53773x2_3 p53773x3_4
private theorem p53773x0_4 : Sum (page 53773) 0 102 (-483) := join (a:=0) (n:=64) (m:=38) (z:=3352) (w:=(-3835)) p53773x0_2 p53773x2_4
private theorem r53773 : Mixed 53773 53774 := rect_one (certify (K:=178) (blocks:=102) (s:=306) (t:=(-483)) (by decide +kernel) s53773x0_1 p53773x0_4 (by decide +kernel))
private theorem g53773 : Mixed 53774 53777 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s53777x0_1 : Sum (candidate 53777) 1 178 324 := checked (by decide +kernel)
private theorem p53777x0_1 : Sum (page 53777) 0 32 17127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53777x1_2 : Sum (page 53777) 32 32 (-13788) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53777x0_2 : Sum (page 53777) 0 64 3339 := join (a:=0) (n:=32) (m:=32) (z:=17127) (w:=(-13788)) p53777x0_1 p53777x1_2
private theorem p53777x2_3 : Sum (page 53777) 64 32 (-17565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53777x3_4 : Sum (page 53777) 96 6 13725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53777x2_4 : Sum (page 53777) 64 38 (-3840) := join (a:=64) (n:=32) (m:=6) (z:=(-17565)) (w:=13725) p53777x2_3 p53777x3_4
private theorem p53777x0_4 : Sum (page 53777) 0 102 (-501) := join (a:=0) (n:=64) (m:=38) (z:=3339) (w:=(-3840)) p53777x0_2 p53777x2_4
private theorem r53777 : Mixed 53777 53778 := rect_one (certify (K:=178) (blocks:=102) (s:=324) (t:=(-501)) (by decide +kernel) s53777x0_1 p53777x0_4 (by decide +kernel))
private theorem g53777 : Mixed 53778 53783 := from_sparse (skip_interval (n:=5) (w:=0x2018101602) (by decide +kernel))
private theorem s53783x0_1 : Sum (candidate 53783) 1 178 309 := checked (by decide +kernel)
private theorem p53783x0_1 : Sum (page 53783) 0 32 17138 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53783x1_2 : Sum (page 53783) 32 32 (-13780) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53783x0_2 : Sum (page 53783) 0 64 3358 := join (a:=0) (n:=32) (m:=32) (z:=17138) (w:=(-13780)) p53783x0_1 p53783x1_2
private theorem p53783x2_3 : Sum (page 53783) 64 32 (-17567) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53783x3_4 : Sum (page 53783) 96 6 13723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53783x2_4 : Sum (page 53783) 64 38 (-3844) := join (a:=64) (n:=32) (m:=6) (z:=(-17567)) (w:=13723) p53783x2_3 p53783x3_4
private theorem p53783x0_4 : Sum (page 53783) 0 102 (-486) := join (a:=0) (n:=64) (m:=38) (z:=3358) (w:=(-3844)) p53783x0_2 p53783x2_4
private theorem r53783 : Mixed 53783 53784 := rect_one (certify (K:=178) (blocks:=102) (s:=309) (t:=(-486)) (by decide +kernel) s53783x0_1 p53783x0_4 (by decide +kernel))
private theorem g53783 : Mixed 53784 53791 := from_sparse (skip_interval (n:=7) (w:=0x92a04018080a08) (by decide +kernel))
private theorem s53791x0_1 : Sum (candidate 53791) 1 177 295 := checked (by decide +kernel)
private theorem p53791x0_1 : Sum (page 53791) 0 32 17142 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53791x1_2 : Sum (page 53791) 32 32 (-13766) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53791x0_2 : Sum (page 53791) 0 64 3376 := join (a:=0) (n:=32) (m:=32) (z:=17142) (w:=(-13766)) p53791x0_1 p53791x1_2
private theorem p53791x2_3 : Sum (page 53791) 64 32 (-17582) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53791x3_4 : Sum (page 53791) 96 6 13735 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53791x2_4 : Sum (page 53791) 64 38 (-3847) := join (a:=64) (n:=32) (m:=6) (z:=(-17582)) (w:=13735) p53791x2_3 p53791x3_4
private theorem p53791x0_4 : Sum (page 53791) 0 102 (-471) := join (a:=0) (n:=64) (m:=38) (z:=3376) (w:=(-3847)) p53791x0_2 p53791x2_4
private theorem r53791 : Mixed 53791 53792 := rect_one (certify (K:=177) (blocks:=102) (s:=295) (t:=(-471)) (by decide +kernel) s53791x0_1 p53791x0_4 (by decide +kernel))
private theorem g53791 : Mixed 53792 53813 := from_sparse (skip_interval (n:=21) (w:=0x40d8080e10068080604568081608018082e04028081220) (by decide +kernel))
private theorem h0_1 : Mixed 53269 53270 := r53269
private theorem h1_2 : Mixed 53270 53279 := g53269
private theorem h2_3 : Mixed 53279 53280 := r53279
private theorem h1_3 : Mixed 53270 53280 := mixed_join (b:=53279) h1_2 h2_3
private theorem h0_3 : Mixed 53269 53280 := mixed_join (b:=53270) h0_1 h1_3
private theorem h3_4 : Mixed 53280 53281 := g53279
private theorem h4_5 : Mixed 53281 53282 := r53281
private theorem h5_6 : Mixed 53282 53299 := g53281
private theorem h4_6 : Mixed 53281 53299 := mixed_join (b:=53282) h4_5 h5_6
private theorem h3_6 : Mixed 53280 53299 := mixed_join (b:=53281) h3_4 h4_6
private theorem h0_6 : Mixed 53269 53299 := mixed_join (b:=53280) h0_3 h3_6
private theorem h6_7 : Mixed 53299 53300 := r53299
private theorem h7_8 : Mixed 53300 53309 := g53299
private theorem h8_9 : Mixed 53309 53310 := r53309
private theorem h7_9 : Mixed 53300 53310 := mixed_join (b:=53309) h7_8 h8_9
private theorem h6_9 : Mixed 53299 53310 := mixed_join (b:=53300) h6_7 h7_9
private theorem h9_10 : Mixed 53310 53323 := g53309
private theorem h10_11 : Mixed 53323 53324 := r53323
private theorem h11_12 : Mixed 53324 53327 := g53323
private theorem h10_12 : Mixed 53323 53327 := mixed_join (b:=53324) h10_11 h11_12
private theorem h9_12 : Mixed 53310 53327 := mixed_join (b:=53323) h9_10 h10_12
private theorem h6_12 : Mixed 53299 53327 := mixed_join (b:=53310) h6_9 h9_12
private theorem h0_12 : Mixed 53269 53327 := mixed_join (b:=53299) h0_6 h6_12
private theorem h12_13 : Mixed 53327 53328 := r53327
private theorem h13_14 : Mixed 53328 53353 := g53327
private theorem h14_15 : Mixed 53353 53354 := r53353
private theorem h13_15 : Mixed 53328 53354 := mixed_join (b:=53353) h13_14 h14_15
private theorem h12_15 : Mixed 53327 53354 := mixed_join (b:=53328) h12_13 h13_15
private theorem h15_16 : Mixed 53354 53359 := g53353
private theorem h16_17 : Mixed 53359 53360 := r53359
private theorem h17_18 : Mixed 53360 53377 := g53359
private theorem h16_18 : Mixed 53359 53377 := mixed_join (b:=53360) h16_17 h17_18
private theorem h15_18 : Mixed 53354 53377 := mixed_join (b:=53359) h15_16 h16_18
private theorem h12_18 : Mixed 53327 53377 := mixed_join (b:=53354) h12_15 h15_18
private theorem h18_19 : Mixed 53377 53378 := r53377
private theorem h19_20 : Mixed 53378 53381 := g53377
private theorem h20_21 : Mixed 53381 53382 := r53381
private theorem h19_21 : Mixed 53378 53382 := mixed_join (b:=53381) h19_20 h20_21
private theorem h18_21 : Mixed 53377 53382 := mixed_join (b:=53378) h18_19 h19_21
private theorem h21_22 : Mixed 53382 53401 := g53381
private theorem h22_23 : Mixed 53401 53402 := r53401
private theorem h23_24 : Mixed 53402 53407 := g53401
private theorem h22_24 : Mixed 53401 53407 := mixed_join (b:=53402) h22_23 h23_24
private theorem h21_24 : Mixed 53382 53407 := mixed_join (b:=53401) h21_22 h22_24
private theorem h18_24 : Mixed 53377 53407 := mixed_join (b:=53382) h18_21 h21_24
private theorem h12_24 : Mixed 53327 53407 := mixed_join (b:=53377) h12_18 h18_24
private theorem h0_24 : Mixed 53269 53407 := mixed_join (b:=53327) h0_12 h12_24
private theorem h24_25 : Mixed 53407 53408 := r53407
private theorem h25_26 : Mixed 53408 53411 := g53407
private theorem h26_27 : Mixed 53411 53412 := r53411
private theorem h25_27 : Mixed 53408 53412 := mixed_join (b:=53411) h25_26 h26_27
private theorem h24_27 : Mixed 53407 53412 := mixed_join (b:=53408) h24_25 h25_27
private theorem h27_28 : Mixed 53412 53419 := g53411
private theorem h28_29 : Mixed 53419 53420 := r53419
private theorem h29_30 : Mixed 53420 53437 := g53419
private theorem h28_30 : Mixed 53419 53437 := mixed_join (b:=53420) h28_29 h29_30
private theorem h27_30 : Mixed 53412 53437 := mixed_join (b:=53419) h27_28 h28_30
private theorem h24_30 : Mixed 53407 53437 := mixed_join (b:=53412) h24_27 h27_30
private theorem h30_31 : Mixed 53437 53438 := r53437
private theorem h31_32 : Mixed 53438 53441 := g53437
private theorem h32_33 : Mixed 53441 53442 := r53441
private theorem h31_33 : Mixed 53438 53442 := mixed_join (b:=53441) h31_32 h32_33
private theorem h30_33 : Mixed 53437 53442 := mixed_join (b:=53438) h30_31 h31_33
private theorem h33_34 : Mixed 53442 53453 := g53441
private theorem h34_35 : Mixed 53453 53454 := r53453
private theorem h35_36 : Mixed 53454 53479 := g53453
private theorem h34_36 : Mixed 53453 53479 := mixed_join (b:=53454) h34_35 h35_36
private theorem h33_36 : Mixed 53442 53479 := mixed_join (b:=53453) h33_34 h34_36
private theorem h30_36 : Mixed 53437 53479 := mixed_join (b:=53442) h30_33 h33_36
private theorem h24_36 : Mixed 53407 53479 := mixed_join (b:=53437) h24_30 h30_36
private theorem h36_37 : Mixed 53479 53480 := r53479
private theorem h37_38 : Mixed 53480 53503 := g53479
private theorem h38_39 : Mixed 53503 53504 := r53503
private theorem h37_39 : Mixed 53480 53504 := mixed_join (b:=53503) h37_38 h38_39
private theorem h36_39 : Mixed 53479 53504 := mixed_join (b:=53480) h36_37 h37_39
private theorem h39_40 : Mixed 53504 53507 := g53503
private theorem h40_41 : Mixed 53507 53508 := r53507
private theorem h41_42 : Mixed 53508 53527 := g53507
private theorem h40_42 : Mixed 53507 53527 := mixed_join (b:=53508) h40_41 h41_42
private theorem h39_42 : Mixed 53504 53527 := mixed_join (b:=53507) h39_40 h40_42
private theorem h36_42 : Mixed 53479 53527 := mixed_join (b:=53504) h36_39 h39_42
private theorem h42_43 : Mixed 53527 53528 := r53527
private theorem h43_44 : Mixed 53528 53549 := g53527
private theorem h44_45 : Mixed 53549 53550 := r53549
private theorem h43_45 : Mixed 53528 53550 := mixed_join (b:=53549) h43_44 h44_45
private theorem h42_45 : Mixed 53527 53550 := mixed_join (b:=53528) h42_43 h43_45
private theorem h45_46 : Mixed 53550 53551 := g53549
private theorem h46_47 : Mixed 53551 53552 := r53551
private theorem h47_48 : Mixed 53552 53569 := g53551
private theorem h46_48 : Mixed 53551 53569 := mixed_join (b:=53552) h46_47 h47_48
private theorem h45_48 : Mixed 53550 53569 := mixed_join (b:=53551) h45_46 h46_48
private theorem h42_48 : Mixed 53527 53569 := mixed_join (b:=53550) h42_45 h45_48
private theorem h36_48 : Mixed 53479 53569 := mixed_join (b:=53527) h36_42 h42_48
private theorem h24_48 : Mixed 53407 53569 := mixed_join (b:=53479) h24_36 h36_48
private theorem h0_48 : Mixed 53269 53569 := mixed_join (b:=53407) h0_24 h24_48
private theorem h48_49 : Mixed 53569 53570 := r53569
private theorem h49_50 : Mixed 53570 53591 := g53569
private theorem h50_51 : Mixed 53591 53592 := r53591
private theorem h49_51 : Mixed 53570 53592 := mixed_join (b:=53591) h49_50 h50_51
private theorem h48_51 : Mixed 53569 53592 := mixed_join (b:=53570) h48_49 h49_51
private theorem h51_52 : Mixed 53592 53593 := g53591
private theorem h52_53 : Mixed 53593 53594 := r53593
private theorem h53_54 : Mixed 53594 53597 := g53593
private theorem h52_54 : Mixed 53593 53597 := mixed_join (b:=53594) h52_53 h53_54
private theorem h51_54 : Mixed 53592 53597 := mixed_join (b:=53593) h51_52 h52_54
private theorem h48_54 : Mixed 53569 53597 := mixed_join (b:=53592) h48_51 h51_54
private theorem h54_55 : Mixed 53597 53598 := r53597
private theorem h55_56 : Mixed 53598 53609 := g53597
private theorem h56_57 : Mixed 53609 53610 := r53609
private theorem h55_57 : Mixed 53598 53610 := mixed_join (b:=53609) h55_56 h56_57
private theorem h54_57 : Mixed 53597 53610 := mixed_join (b:=53598) h54_55 h55_57
private theorem h57_58 : Mixed 53610 53611 := g53609
private theorem h58_59 : Mixed 53611 53612 := r53611
private theorem h59_60 : Mixed 53612 53617 := g53611
private theorem h58_60 : Mixed 53611 53617 := mixed_join (b:=53612) h58_59 h59_60
private theorem h57_60 : Mixed 53610 53617 := mixed_join (b:=53611) h57_58 h58_60
private theorem h54_60 : Mixed 53597 53617 := mixed_join (b:=53610) h54_57 h57_60
private theorem h48_60 : Mixed 53569 53617 := mixed_join (b:=53597) h48_54 h54_60
private theorem h60_61 : Mixed 53617 53618 := r53617
private theorem h61_62 : Mixed 53618 53623 := g53617
private theorem h62_63 : Mixed 53623 53624 := r53623
private theorem h61_63 : Mixed 53618 53624 := mixed_join (b:=53623) h61_62 h62_63
private theorem h60_63 : Mixed 53617 53624 := mixed_join (b:=53618) h60_61 h61_63
private theorem h63_64 : Mixed 53624 53629 := g53623
private theorem h64_65 : Mixed 53629 53630 := r53629
private theorem h65_66 : Mixed 53630 53633 := g53629
private theorem h64_66 : Mixed 53629 53633 := mixed_join (b:=53630) h64_65 h65_66
private theorem h63_66 : Mixed 53624 53633 := mixed_join (b:=53629) h63_64 h64_66
private theorem h60_66 : Mixed 53617 53633 := mixed_join (b:=53624) h60_63 h63_66
private theorem h66_67 : Mixed 53633 53634 := r53633
private theorem h67_68 : Mixed 53634 53639 := g53633
private theorem h68_69 : Mixed 53639 53640 := r53639
private theorem h67_69 : Mixed 53634 53640 := mixed_join (b:=53639) h67_68 h68_69
private theorem h66_69 : Mixed 53633 53640 := mixed_join (b:=53634) h66_67 h67_69
private theorem h69_70 : Mixed 53640 53653 := g53639
private theorem h70_71 : Mixed 53653 53654 := r53653
private theorem h71_72 : Mixed 53654 53657 := g53653
private theorem h70_72 : Mixed 53653 53657 := mixed_join (b:=53654) h70_71 h71_72
private theorem h69_72 : Mixed 53640 53657 := mixed_join (b:=53653) h69_70 h70_72
private theorem h66_72 : Mixed 53633 53657 := mixed_join (b:=53640) h66_69 h69_72
private theorem h60_72 : Mixed 53617 53657 := mixed_join (b:=53633) h60_66 h66_72
private theorem h48_72 : Mixed 53569 53657 := mixed_join (b:=53617) h48_60 h60_72
private theorem h72_73 : Mixed 53657 53658 := r53657
private theorem h73_74 : Mixed 53658 53681 := g53657
private theorem h74_75 : Mixed 53681 53682 := r53681
private theorem h73_75 : Mixed 53658 53682 := mixed_join (b:=53681) h73_74 h74_75
private theorem h72_75 : Mixed 53657 53682 := mixed_join (b:=53658) h72_73 h73_75
private theorem h75_76 : Mixed 53682 53693 := g53681
private theorem h76_77 : Mixed 53693 53694 := r53693
private theorem h77_78 : Mixed 53694 53699 := g53693
private theorem h76_78 : Mixed 53693 53699 := mixed_join (b:=53694) h76_77 h77_78
private theorem h75_78 : Mixed 53682 53699 := mixed_join (b:=53693) h75_76 h76_78
private theorem h72_78 : Mixed 53657 53699 := mixed_join (b:=53682) h72_75 h75_78
private theorem h78_79 : Mixed 53699 53700 := r53699
private theorem h79_80 : Mixed 53700 53717 := g53699
private theorem h80_81 : Mixed 53717 53718 := r53717
private theorem h79_81 : Mixed 53700 53718 := mixed_join (b:=53717) h79_80 h80_81
private theorem h78_81 : Mixed 53699 53718 := mixed_join (b:=53700) h78_79 h79_81
private theorem h81_82 : Mixed 53718 53719 := g53717
private theorem h82_83 : Mixed 53719 53720 := r53719
private theorem h83_84 : Mixed 53720 53731 := g53719
private theorem h82_84 : Mixed 53719 53731 := mixed_join (b:=53720) h82_83 h83_84
private theorem h81_84 : Mixed 53718 53731 := mixed_join (b:=53719) h81_82 h82_84
private theorem h78_84 : Mixed 53699 53731 := mixed_join (b:=53718) h78_81 h81_84
private theorem h72_84 : Mixed 53657 53731 := mixed_join (b:=53699) h72_78 h78_84
private theorem h84_85 : Mixed 53731 53732 := r53731
private theorem h85_86 : Mixed 53732 53759 := g53731
private theorem h86_87 : Mixed 53759 53760 := r53759
private theorem h85_87 : Mixed 53732 53760 := mixed_join (b:=53759) h85_86 h86_87
private theorem h84_87 : Mixed 53731 53760 := mixed_join (b:=53732) h84_85 h85_87
private theorem h87_88 : Mixed 53760 53773 := g53759
private theorem h88_89 : Mixed 53773 53774 := r53773
private theorem h89_90 : Mixed 53774 53777 := g53773
private theorem h88_90 : Mixed 53773 53777 := mixed_join (b:=53774) h88_89 h89_90
private theorem h87_90 : Mixed 53760 53777 := mixed_join (b:=53773) h87_88 h88_90
private theorem h84_90 : Mixed 53731 53777 := mixed_join (b:=53760) h84_87 h87_90
private theorem h90_91 : Mixed 53777 53778 := r53777
private theorem h91_92 : Mixed 53778 53783 := g53777
private theorem h92_93 : Mixed 53783 53784 := r53783
private theorem h91_93 : Mixed 53778 53784 := mixed_join (b:=53783) h91_92 h92_93
private theorem h90_93 : Mixed 53777 53784 := mixed_join (b:=53778) h90_91 h91_93
private theorem h93_94 : Mixed 53784 53791 := g53783
private theorem h94_95 : Mixed 53791 53792 := r53791
private theorem h95_96 : Mixed 53792 53813 := g53791
private theorem h94_96 : Mixed 53791 53813 := mixed_join (b:=53792) h94_95 h95_96
private theorem h93_96 : Mixed 53784 53813 := mixed_join (b:=53791) h93_94 h94_96
private theorem h90_96 : Mixed 53777 53813 := mixed_join (b:=53784) h90_93 h93_96
private theorem h84_96 : Mixed 53731 53813 := mixed_join (b:=53777) h84_90 h90_96
private theorem h72_96 : Mixed 53657 53813 := mixed_join (b:=53731) h72_84 h84_96
private theorem h48_96 : Mixed 53569 53813 := mixed_join (b:=53657) h48_72 h72_96
private theorem h0_96 : Mixed 53269 53813 := mixed_join (b:=53569) h0_48 h48_96
public theorem rows : Mixed 53269 53813 := h0_96
end ButheNumeric.Rect.RectGroup115
