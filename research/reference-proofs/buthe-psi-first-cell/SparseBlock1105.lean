module
public import FastNumeric
namespace ButheNumeric.SparseBlock1105
private theorem t424320_424321 : SumOk 7687635 130079 2772 1537 192 (-13518) := Fast.checkedFast (by decide +kernel)
private theorem t424321_424322 : SumOk 7687635 130079 2772 1729 192 2083 := Fast.checkedFast (by decide +kernel)
private theorem t424322_424323 : SumOk 7687635 130079 2772 1921 192 5376 := Fast.checkedFast (by decide +kernel)
private theorem t424321_424323 : SumOk 7687635 130079 2772 1729 384 7459 := join (v:=7687635) (i:=130079) (s:=2772) (a:=1729) (n:=192) (m:=192) (z:=2083) (w:=5376) t424321_424322 t424322_424323
private theorem t424320_424323 : SumOk 7687635 130079 2772 1537 576 (-6059) := join (v:=7687635) (i:=130079) (s:=2772) (a:=1537) (n:=192) (m:=384) (z:=(-13518)) (w:=7459) t424320_424321 t424321_424323
private theorem t424323_424324 : SumOk 7687635 130079 2772 2113 192 1047 := Fast.checkedFast (by decide +kernel)
private theorem t424324_424325 : SumOk 7687635 130079 2772 2305 192 655 := Fast.checkedFast (by decide +kernel)
private theorem t424323_424325 : SumOk 7687635 130079 2772 2113 384 1702 := join (v:=7687635) (i:=130079) (s:=2772) (a:=2113) (n:=192) (m:=192) (z:=1047) (w:=655) t424323_424324 t424324_424325
private theorem t424325_424326 : SumOk 7687635 130079 2772 2497 192 (-607) := Fast.checkedFast (by decide +kernel)
private theorem t424326_424327 : SumOk 7687635 130079 2772 2689 84 (-2830) := Fast.checkedFast (by decide +kernel)
private theorem t424325_424327 : SumOk 7687635 130079 2772 2497 276 (-3437) := join (v:=7687635) (i:=130079) (s:=2772) (a:=2497) (n:=192) (m:=84) (z:=(-607)) (w:=(-2830)) t424325_424326 t424326_424327
private theorem t424323_424327 : SumOk 7687635 130079 2772 2113 660 (-1735) := join (v:=7687635) (i:=130079) (s:=2772) (a:=2113) (n:=384) (m:=276) (z:=1702) (w:=(-3437)) t424323_424325 t424325_424327
private theorem t424320_424327 : SumOk 7687635 130079 2772 1537 1236 (-7794) := join (v:=7687635) (i:=130079) (s:=2772) (a:=1537) (n:=576) (m:=660) (z:=(-6059)) (w:=(-1735)) t424320_424323 t424323_424327
public theorem p0 : SumOk 7687635 130079 2772 1537 1236 (-7794) := t424320_424327
private theorem t424327_424328 : SumOk 7687163 130087 2772 1 192 (-105665) := Fast.checkedFast (by decide +kernel)
private theorem t424328_424329 : SumOk 7687163 130087 2772 193 192 111817 := Fast.checkedFast (by decide +kernel)
private theorem t424329_424330 : SumOk 7687163 130087 2772 385 192 72651 := Fast.checkedFast (by decide +kernel)
private theorem t424328_424330 : SumOk 7687163 130087 2772 193 384 184468 := join (v:=7687163) (i:=130087) (s:=2772) (a:=193) (n:=192) (m:=192) (z:=111817) (w:=72651) t424328_424329 t424329_424330
private theorem t424327_424330 : SumOk 7687163 130087 2772 1 576 78803 := join (v:=7687163) (i:=130087) (s:=2772) (a:=1) (n:=192) (m:=384) (z:=(-105665)) (w:=184468) t424327_424328 t424328_424330
private theorem t424330_424331 : SumOk 7687163 130087 2772 577 192 (-77482) := Fast.checkedFast (by decide +kernel)
private theorem t424331_424332 : SumOk 7687163 130087 2772 769 192 36225 := Fast.checkedFast (by decide +kernel)
private theorem t424330_424332 : SumOk 7687163 130087 2772 577 384 (-41257) := join (v:=7687163) (i:=130087) (s:=2772) (a:=577) (n:=192) (m:=192) (z:=(-77482)) (w:=36225) t424330_424331 t424331_424332
private theorem t424332_424333 : SumOk 7687163 130087 2772 961 192 (-51601) := Fast.checkedFast (by decide +kernel)
private theorem t424333_424334 : SumOk 7687163 130087 2772 1153 192 22886 := Fast.checkedFast (by decide +kernel)
private theorem t424332_424334 : SumOk 7687163 130087 2772 961 384 (-28715) := join (v:=7687163) (i:=130087) (s:=2772) (a:=961) (n:=192) (m:=192) (z:=(-51601)) (w:=22886) t424332_424333 t424333_424334
private theorem t424330_424334 : SumOk 7687163 130087 2772 577 768 (-69972) := join (v:=7687163) (i:=130087) (s:=2772) (a:=577) (n:=384) (m:=384) (z:=(-41257)) (w:=(-28715)) t424330_424332 t424332_424334
private theorem t424327_424334 : SumOk 7687163 130087 2772 1 1344 8831 := join (v:=7687163) (i:=130087) (s:=2772) (a:=1) (n:=576) (m:=768) (z:=78803) (w:=(-69972)) t424327_424330 t424330_424334
private theorem t424334_424335 : SumOk 7687163 130087 2772 1345 192 (-1010) := Fast.checkedFast (by decide +kernel)
private theorem t424335_424336 : SumOk 7687163 130087 2772 1537 192 (-13527) := Fast.checkedFast (by decide +kernel)
private theorem t424334_424336 : SumOk 7687163 130087 2772 1345 384 (-14537) := join (v:=7687163) (i:=130087) (s:=2772) (a:=1345) (n:=192) (m:=192) (z:=(-1010)) (w:=(-13527)) t424334_424335 t424335_424336
private theorem t424336_424337 : SumOk 7687163 130087 2772 1729 192 2086 := Fast.checkedFast (by decide +kernel)
private theorem t424337_424338 : SumOk 7687163 130087 2772 1921 192 5377 := Fast.checkedFast (by decide +kernel)
private theorem t424336_424338 : SumOk 7687163 130087 2772 1729 384 7463 := join (v:=7687163) (i:=130087) (s:=2772) (a:=1729) (n:=192) (m:=192) (z:=2086) (w:=5377) t424336_424337 t424337_424338
private theorem t424334_424338 : SumOk 7687163 130087 2772 1345 768 (-7074) := join (v:=7687163) (i:=130087) (s:=2772) (a:=1345) (n:=384) (m:=384) (z:=(-14537)) (w:=7463) t424334_424336 t424336_424338
private theorem t424338_424339 : SumOk 7687163 130087 2772 2113 192 1047 := Fast.checkedFast (by decide +kernel)
private theorem t424339_424340 : SumOk 7687163 130087 2772 2305 192 641 := Fast.checkedFast (by decide +kernel)
private theorem t424338_424340 : SumOk 7687163 130087 2772 2113 384 1688 := join (v:=7687163) (i:=130087) (s:=2772) (a:=2113) (n:=192) (m:=192) (z:=1047) (w:=641) t424338_424339 t424339_424340
private theorem t424340_424341 : SumOk 7687163 130087 2772 2497 192 (-618) := Fast.checkedFast (by decide +kernel)
private theorem t424341_424342 : SumOk 7687163 130087 2772 2689 84 (-2826) := Fast.checkedFast (by decide +kernel)
private theorem t424340_424342 : SumOk 7687163 130087 2772 2497 276 (-3444) := join (v:=7687163) (i:=130087) (s:=2772) (a:=2497) (n:=192) (m:=84) (z:=(-618)) (w:=(-2826)) t424340_424341 t424341_424342
private theorem t424338_424342 : SumOk 7687163 130087 2772 2113 660 (-1756) := join (v:=7687163) (i:=130087) (s:=2772) (a:=2113) (n:=384) (m:=276) (z:=1688) (w:=(-3444)) t424338_424340 t424340_424342
private theorem t424334_424342 : SumOk 7687163 130087 2772 1345 1428 (-8830) := join (v:=7687163) (i:=130087) (s:=2772) (a:=1345) (n:=768) (m:=660) (z:=(-7074)) (w:=(-1756)) t424334_424338 t424338_424342
private theorem t424327_424342 : SumOk 7687163 130087 2772 1 2772 1 := join (v:=7687163) (i:=130087) (s:=2772) (a:=1) (n:=1344) (m:=1428) (z:=8831) (w:=(-8830)) t424327_424334 t424334_424342
public theorem p1 : SumOk 7687163 130087 2772 1 2772 1 := t424327_424342
private theorem t424342_424343 : SumOk 7686454 130099 2772 1 192 (-105669) := Fast.checkedFast (by decide +kernel)
private theorem t424343_424344 : SumOk 7686454 130099 2772 193 192 111797 := Fast.checkedFast (by decide +kernel)
private theorem t424344_424345 : SumOk 7686454 130099 2772 385 192 72644 := Fast.checkedFast (by decide +kernel)
private theorem t424343_424345 : SumOk 7686454 130099 2772 193 384 184441 := join (v:=7686454) (i:=130099) (s:=2772) (a:=193) (n:=192) (m:=192) (z:=111797) (w:=72644) t424343_424344 t424344_424345
private theorem t424342_424345 : SumOk 7686454 130099 2772 1 576 78772 := join (v:=7686454) (i:=130099) (s:=2772) (a:=1) (n:=192) (m:=384) (z:=(-105669)) (w:=184441) t424342_424343 t424343_424345
private theorem t424345_424346 : SumOk 7686454 130099 2772 577 192 (-77482) := Fast.checkedFast (by decide +kernel)
private theorem t424346_424347 : SumOk 7686454 130099 2772 769 192 36238 := Fast.checkedFast (by decide +kernel)
private theorem t424345_424347 : SumOk 7686454 130099 2772 577 384 (-41244) := join (v:=7686454) (i:=130099) (s:=2772) (a:=577) (n:=192) (m:=192) (z:=(-77482)) (w:=36238) t424345_424346 t424346_424347
private theorem t424347_424348 : SumOk 7686454 130099 2772 961 192 (-51601) := Fast.checkedFast (by decide +kernel)
private theorem t424348_424349 : SumOk 7686454 130099 2772 1153 192 22887 := Fast.checkedFast (by decide +kernel)
private theorem t424347_424349 : SumOk 7686454 130099 2772 961 384 (-28714) := join (v:=7686454) (i:=130099) (s:=2772) (a:=961) (n:=192) (m:=192) (z:=(-51601)) (w:=22887) t424347_424348 t424348_424349
private theorem t424345_424349 : SumOk 7686454 130099 2772 577 768 (-69958) := join (v:=7686454) (i:=130099) (s:=2772) (a:=577) (n:=384) (m:=384) (z:=(-41244)) (w:=(-28714)) t424345_424347 t424347_424349
private theorem t424342_424349 : SumOk 7686454 130099 2772 1 1344 8814 := join (v:=7686454) (i:=130099) (s:=2772) (a:=1) (n:=576) (m:=768) (z:=78772) (w:=(-69958)) t424342_424345 t424345_424349
private theorem t424349_424350 : SumOk 7686454 130099 2772 1345 192 (-1002) := Fast.checkedFast (by decide +kernel)
private theorem t424350_424351 : SumOk 7686454 130099 2772 1537 192 (-13528) := Fast.checkedFast (by decide +kernel)
private theorem t424349_424351 : SumOk 7686454 130099 2772 1345 384 (-14530) := join (v:=7686454) (i:=130099) (s:=2772) (a:=1345) (n:=192) (m:=192) (z:=(-1002)) (w:=(-13528)) t424349_424350 t424350_424351
private theorem t424351_424352 : SumOk 7686454 130099 2772 1729 192 2079 := Fast.checkedFast (by decide +kernel)
private theorem t424352_424353 : SumOk 7686454 130099 2772 1921 192 5374 := Fast.checkedFast (by decide +kernel)
private theorem t424351_424353 : SumOk 7686454 130099 2772 1729 384 7453 := join (v:=7686454) (i:=130099) (s:=2772) (a:=1729) (n:=192) (m:=192) (z:=2079) (w:=5374) t424351_424352 t424352_424353
private theorem t424349_424353 : SumOk 7686454 130099 2772 1345 768 (-7077) := join (v:=7686454) (i:=130099) (s:=2772) (a:=1345) (n:=384) (m:=384) (z:=(-14530)) (w:=7453) t424349_424351 t424351_424353
private theorem t424353_424354 : SumOk 7686454 130099 2772 2113 192 1068 := Fast.checkedFast (by decide +kernel)
private theorem t424354_424355 : SumOk 7686454 130099 2772 2305 192 642 := Fast.checkedFast (by decide +kernel)
private theorem t424353_424355 : SumOk 7686454 130099 2772 2113 384 1710 := join (v:=7686454) (i:=130099) (s:=2772) (a:=2113) (n:=192) (m:=192) (z:=1068) (w:=642) t424353_424354 t424354_424355
private theorem t424355_424356 : SumOk 7686454 130099 2772 2497 192 (-622) := Fast.checkedFast (by decide +kernel)
private theorem t424356_424357 : SumOk 7686454 130099 2772 2689 84 (-2824) := Fast.checkedFast (by decide +kernel)
private theorem t424355_424357 : SumOk 7686454 130099 2772 2497 276 (-3446) := join (v:=7686454) (i:=130099) (s:=2772) (a:=2497) (n:=192) (m:=84) (z:=(-622)) (w:=(-2824)) t424355_424356 t424356_424357
private theorem t424353_424357 : SumOk 7686454 130099 2772 2113 660 (-1736) := join (v:=7686454) (i:=130099) (s:=2772) (a:=2113) (n:=384) (m:=276) (z:=1710) (w:=(-3446)) t424353_424355 t424355_424357
private theorem t424349_424357 : SumOk 7686454 130099 2772 1345 1428 (-8813) := join (v:=7686454) (i:=130099) (s:=2772) (a:=1345) (n:=768) (m:=660) (z:=(-7077)) (w:=(-1736)) t424349_424353 t424353_424357
private theorem t424342_424357 : SumOk 7686454 130099 2772 1 2772 1 := join (v:=7686454) (i:=130099) (s:=2772) (a:=1) (n:=1344) (m:=1428) (z:=8814) (w:=(-8813)) t424342_424349 t424349_424357
public theorem p2 : SumOk 7686454 130099 2772 1 2772 1 := t424342_424357
private theorem t424357_424358 : SumOk 7685154 130121 2772 1 192 (-105647) := Fast.checkedFast (by decide +kernel)
private theorem t424358_424359 : SumOk 7685154 130121 2772 193 192 111786 := Fast.checkedFast (by decide +kernel)
private theorem t424359_424360 : SumOk 7685154 130121 2772 385 192 72632 := Fast.checkedFast (by decide +kernel)
private theorem t424358_424360 : SumOk 7685154 130121 2772 193 384 184418 := join (v:=7685154) (i:=130121) (s:=2772) (a:=193) (n:=192) (m:=192) (z:=111786) (w:=72632) t424358_424359 t424359_424360
private theorem t424357_424360 : SumOk 7685154 130121 2772 1 576 78771 := join (v:=7685154) (i:=130121) (s:=2772) (a:=1) (n:=192) (m:=384) (z:=(-105647)) (w:=184418) t424357_424358 t424358_424360
private theorem t424360_424361 : SumOk 7685154 130121 2772 577 192 (-77435) := Fast.checkedFast (by decide +kernel)
private theorem t424361_424362 : SumOk 7685154 130121 2772 769 192 36221 := Fast.checkedFast (by decide +kernel)
private theorem t424360_424362 : SumOk 7685154 130121 2772 577 384 (-41214) := join (v:=7685154) (i:=130121) (s:=2772) (a:=577) (n:=192) (m:=192) (z:=(-77435)) (w:=36221) t424360_424361 t424361_424362
private theorem t424362_424363 : SumOk 7685154 130121 2772 961 192 (-51606) := Fast.checkedFast (by decide +kernel)
private theorem t424363_424364 : SumOk 7685154 130121 2772 1153 192 22879 := Fast.checkedFast (by decide +kernel)
private theorem t424362_424364 : SumOk 7685154 130121 2772 961 384 (-28727) := join (v:=7685154) (i:=130121) (s:=2772) (a:=961) (n:=192) (m:=192) (z:=(-51606)) (w:=22879) t424362_424363 t424363_424364
private theorem t424360_424364 : SumOk 7685154 130121 2772 577 768 (-69941) := join (v:=7685154) (i:=130121) (s:=2772) (a:=577) (n:=384) (m:=384) (z:=(-41214)) (w:=(-28727)) t424360_424362 t424362_424364
private theorem t424357_424364 : SumOk 7685154 130121 2772 1 1344 8830 := join (v:=7685154) (i:=130121) (s:=2772) (a:=1) (n:=576) (m:=768) (z:=78771) (w:=(-69941)) t424357_424360 t424360_424364
private theorem t424364_424365 : SumOk 7685154 130121 2772 1345 192 (-1024) := Fast.checkedFast (by decide +kernel)
private theorem t424365_424366 : SumOk 7685154 130121 2772 1537 192 (-13531) := Fast.checkedFast (by decide +kernel)
private theorem t424364_424366 : SumOk 7685154 130121 2772 1345 384 (-14555) := join (v:=7685154) (i:=130121) (s:=2772) (a:=1345) (n:=192) (m:=192) (z:=(-1024)) (w:=(-13531)) t424364_424365 t424365_424366
private theorem t424366_424367 : SumOk 7685154 130121 2772 1729 192 2068 := Fast.checkedFast (by decide +kernel)
private theorem t424367_424368 : SumOk 7685154 130121 2772 1921 192 5373 := Fast.checkedFast (by decide +kernel)
private theorem t424366_424368 : SumOk 7685154 130121 2772 1729 384 7441 := join (v:=7685154) (i:=130121) (s:=2772) (a:=1729) (n:=192) (m:=192) (z:=2068) (w:=5373) t424366_424367 t424367_424368
private theorem t424364_424368 : SumOk 7685154 130121 2772 1345 768 (-7114) := join (v:=7685154) (i:=130121) (s:=2772) (a:=1345) (n:=384) (m:=384) (z:=(-14555)) (w:=7441) t424364_424366 t424366_424368
private theorem t424368_424369 : SumOk 7685154 130121 2772 2113 192 1065 := Fast.checkedFast (by decide +kernel)
private theorem t424369_424370 : SumOk 7685154 130121 2772 2305 192 644 := Fast.checkedFast (by decide +kernel)
private theorem t424368_424370 : SumOk 7685154 130121 2772 2113 384 1709 := join (v:=7685154) (i:=130121) (s:=2772) (a:=2113) (n:=192) (m:=192) (z:=1065) (w:=644) t424368_424369 t424369_424370
private theorem t424370_424371 : SumOk 7685154 130121 2772 2497 192 (-620) := Fast.checkedFast (by decide +kernel)
private theorem t424371_424372 : SumOk 7685154 130121 2772 2689 84 (-2804) := Fast.checkedFast (by decide +kernel)
private theorem t424370_424372 : SumOk 7685154 130121 2772 2497 276 (-3424) := join (v:=7685154) (i:=130121) (s:=2772) (a:=2497) (n:=192) (m:=84) (z:=(-620)) (w:=(-2804)) t424370_424371 t424371_424372
private theorem t424368_424372 : SumOk 7685154 130121 2772 2113 660 (-1715) := join (v:=7685154) (i:=130121) (s:=2772) (a:=2113) (n:=384) (m:=276) (z:=1709) (w:=(-3424)) t424368_424370 t424370_424372
private theorem t424364_424372 : SumOk 7685154 130121 2772 1345 1428 (-8829) := join (v:=7685154) (i:=130121) (s:=2772) (a:=1345) (n:=768) (m:=660) (z:=(-7114)) (w:=(-1715)) t424364_424368 t424368_424372
private theorem t424357_424372 : SumOk 7685154 130121 2772 1 2772 1 := join (v:=7685154) (i:=130121) (s:=2772) (a:=1) (n:=1344) (m:=1428) (z:=8830) (w:=(-8829)) t424357_424364 t424364_424372
public theorem p3 : SumOk 7685154 130121 2772 1 2772 1 := t424357_424372
private theorem t424372_424373 : SumOk 7684800 130127 2772 1 192 (-105638) := Fast.checkedFast (by decide +kernel)
private theorem t424373_424374 : SumOk 7684800 130127 2772 193 192 111762 := Fast.checkedFast (by decide +kernel)
private theorem t424374_424375 : SumOk 7684800 130127 2772 385 192 72620 := Fast.checkedFast (by decide +kernel)
private theorem t424373_424375 : SumOk 7684800 130127 2772 193 384 184382 := join (v:=7684800) (i:=130127) (s:=2772) (a:=193) (n:=192) (m:=192) (z:=111762) (w:=72620) t424373_424374 t424374_424375
private theorem t424372_424375 : SumOk 7684800 130127 2772 1 576 78744 := join (v:=7684800) (i:=130127) (s:=2772) (a:=1) (n:=192) (m:=384) (z:=(-105638)) (w:=184382) t424372_424373 t424373_424375
private theorem t424375_424376 : SumOk 7684800 130127 2772 577 192 (-77429) := Fast.checkedFast (by decide +kernel)
private theorem t424376_424377 : SumOk 7684800 130127 2772 769 192 36227 := Fast.checkedFast (by decide +kernel)
private theorem t424375_424377 : SumOk 7684800 130127 2772 577 384 (-41202) := join (v:=7684800) (i:=130127) (s:=2772) (a:=577) (n:=192) (m:=192) (z:=(-77429)) (w:=36227) t424375_424376 t424376_424377
private theorem t424377_424378 : SumOk 7684800 130127 2772 961 192 (-51603) := Fast.checkedFast (by decide +kernel)
private theorem t424378_424379 : SumOk 7684800 130127 2772 1153 192 22890 := Fast.checkedFast (by decide +kernel)
private theorem t424377_424379 : SumOk 7684800 130127 2772 961 384 (-28713) := join (v:=7684800) (i:=130127) (s:=2772) (a:=961) (n:=192) (m:=192) (z:=(-51603)) (w:=22890) t424377_424378 t424378_424379
private theorem t424375_424379 : SumOk 7684800 130127 2772 577 768 (-69915) := join (v:=7684800) (i:=130127) (s:=2772) (a:=577) (n:=384) (m:=384) (z:=(-41202)) (w:=(-28713)) t424375_424377 t424377_424379
private theorem t424372_424379 : SumOk 7684800 130127 2772 1 1344 8829 := join (v:=7684800) (i:=130127) (s:=2772) (a:=1) (n:=576) (m:=768) (z:=78744) (w:=(-69915)) t424372_424375 t424375_424379
private theorem t424379_424380 : SumOk 7684800 130127 2772 1345 192 (-1012) := Fast.checkedFast (by decide +kernel)
private theorem t424380_424381 : SumOk 7684800 130127 2772 1537 192 (-13532) := Fast.checkedFast (by decide +kernel)
private theorem t424379_424381 : SumOk 7684800 130127 2772 1345 384 (-14544) := join (v:=7684800) (i:=130127) (s:=2772) (a:=1345) (n:=192) (m:=192) (z:=(-1012)) (w:=(-13532)) t424379_424380 t424380_424381
private theorem t424381_424382 : SumOk 7684800 130127 2772 1729 192 2066 := Fast.checkedFast (by decide +kernel)
private theorem t424382_424383 : SumOk 7684800 130127 2772 1921 192 5378 := Fast.checkedFast (by decide +kernel)
private theorem t424381_424383 : SumOk 7684800 130127 2772 1729 384 7444 := join (v:=7684800) (i:=130127) (s:=2772) (a:=1729) (n:=192) (m:=192) (z:=2066) (w:=5378) t424381_424382 t424382_424383
private theorem t424379_424383 : SumOk 7684800 130127 2772 1345 768 (-7100) := join (v:=7684800) (i:=130127) (s:=2772) (a:=1345) (n:=384) (m:=384) (z:=(-14544)) (w:=7444) t424379_424381 t424381_424383
private theorem t424383_424384 : SumOk 7684800 130127 2772 2113 192 1074 := Fast.checkedFast (by decide +kernel)
private theorem t424384_424385 : SumOk 7684800 130127 2772 2305 192 634 := Fast.checkedFast (by decide +kernel)
private theorem t424383_424385 : SumOk 7684800 130127 2772 2113 384 1708 := join (v:=7684800) (i:=130127) (s:=2772) (a:=2113) (n:=192) (m:=192) (z:=1074) (w:=634) t424383_424384 t424384_424385
private theorem t424385_424386 : SumOk 7684800 130127 2772 2497 192 (-629) := Fast.checkedFast (by decide +kernel)
private theorem t424386_424387 : SumOk 7684800 130127 2772 2689 84 (-2807) := Fast.checkedFast (by decide +kernel)
private theorem t424385_424387 : SumOk 7684800 130127 2772 2497 276 (-3436) := join (v:=7684800) (i:=130127) (s:=2772) (a:=2497) (n:=192) (m:=84) (z:=(-629)) (w:=(-2807)) t424385_424386 t424386_424387
private theorem t424383_424387 : SumOk 7684800 130127 2772 2113 660 (-1728) := join (v:=7684800) (i:=130127) (s:=2772) (a:=2113) (n:=384) (m:=276) (z:=1708) (w:=(-3436)) t424383_424385 t424385_424387
private theorem t424379_424387 : SumOk 7684800 130127 2772 1345 1428 (-8828) := join (v:=7684800) (i:=130127) (s:=2772) (a:=1345) (n:=768) (m:=660) (z:=(-7100)) (w:=(-1728)) t424379_424383 t424383_424387
private theorem t424372_424387 : SumOk 7684800 130127 2772 1 2772 1 := join (v:=7684800) (i:=130127) (s:=2772) (a:=1) (n:=1344) (m:=1428) (z:=8829) (w:=(-8828)) t424372_424379 t424379_424387
public theorem p4 : SumOk 7684800 130127 2772 1 2772 1 := t424372_424387
private theorem t424387_424388 : SumOk 7683619 130147 2771 1 192 (-105622) := Fast.checkedFast (by decide +kernel)
private theorem t424388_424389 : SumOk 7683619 130147 2771 193 192 111765 := Fast.checkedFast (by decide +kernel)
private theorem t424389_424390 : SumOk 7683619 130147 2771 385 192 72601 := Fast.checkedFast (by decide +kernel)
private theorem t424388_424390 : SumOk 7683619 130147 2771 193 384 184366 := join (v:=7683619) (i:=130147) (s:=2771) (a:=193) (n:=192) (m:=192) (z:=111765) (w:=72601) t424388_424389 t424389_424390
private theorem t424387_424390 : SumOk 7683619 130147 2771 1 576 78744 := join (v:=7683619) (i:=130147) (s:=2771) (a:=1) (n:=192) (m:=384) (z:=(-105622)) (w:=184366) t424387_424388 t424388_424390
private theorem t424390_424391 : SumOk 7683619 130147 2771 577 192 (-77432) := Fast.checkedFast (by decide +kernel)
private theorem t424391_424392 : SumOk 7683619 130147 2771 769 192 36221 := Fast.checkedFast (by decide +kernel)
private theorem t424390_424392 : SumOk 7683619 130147 2771 577 384 (-41211) := join (v:=7683619) (i:=130147) (s:=2771) (a:=577) (n:=192) (m:=192) (z:=(-77432)) (w:=36221) t424390_424391 t424391_424392
private theorem t424392_424393 : SumOk 7683619 130147 2771 961 192 (-51607) := Fast.checkedFast (by decide +kernel)
private theorem t424393_424394 : SumOk 7683619 130147 2771 1153 192 22904 := Fast.checkedFast (by decide +kernel)
private theorem t424392_424394 : SumOk 7683619 130147 2771 961 384 (-28703) := join (v:=7683619) (i:=130147) (s:=2771) (a:=961) (n:=192) (m:=192) (z:=(-51607)) (w:=22904) t424392_424393 t424393_424394
private theorem t424390_424394 : SumOk 7683619 130147 2771 577 768 (-69914) := join (v:=7683619) (i:=130147) (s:=2771) (a:=577) (n:=384) (m:=384) (z:=(-41211)) (w:=(-28703)) t424390_424392 t424392_424394
private theorem t424387_424394 : SumOk 7683619 130147 2771 1 1344 8830 := join (v:=7683619) (i:=130147) (s:=2771) (a:=1) (n:=576) (m:=768) (z:=78744) (w:=(-69914)) t424387_424390 t424390_424394
private theorem t424394_424395 : SumOk 7683619 130147 2771 1345 192 (-1022) := Fast.checkedFast (by decide +kernel)
private theorem t424395_424396 : SumOk 7683619 130147 2771 1537 192 (-13524) := Fast.checkedFast (by decide +kernel)
private theorem t424394_424396 : SumOk 7683619 130147 2771 1345 384 (-14546) := join (v:=7683619) (i:=130147) (s:=2771) (a:=1345) (n:=192) (m:=192) (z:=(-1022)) (w:=(-13524)) t424394_424395 t424395_424396
private theorem t424396_424397 : SumOk 7683619 130147 2771 1729 192 2074 := Fast.checkedFast (by decide +kernel)
private theorem t424397_424398 : SumOk 7683619 130147 2771 1921 192 5372 := Fast.checkedFast (by decide +kernel)
private theorem t424396_424398 : SumOk 7683619 130147 2771 1729 384 7446 := join (v:=7683619) (i:=130147) (s:=2771) (a:=1729) (n:=192) (m:=192) (z:=2074) (w:=5372) t424396_424397 t424397_424398
private theorem t424394_424398 : SumOk 7683619 130147 2771 1345 768 (-7100) := join (v:=7683619) (i:=130147) (s:=2771) (a:=1345) (n:=384) (m:=384) (z:=(-14546)) (w:=7446) t424394_424396 t424396_424398
private theorem t424398_424399 : SumOk 7683619 130147 2771 2113 192 1077 := Fast.checkedFast (by decide +kernel)
private theorem t424399_424400 : SumOk 7683619 130147 2771 2305 192 632 := Fast.checkedFast (by decide +kernel)
private theorem t424398_424400 : SumOk 7683619 130147 2771 2113 384 1709 := join (v:=7683619) (i:=130147) (s:=2771) (a:=2113) (n:=192) (m:=192) (z:=1077) (w:=632) t424398_424399 t424399_424400
private theorem t424400_424401 : SumOk 7683619 130147 2771 2497 192 (-641) := Fast.checkedFast (by decide +kernel)
private theorem t424401_424402 : SumOk 7683619 130147 2771 2689 83 (-2797) := Fast.checkedFast (by decide +kernel)
private theorem t424400_424402 : SumOk 7683619 130147 2771 2497 275 (-3438) := join (v:=7683619) (i:=130147) (s:=2771) (a:=2497) (n:=192) (m:=83) (z:=(-641)) (w:=(-2797)) t424400_424401 t424401_424402
private theorem t424398_424402 : SumOk 7683619 130147 2771 2113 659 (-1729) := join (v:=7683619) (i:=130147) (s:=2771) (a:=2113) (n:=384) (m:=275) (z:=1709) (w:=(-3438)) t424398_424400 t424400_424402
private theorem t424394_424402 : SumOk 7683619 130147 2771 1345 1427 (-8829) := join (v:=7683619) (i:=130147) (s:=2771) (a:=1345) (n:=768) (m:=659) (z:=(-7100)) (w:=(-1729)) t424394_424398 t424398_424402
private theorem t424387_424402 : SumOk 7683619 130147 2771 1 2771 1 := join (v:=7683619) (i:=130147) (s:=2771) (a:=1) (n:=1344) (m:=1427) (z:=8830) (w:=(-8829)) t424387_424394 t424394_424402
public theorem p5 : SumOk 7683619 130147 2771 1 2771 1 := t424387_424402
private theorem t424402_424403 : SumOk 7682202 130171 2771 1 192 (-105603) := Fast.checkedFast (by decide +kernel)
private theorem t424403_424404 : SumOk 7682202 130171 2771 193 192 111782 := Fast.checkedFast (by decide +kernel)
private theorem t424404_424405 : SumOk 7682202 130171 2771 385 192 72566 := Fast.checkedFast (by decide +kernel)
private theorem t424403_424405 : SumOk 7682202 130171 2771 193 384 184348 := join (v:=7682202) (i:=130171) (s:=2771) (a:=193) (n:=192) (m:=192) (z:=111782) (w:=72566) t424403_424404 t424404_424405
private theorem t424402_424405 : SumOk 7682202 130171 2771 1 576 78745 := join (v:=7682202) (i:=130171) (s:=2771) (a:=1) (n:=192) (m:=384) (z:=(-105603)) (w:=184348) t424402_424403 t424403_424405
private theorem t424405_424406 : SumOk 7682202 130171 2771 577 192 (-77424) := Fast.checkedFast (by decide +kernel)
private theorem t424406_424407 : SumOk 7682202 130171 2771 769 192 36218 := Fast.checkedFast (by decide +kernel)
private theorem t424405_424407 : SumOk 7682202 130171 2771 577 384 (-41206) := join (v:=7682202) (i:=130171) (s:=2771) (a:=577) (n:=192) (m:=192) (z:=(-77424)) (w:=36218) t424405_424406 t424406_424407
private theorem t424407_424408 : SumOk 7682202 130171 2771 961 192 (-51592) := Fast.checkedFast (by decide +kernel)
private theorem t424408_424409 : SumOk 7682202 130171 2771 1153 192 22874 := Fast.checkedFast (by decide +kernel)
private theorem t424407_424409 : SumOk 7682202 130171 2771 961 384 (-28718) := join (v:=7682202) (i:=130171) (s:=2771) (a:=961) (n:=192) (m:=192) (z:=(-51592)) (w:=22874) t424407_424408 t424408_424409
private theorem t424405_424409 : SumOk 7682202 130171 2771 577 768 (-69924) := join (v:=7682202) (i:=130171) (s:=2771) (a:=577) (n:=384) (m:=384) (z:=(-41206)) (w:=(-28718)) t424405_424407 t424407_424409
private theorem t424402_424409 : SumOk 7682202 130171 2771 1 1344 8821 := join (v:=7682202) (i:=130171) (s:=2771) (a:=1) (n:=576) (m:=768) (z:=78745) (w:=(-69924)) t424402_424405 t424405_424409
private theorem t424409_424410 : SumOk 7682202 130171 2771 1345 192 (-1017) := Fast.checkedFast (by decide +kernel)
private theorem t424410_424411 : SumOk 7682202 130171 2771 1537 192 (-13518) := Fast.checkedFast (by decide +kernel)
private theorem t424409_424411 : SumOk 7682202 130171 2771 1345 384 (-14535) := join (v:=7682202) (i:=130171) (s:=2771) (a:=1345) (n:=192) (m:=192) (z:=(-1017)) (w:=(-13518)) t424409_424410 t424410_424411
private theorem t424411_424412 : SumOk 7682202 130171 2771 1729 192 2067 := Fast.checkedFast (by decide +kernel)
private theorem t424412_424413 : SumOk 7682202 130171 2771 1921 192 5364 := Fast.checkedFast (by decide +kernel)
private theorem t424411_424413 : SumOk 7682202 130171 2771 1729 384 7431 := join (v:=7682202) (i:=130171) (s:=2771) (a:=1729) (n:=192) (m:=192) (z:=2067) (w:=5364) t424411_424412 t424412_424413
private theorem t424409_424413 : SumOk 7682202 130171 2771 1345 768 (-7104) := join (v:=7682202) (i:=130171) (s:=2771) (a:=1345) (n:=384) (m:=384) (z:=(-14535)) (w:=7431) t424409_424411 t424411_424413
private theorem t424413_424414 : SumOk 7682202 130171 2771 2113 192 1094 := Fast.checkedFast (by decide +kernel)
private theorem t424414_424415 : SumOk 7682202 130171 2771 2305 192 617 := Fast.checkedFast (by decide +kernel)
private theorem t424413_424415 : SumOk 7682202 130171 2771 2113 384 1711 := join (v:=7682202) (i:=130171) (s:=2771) (a:=2113) (n:=192) (m:=192) (z:=1094) (w:=617) t424413_424414 t424414_424415
private theorem t424415_424416 : SumOk 7682202 130171 2771 2497 192 (-645) := Fast.checkedFast (by decide +kernel)
private theorem t424416_424417 : SumOk 7682202 130171 2771 2689 83 (-2782) := Fast.checkedFast (by decide +kernel)
private theorem t424415_424417 : SumOk 7682202 130171 2771 2497 275 (-3427) := join (v:=7682202) (i:=130171) (s:=2771) (a:=2497) (n:=192) (m:=83) (z:=(-645)) (w:=(-2782)) t424415_424416 t424416_424417
private theorem t424413_424417 : SumOk 7682202 130171 2771 2113 659 (-1716) := join (v:=7682202) (i:=130171) (s:=2771) (a:=2113) (n:=384) (m:=275) (z:=1711) (w:=(-3427)) t424413_424415 t424415_424417
private theorem t424409_424417 : SumOk 7682202 130171 2771 1345 1427 (-8820) := join (v:=7682202) (i:=130171) (s:=2771) (a:=1345) (n:=768) (m:=659) (z:=(-7104)) (w:=(-1716)) t424409_424413 t424413_424417
private theorem t424402_424417 : SumOk 7682202 130171 2771 1 2771 1 := join (v:=7682202) (i:=130171) (s:=2771) (a:=1) (n:=1344) (m:=1427) (z:=8821) (w:=(-8820)) t424402_424409 t424409_424417
public theorem p6 : SumOk 7682202 130171 2771 1 2771 1 := t424402_424417
private theorem t424417_424418 : SumOk 7681494 130183 2771 1 192 (-105590) := Fast.checkedFast (by decide +kernel)
private theorem t424418_424419 : SumOk 7681494 130183 2771 193 192 111787 := Fast.checkedFast (by decide +kernel)
private theorem t424419_424420 : SumOk 7681494 130183 2771 385 192 72560 := Fast.checkedFast (by decide +kernel)
private theorem t424418_424420 : SumOk 7681494 130183 2771 193 384 184347 := join (v:=7681494) (i:=130183) (s:=2771) (a:=193) (n:=192) (m:=192) (z:=111787) (w:=72560) t424418_424419 t424419_424420
private theorem t424417_424420 : SumOk 7681494 130183 2771 1 576 78757 := join (v:=7681494) (i:=130183) (s:=2771) (a:=1) (n:=192) (m:=384) (z:=(-105590)) (w:=184347) t424417_424418 t424418_424420
private theorem t424420_424421 : SumOk 7681494 130183 2771 577 192 (-77423) := Fast.checkedFast (by decide +kernel)
private theorem t424421_424422 : SumOk 7681494 130183 2771 769 192 36200 := Fast.checkedFast (by decide +kernel)
private theorem t424420_424422 : SumOk 7681494 130183 2771 577 384 (-41223) := join (v:=7681494) (i:=130183) (s:=2771) (a:=577) (n:=192) (m:=192) (z:=(-77423)) (w:=36200) t424420_424421 t424421_424422
private theorem t424422_424423 : SumOk 7681494 130183 2771 961 192 (-51585) := Fast.checkedFast (by decide +kernel)
private theorem t424423_424424 : SumOk 7681494 130183 2771 1153 192 22870 := Fast.checkedFast (by decide +kernel)
private theorem t424422_424424 : SumOk 7681494 130183 2771 961 384 (-28715) := join (v:=7681494) (i:=130183) (s:=2771) (a:=961) (n:=192) (m:=192) (z:=(-51585)) (w:=22870) t424422_424423 t424423_424424
private theorem t424420_424424 : SumOk 7681494 130183 2771 577 768 (-69938) := join (v:=7681494) (i:=130183) (s:=2771) (a:=577) (n:=384) (m:=384) (z:=(-41223)) (w:=(-28715)) t424420_424422 t424422_424424
private theorem t424417_424424 : SumOk 7681494 130183 2771 1 1344 8819 := join (v:=7681494) (i:=130183) (s:=2771) (a:=1) (n:=576) (m:=768) (z:=78757) (w:=(-69938)) t424417_424420 t424420_424424
private theorem t424424_424425 : SumOk 7681494 130183 2771 1345 192 (-1007) := Fast.checkedFast (by decide +kernel)
private theorem t424425_424426 : SumOk 7681494 130183 2771 1537 192 (-13522) := Fast.checkedFast (by decide +kernel)
private theorem t424424_424426 : SumOk 7681494 130183 2771 1345 384 (-14529) := join (v:=7681494) (i:=130183) (s:=2771) (a:=1345) (n:=192) (m:=192) (z:=(-1007)) (w:=(-13522)) t424424_424425 t424425_424426
private theorem t424426_424427 : SumOk 7681494 130183 2771 1729 192 2063 := Fast.checkedFast (by decide +kernel)
private theorem t424427_424428 : SumOk 7681494 130183 2771 1921 192 5370 := Fast.checkedFast (by decide +kernel)
private theorem t424426_424428 : SumOk 7681494 130183 2771 1729 384 7433 := join (v:=7681494) (i:=130183) (s:=2771) (a:=1729) (n:=192) (m:=192) (z:=2063) (w:=5370) t424426_424427 t424427_424428
private theorem t424424_424428 : SumOk 7681494 130183 2771 1345 768 (-7096) := join (v:=7681494) (i:=130183) (s:=2771) (a:=1345) (n:=384) (m:=384) (z:=(-14529)) (w:=7433) t424424_424426 t424426_424428
private theorem t424428_424429 : SumOk 7681494 130183 2771 2113 192 1097 := Fast.checkedFast (by decide +kernel)
private theorem t424429_424430 : SumOk 7681494 130183 2771 2305 192 620 := Fast.checkedFast (by decide +kernel)
private theorem t424428_424430 : SumOk 7681494 130183 2771 2113 384 1717 := join (v:=7681494) (i:=130183) (s:=2771) (a:=2113) (n:=192) (m:=192) (z:=1097) (w:=620) t424428_424429 t424429_424430
private theorem t424430_424431 : SumOk 7681494 130183 2771 2497 192 (-657) := Fast.checkedFast (by decide +kernel)
private theorem t424431_424432 : SumOk 7681494 130183 2771 2689 83 (-2782) := Fast.checkedFast (by decide +kernel)
private theorem t424430_424432 : SumOk 7681494 130183 2771 2497 275 (-3439) := join (v:=7681494) (i:=130183) (s:=2771) (a:=2497) (n:=192) (m:=83) (z:=(-657)) (w:=(-2782)) t424430_424431 t424431_424432
private theorem t424428_424432 : SumOk 7681494 130183 2771 2113 659 (-1722) := join (v:=7681494) (i:=130183) (s:=2771) (a:=2113) (n:=384) (m:=275) (z:=1717) (w:=(-3439)) t424428_424430 t424430_424432
private theorem t424424_424432 : SumOk 7681494 130183 2771 1345 1427 (-8818) := join (v:=7681494) (i:=130183) (s:=2771) (a:=1345) (n:=768) (m:=659) (z:=(-7096)) (w:=(-1722)) t424424_424428 t424428_424432
private theorem t424417_424432 : SumOk 7681494 130183 2771 1 2771 1 := join (v:=7681494) (i:=130183) (s:=2771) (a:=1) (n:=1344) (m:=1427) (z:=8819) (w:=(-8818)) t424417_424424 t424424_424432
public theorem p7 : SumOk 7681494 130183 2771 1 2771 1 := t424417_424432
private theorem t424432_424433 : SumOk 7680550 130199 2771 1 192 (-105581) := Fast.checkedFast (by decide +kernel)
private theorem t424433_424434 : SumOk 7680550 130199 2771 193 192 111769 := Fast.checkedFast (by decide +kernel)
private theorem t424434_424435 : SumOk 7680550 130199 2771 385 192 72544 := Fast.checkedFast (by decide +kernel)
private theorem t424433_424435 : SumOk 7680550 130199 2771 193 384 184313 := join (v:=7680550) (i:=130199) (s:=2771) (a:=193) (n:=192) (m:=192) (z:=111769) (w:=72544) t424433_424434 t424434_424435
private theorem t424432_424435 : SumOk 7680550 130199 2771 1 576 78732 := join (v:=7680550) (i:=130199) (s:=2771) (a:=1) (n:=192) (m:=384) (z:=(-105581)) (w:=184313) t424432_424433 t424433_424435
private theorem t424435_424436 : SumOk 7680550 130199 2771 577 192 (-77412) := Fast.checkedFast (by decide +kernel)
private theorem t424436_424437 : SumOk 7680550 130199 2771 769 192 36203 := Fast.checkedFast (by decide +kernel)
private theorem t424435_424437 : SumOk 7680550 130199 2771 577 384 (-41209) := join (v:=7680550) (i:=130199) (s:=2771) (a:=577) (n:=192) (m:=192) (z:=(-77412)) (w:=36203) t424435_424436 t424436_424437
private theorem t424437_424438 : SumOk 7680550 130199 2771 961 192 (-51567) := Fast.checkedFast (by decide +kernel)
private theorem t424438_424439 : SumOk 7680550 130199 2771 1153 192 22882 := Fast.checkedFast (by decide +kernel)
private theorem t424437_424439 : SumOk 7680550 130199 2771 961 384 (-28685) := join (v:=7680550) (i:=130199) (s:=2771) (a:=961) (n:=192) (m:=192) (z:=(-51567)) (w:=22882) t424437_424438 t424438_424439
private theorem t424435_424439 : SumOk 7680550 130199 2771 577 768 (-69894) := join (v:=7680550) (i:=130199) (s:=2771) (a:=577) (n:=384) (m:=384) (z:=(-41209)) (w:=(-28685)) t424435_424437 t424437_424439
private theorem t424432_424439 : SumOk 7680550 130199 2771 1 1344 8838 := join (v:=7680550) (i:=130199) (s:=2771) (a:=1) (n:=576) (m:=768) (z:=78732) (w:=(-69894)) t424432_424435 t424435_424439
private theorem t424439_424440 : SumOk 7680550 130199 2771 1345 192 (-1016) := Fast.checkedFast (by decide +kernel)
private theorem t424440_424441 : SumOk 7680550 130199 2771 1537 192 (-13521) := Fast.checkedFast (by decide +kernel)
private theorem t424439_424441 : SumOk 7680550 130199 2771 1345 384 (-14537) := join (v:=7680550) (i:=130199) (s:=2771) (a:=1345) (n:=192) (m:=192) (z:=(-1016)) (w:=(-13521)) t424439_424440 t424440_424441
private theorem t424441_424442 : SumOk 7680550 130199 2771 1729 192 2058 := Fast.checkedFast (by decide +kernel)
private theorem t424442_424443 : SumOk 7680550 130199 2771 1921 192 5364 := Fast.checkedFast (by decide +kernel)
private theorem t424441_424443 : SumOk 7680550 130199 2771 1729 384 7422 := join (v:=7680550) (i:=130199) (s:=2771) (a:=1729) (n:=192) (m:=192) (z:=2058) (w:=5364) t424441_424442 t424442_424443
private theorem t424439_424443 : SumOk 7680550 130199 2771 1345 768 (-7115) := join (v:=7680550) (i:=130199) (s:=2771) (a:=1345) (n:=384) (m:=384) (z:=(-14537)) (w:=7422) t424439_424441 t424441_424443
private theorem t424443_424444 : SumOk 7680550 130199 2771 2113 192 1099 := Fast.checkedFast (by decide +kernel)
private theorem t424444_424445 : SumOk 7680550 130199 2771 2305 192 612 := Fast.checkedFast (by decide +kernel)
private theorem t424443_424445 : SumOk 7680550 130199 2771 2113 384 1711 := join (v:=7680550) (i:=130199) (s:=2771) (a:=2113) (n:=192) (m:=192) (z:=1099) (w:=612) t424443_424444 t424444_424445
private theorem t424445_424446 : SumOk 7680550 130199 2771 2497 192 (-669) := Fast.checkedFast (by decide +kernel)
private theorem t424446_424447 : SumOk 7680550 130199 2771 2689 83 (-2764) := Fast.checkedFast (by decide +kernel)
private theorem t424445_424447 : SumOk 7680550 130199 2771 2497 275 (-3433) := join (v:=7680550) (i:=130199) (s:=2771) (a:=2497) (n:=192) (m:=83) (z:=(-669)) (w:=(-2764)) t424445_424446 t424446_424447
private theorem t424443_424447 : SumOk 7680550 130199 2771 2113 659 (-1722) := join (v:=7680550) (i:=130199) (s:=2771) (a:=2113) (n:=384) (m:=275) (z:=1711) (w:=(-3433)) t424443_424445 t424445_424447
private theorem t424439_424447 : SumOk 7680550 130199 2771 1345 1427 (-8837) := join (v:=7680550) (i:=130199) (s:=2771) (a:=1345) (n:=768) (m:=659) (z:=(-7115)) (w:=(-1722)) t424439_424443 t424443_424447
private theorem t424432_424447 : SumOk 7680550 130199 2771 1 2771 1 := join (v:=7680550) (i:=130199) (s:=2771) (a:=1) (n:=1344) (m:=1427) (z:=8838) (w:=(-8837)) t424432_424439 t424439_424447
public theorem p8 : SumOk 7680550 130199 2771 1 2771 1 := t424432_424447
private theorem t424447_424448 : SumOk 7680432 130201 2771 1 192 (-105579) := Fast.checkedFast (by decide +kernel)
private theorem t424448_424449 : SumOk 7680432 130201 2771 193 192 111765 := Fast.checkedFast (by decide +kernel)
private theorem t424449_424450 : SumOk 7680432 130201 2771 385 192 72541 := Fast.checkedFast (by decide +kernel)
private theorem t424448_424450 : SumOk 7680432 130201 2771 193 384 184306 := join (v:=7680432) (i:=130201) (s:=2771) (a:=193) (n:=192) (m:=192) (z:=111765) (w:=72541) t424448_424449 t424449_424450
private theorem t424447_424450 : SumOk 7680432 130201 2771 1 576 78727 := join (v:=7680432) (i:=130201) (s:=2771) (a:=1) (n:=192) (m:=384) (z:=(-105579)) (w:=184306) t424447_424448 t424448_424450
private theorem t424450_424451 : SumOk 7680432 130201 2771 577 192 (-77418) := Fast.checkedFast (by decide +kernel)
private theorem t424451_424452 : SumOk 7680432 130201 2771 769 192 36207 := Fast.checkedFast (by decide +kernel)
private theorem t424450_424452 : SumOk 7680432 130201 2771 577 384 (-41211) := join (v:=7680432) (i:=130201) (s:=2771) (a:=577) (n:=192) (m:=192) (z:=(-77418)) (w:=36207) t424450_424451 t424451_424452
private theorem t424452_424453 : SumOk 7680432 130201 2771 961 192 (-51556) := Fast.checkedFast (by decide +kernel)
private theorem t424453_424454 : SumOk 7680432 130201 2771 1153 192 22880 := Fast.checkedFast (by decide +kernel)
private theorem t424452_424454 : SumOk 7680432 130201 2771 961 384 (-28676) := join (v:=7680432) (i:=130201) (s:=2771) (a:=961) (n:=192) (m:=192) (z:=(-51556)) (w:=22880) t424452_424453 t424453_424454
private theorem t424450_424454 : SumOk 7680432 130201 2771 577 768 (-69887) := join (v:=7680432) (i:=130201) (s:=2771) (a:=577) (n:=384) (m:=384) (z:=(-41211)) (w:=(-28676)) t424450_424452 t424452_424454
private theorem t424447_424454 : SumOk 7680432 130201 2771 1 1344 8840 := join (v:=7680432) (i:=130201) (s:=2771) (a:=1) (n:=576) (m:=768) (z:=78727) (w:=(-69887)) t424447_424450 t424450_424454
private theorem t424454_424455 : SumOk 7680432 130201 2771 1345 192 (-1013) := Fast.checkedFast (by decide +kernel)
private theorem t424455_424456 : SumOk 7680432 130201 2771 1537 192 (-13520) := Fast.checkedFast (by decide +kernel)
private theorem t424454_424456 : SumOk 7680432 130201 2771 1345 384 (-14533) := join (v:=7680432) (i:=130201) (s:=2771) (a:=1345) (n:=192) (m:=192) (z:=(-1013)) (w:=(-13520)) t424454_424455 t424455_424456
private theorem t424456_424457 : SumOk 7680432 130201 2771 1729 192 2058 := Fast.checkedFast (by decide +kernel)
private theorem t424457_424458 : SumOk 7680432 130201 2771 1921 192 5365 := Fast.checkedFast (by decide +kernel)
private theorem t424456_424458 : SumOk 7680432 130201 2771 1729 384 7423 := join (v:=7680432) (i:=130201) (s:=2771) (a:=1729) (n:=192) (m:=192) (z:=2058) (w:=5365) t424456_424457 t424457_424458
private theorem t424454_424458 : SumOk 7680432 130201 2771 1345 768 (-7110) := join (v:=7680432) (i:=130201) (s:=2771) (a:=1345) (n:=384) (m:=384) (z:=(-14533)) (w:=7423) t424454_424456 t424456_424458
private theorem t424458_424459 : SumOk 7680432 130201 2771 2113 192 1092 := Fast.checkedFast (by decide +kernel)
private theorem t424459_424460 : SumOk 7680432 130201 2771 2305 192 607 := Fast.checkedFast (by decide +kernel)
private theorem t424458_424460 : SumOk 7680432 130201 2771 2113 384 1699 := join (v:=7680432) (i:=130201) (s:=2771) (a:=2113) (n:=192) (m:=192) (z:=1092) (w:=607) t424458_424459 t424459_424460
private theorem t424460_424461 : SumOk 7680432 130201 2771 2497 192 (-664) := Fast.checkedFast (by decide +kernel)
private theorem t424461_424462 : SumOk 7680432 130201 2771 2689 83 (-2764) := Fast.checkedFast (by decide +kernel)
private theorem t424460_424462 : SumOk 7680432 130201 2771 2497 275 (-3428) := join (v:=7680432) (i:=130201) (s:=2771) (a:=2497) (n:=192) (m:=83) (z:=(-664)) (w:=(-2764)) t424460_424461 t424461_424462
private theorem t424458_424462 : SumOk 7680432 130201 2771 2113 659 (-1729) := join (v:=7680432) (i:=130201) (s:=2771) (a:=2113) (n:=384) (m:=275) (z:=1699) (w:=(-3428)) t424458_424460 t424460_424462
private theorem t424454_424462 : SumOk 7680432 130201 2771 1345 1427 (-8839) := join (v:=7680432) (i:=130201) (s:=2771) (a:=1345) (n:=768) (m:=659) (z:=(-7110)) (w:=(-1729)) t424454_424458 t424458_424462
private theorem t424447_424462 : SumOk 7680432 130201 2771 1 2771 1 := join (v:=7680432) (i:=130201) (s:=2771) (a:=1) (n:=1344) (m:=1427) (z:=8840) (w:=(-8839)) t424447_424454 t424454_424462
public theorem p9 : SumOk 7680432 130201 2771 1 2771 1 := t424447_424462
private theorem t424462_424463 : SumOk 7679842 130211 2771 1 192 (-105562) := Fast.checkedFast (by decide +kernel)
private theorem t424463_424464 : SumOk 7679842 130211 2771 193 192 111745 := Fast.checkedFast (by decide +kernel)
private theorem t424464_424465 : SumOk 7679842 130211 2771 385 192 72536 := Fast.checkedFast (by decide +kernel)
private theorem t424463_424465 : SumOk 7679842 130211 2771 193 384 184281 := join (v:=7679842) (i:=130211) (s:=2771) (a:=193) (n:=192) (m:=192) (z:=111745) (w:=72536) t424463_424464 t424464_424465
private theorem t424462_424465 : SumOk 7679842 130211 2771 1 576 78719 := join (v:=7679842) (i:=130211) (s:=2771) (a:=1) (n:=192) (m:=384) (z:=(-105562)) (w:=184281) t424462_424463 t424463_424465
private theorem t424465_424466 : SumOk 7679842 130211 2771 577 192 (-77400) := Fast.checkedFast (by decide +kernel)
private theorem t424466_424467 : SumOk 7679842 130211 2771 769 192 36184 := Fast.checkedFast (by decide +kernel)
private theorem t424465_424467 : SumOk 7679842 130211 2771 577 384 (-41216) := join (v:=7679842) (i:=130211) (s:=2771) (a:=577) (n:=192) (m:=192) (z:=(-77400)) (w:=36184) t424465_424466 t424466_424467
private theorem t424467_424468 : SumOk 7679842 130211 2771 961 192 (-51559) := Fast.checkedFast (by decide +kernel)
private theorem t424468_424469 : SumOk 7679842 130211 2771 1153 192 22878 := Fast.checkedFast (by decide +kernel)
private theorem t424467_424469 : SumOk 7679842 130211 2771 961 384 (-28681) := join (v:=7679842) (i:=130211) (s:=2771) (a:=961) (n:=192) (m:=192) (z:=(-51559)) (w:=22878) t424467_424468 t424468_424469
private theorem t424465_424469 : SumOk 7679842 130211 2771 577 768 (-69897) := join (v:=7679842) (i:=130211) (s:=2771) (a:=577) (n:=384) (m:=384) (z:=(-41216)) (w:=(-28681)) t424465_424467 t424467_424469
private theorem t424462_424469 : SumOk 7679842 130211 2771 1 1344 8822 := join (v:=7679842) (i:=130211) (s:=2771) (a:=1) (n:=576) (m:=768) (z:=78719) (w:=(-69897)) t424462_424465 t424465_424469
private theorem t424469_424470 : SumOk 7679842 130211 2771 1345 192 (-1017) := Fast.checkedFast (by decide +kernel)
private theorem t424470_424471 : SumOk 7679842 130211 2771 1537 192 (-13519) := Fast.checkedFast (by decide +kernel)
private theorem t424469_424471 : SumOk 7679842 130211 2771 1345 384 (-14536) := join (v:=7679842) (i:=130211) (s:=2771) (a:=1345) (n:=192) (m:=192) (z:=(-1017)) (w:=(-13519)) t424469_424470 t424470_424471
private theorem t424471_424472 : SumOk 7679842 130211 2771 1729 192 2061 := Fast.checkedFast (by decide +kernel)
private theorem t424472_424473 : SumOk 7679842 130211 2771 1921 192 5362 := Fast.checkedFast (by decide +kernel)
private theorem t424471_424473 : SumOk 7679842 130211 2771 1729 384 7423 := join (v:=7679842) (i:=130211) (s:=2771) (a:=1729) (n:=192) (m:=192) (z:=2061) (w:=5362) t424471_424472 t424472_424473
private theorem t424469_424473 : SumOk 7679842 130211 2771 1345 768 (-7113) := join (v:=7679842) (i:=130211) (s:=2771) (a:=1345) (n:=384) (m:=384) (z:=(-14536)) (w:=7423) t424469_424471 t424471_424473
private theorem t424473_424474 : SumOk 7679842 130211 2771 2113 192 1113 := Fast.checkedFast (by decide +kernel)
private theorem t424474_424475 : SumOk 7679842 130211 2771 2305 192 602 := Fast.checkedFast (by decide +kernel)
private theorem t424473_424475 : SumOk 7679842 130211 2771 2113 384 1715 := join (v:=7679842) (i:=130211) (s:=2771) (a:=2113) (n:=192) (m:=192) (z:=1113) (w:=602) t424473_424474 t424474_424475
private theorem t424475_424476 : SumOk 7679842 130211 2771 2497 192 (-666) := Fast.checkedFast (by decide +kernel)
private theorem t424476_424477 : SumOk 7679842 130211 2771 2689 83 (-2757) := Fast.checkedFast (by decide +kernel)
private theorem t424475_424477 : SumOk 7679842 130211 2771 2497 275 (-3423) := join (v:=7679842) (i:=130211) (s:=2771) (a:=2497) (n:=192) (m:=83) (z:=(-666)) (w:=(-2757)) t424475_424476 t424476_424477
private theorem t424473_424477 : SumOk 7679842 130211 2771 2113 659 (-1708) := join (v:=7679842) (i:=130211) (s:=2771) (a:=2113) (n:=384) (m:=275) (z:=1715) (w:=(-3423)) t424473_424475 t424475_424477
private theorem t424469_424477 : SumOk 7679842 130211 2771 1345 1427 (-8821) := join (v:=7679842) (i:=130211) (s:=2771) (a:=1345) (n:=768) (m:=659) (z:=(-7113)) (w:=(-1708)) t424469_424473 t424473_424477
private theorem t424462_424477 : SumOk 7679842 130211 2771 1 2771 1 := join (v:=7679842) (i:=130211) (s:=2771) (a:=1) (n:=1344) (m:=1427) (z:=8822) (w:=(-8821)) t424462_424469 t424469_424477
public theorem p10 : SumOk 7679842 130211 2771 1 2771 1 := t424462_424477
private theorem t424477_424478 : SumOk 7679135 130223 2771 1 192 (-105559) := Fast.checkedFast (by decide +kernel)
private theorem t424478_424479 : SumOk 7679135 130223 2771 193 192 111723 := Fast.checkedFast (by decide +kernel)
private theorem t424479_424480 : SumOk 7679135 130223 2771 385 192 72521 := Fast.checkedFast (by decide +kernel)
private theorem t424478_424480 : SumOk 7679135 130223 2771 193 384 184244 := join (v:=7679135) (i:=130223) (s:=2771) (a:=193) (n:=192) (m:=192) (z:=111723) (w:=72521) t424478_424479 t424479_424480
private theorem t424477_424480 : SumOk 7679135 130223 2771 1 576 78685 := join (v:=7679135) (i:=130223) (s:=2771) (a:=1) (n:=192) (m:=384) (z:=(-105559)) (w:=184244) t424477_424478 t424478_424480
private theorem t424480_424481 : SumOk 7679135 130223 2771 577 192 (-77390) := Fast.checkedFast (by decide +kernel)
private theorem t424481_424482 : SumOk 7679135 130223 2771 769 192 36184 := Fast.checkedFast (by decide +kernel)
private theorem t424480_424482 : SumOk 7679135 130223 2771 577 384 (-41206) := join (v:=7679135) (i:=130223) (s:=2771) (a:=577) (n:=192) (m:=192) (z:=(-77390)) (w:=36184) t424480_424481 t424481_424482
private theorem t424482_424483 : SumOk 7679135 130223 2771 961 192 (-51549) := Fast.checkedFast (by decide +kernel)
private theorem t424483_424484 : SumOk 7679135 130223 2771 1153 192 22878 := Fast.checkedFast (by decide +kernel)
private theorem t424482_424484 : SumOk 7679135 130223 2771 961 384 (-28671) := join (v:=7679135) (i:=130223) (s:=2771) (a:=961) (n:=192) (m:=192) (z:=(-51549)) (w:=22878) t424482_424483 t424483_424484
private theorem t424480_424484 : SumOk 7679135 130223 2771 577 768 (-69877) := join (v:=7679135) (i:=130223) (s:=2771) (a:=577) (n:=384) (m:=384) (z:=(-41206)) (w:=(-28671)) t424480_424482 t424482_424484
private theorem t424477_424484 : SumOk 7679135 130223 2771 1 1344 8808 := join (v:=7679135) (i:=130223) (s:=2771) (a:=1) (n:=576) (m:=768) (z:=78685) (w:=(-69877)) t424477_424480 t424480_424484
private theorem t424484_424485 : SumOk 7679135 130223 2771 1345 192 (-1020) := Fast.checkedFast (by decide +kernel)
private theorem t424485_424486 : SumOk 7679135 130223 2771 1537 192 (-13509) := Fast.checkedFast (by decide +kernel)
private theorem t424484_424486 : SumOk 7679135 130223 2771 1345 384 (-14529) := join (v:=7679135) (i:=130223) (s:=2771) (a:=1345) (n:=192) (m:=192) (z:=(-1020)) (w:=(-13509)) t424484_424485 t424485_424486
private theorem t424486_424487 : SumOk 7679135 130223 2771 1729 192 2068 := Fast.checkedFast (by decide +kernel)
private theorem t424487_424488 : SumOk 7679135 130223 2771 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t424486_424488 : SumOk 7679135 130223 2771 1729 384 7435 := join (v:=7679135) (i:=130223) (s:=2771) (a:=1729) (n:=192) (m:=192) (z:=2068) (w:=5367) t424486_424487 t424487_424488
private theorem t424484_424488 : SumOk 7679135 130223 2771 1345 768 (-7094) := join (v:=7679135) (i:=130223) (s:=2771) (a:=1345) (n:=384) (m:=384) (z:=(-14529)) (w:=7435) t424484_424486 t424486_424488
private theorem t424488_424489 : SumOk 7679135 130223 2771 2113 192 1114 := Fast.checkedFast (by decide +kernel)
private theorem t424489_424490 : SumOk 7679135 130223 2771 2305 192 604 := Fast.checkedFast (by decide +kernel)
private theorem t424488_424490 : SumOk 7679135 130223 2771 2113 384 1718 := join (v:=7679135) (i:=130223) (s:=2771) (a:=2113) (n:=192) (m:=192) (z:=1114) (w:=604) t424488_424489 t424489_424490
private theorem t424490_424491 : SumOk 7679135 130223 2771 2497 192 (-672) := Fast.checkedFast (by decide +kernel)
private theorem t424491_424492 : SumOk 7679135 130223 2771 2689 83 (-2759) := Fast.checkedFast (by decide +kernel)
private theorem t424490_424492 : SumOk 7679135 130223 2771 2497 275 (-3431) := join (v:=7679135) (i:=130223) (s:=2771) (a:=2497) (n:=192) (m:=83) (z:=(-672)) (w:=(-2759)) t424490_424491 t424491_424492
private theorem t424488_424492 : SumOk 7679135 130223 2771 2113 659 (-1713) := join (v:=7679135) (i:=130223) (s:=2771) (a:=2113) (n:=384) (m:=275) (z:=1718) (w:=(-3431)) t424488_424490 t424490_424492
private theorem t424484_424492 : SumOk 7679135 130223 2771 1345 1427 (-8807) := join (v:=7679135) (i:=130223) (s:=2771) (a:=1345) (n:=768) (m:=659) (z:=(-7094)) (w:=(-1713)) t424484_424488 t424488_424492
private theorem t424477_424492 : SumOk 7679135 130223 2771 1 2771 1 := join (v:=7679135) (i:=130223) (s:=2771) (a:=1) (n:=1344) (m:=1427) (z:=8808) (w:=(-8807)) t424477_424484 t424484_424492
public theorem p11 : SumOk 7679135 130223 2771 1 2771 1 := t424477_424492
private theorem t424492_424493 : SumOk 7678073 130241 2770 1 192 (-105580) := Fast.checkedFast (by decide +kernel)
private theorem t424493_424494 : SumOk 7678073 130241 2770 193 192 111746 := Fast.checkedFast (by decide +kernel)
private theorem t424494_424495 : SumOk 7678073 130241 2770 385 192 72532 := Fast.checkedFast (by decide +kernel)
private theorem t424493_424495 : SumOk 7678073 130241 2770 193 384 184278 := join (v:=7678073) (i:=130241) (s:=2770) (a:=193) (n:=192) (m:=192) (z:=111746) (w:=72532) t424493_424494 t424494_424495
private theorem t424492_424495 : SumOk 7678073 130241 2770 1 576 78698 := join (v:=7678073) (i:=130241) (s:=2770) (a:=1) (n:=192) (m:=384) (z:=(-105580)) (w:=184278) t424492_424493 t424493_424495
private theorem t424495_424496 : SumOk 7678073 130241 2770 577 192 (-77384) := Fast.checkedFast (by decide +kernel)
private theorem t424496_424497 : SumOk 7678073 130241 2770 769 192 36193 := Fast.checkedFast (by decide +kernel)
private theorem t424495_424497 : SumOk 7678073 130241 2770 577 384 (-41191) := join (v:=7678073) (i:=130241) (s:=2770) (a:=577) (n:=192) (m:=192) (z:=(-77384)) (w:=36193) t424495_424496 t424496_424497
private theorem t424497_424498 : SumOk 7678073 130241 2770 961 192 (-51553) := Fast.checkedFast (by decide +kernel)
private theorem t424498_424499 : SumOk 7678073 130241 2770 1153 192 22886 := Fast.checkedFast (by decide +kernel)
private theorem t424497_424499 : SumOk 7678073 130241 2770 961 384 (-28667) := join (v:=7678073) (i:=130241) (s:=2770) (a:=961) (n:=192) (m:=192) (z:=(-51553)) (w:=22886) t424497_424498 t424498_424499
private theorem t424495_424499 : SumOk 7678073 130241 2770 577 768 (-69858) := join (v:=7678073) (i:=130241) (s:=2770) (a:=577) (n:=384) (m:=384) (z:=(-41191)) (w:=(-28667)) t424495_424497 t424497_424499
private theorem t424492_424499 : SumOk 7678073 130241 2770 1 1344 8840 := join (v:=7678073) (i:=130241) (s:=2770) (a:=1) (n:=576) (m:=768) (z:=78698) (w:=(-69858)) t424492_424495 t424495_424499
private theorem t424499_424500 : SumOk 7678073 130241 2770 1345 192 (-1028) := Fast.checkedFast (by decide +kernel)
private theorem t424500_424501 : SumOk 7678073 130241 2770 1537 192 (-13518) := Fast.checkedFast (by decide +kernel)
private theorem t424499_424501 : SumOk 7678073 130241 2770 1345 384 (-14546) := join (v:=7678073) (i:=130241) (s:=2770) (a:=1345) (n:=192) (m:=192) (z:=(-1028)) (w:=(-13518)) t424499_424500 t424500_424501
private theorem t424501_424502 : SumOk 7678073 130241 2770 1729 192 2063 := Fast.checkedFast (by decide +kernel)
private theorem t424502_424503 : SumOk 7678073 130241 2770 1921 192 5359 := Fast.checkedFast (by decide +kernel)
private theorem t424501_424503 : SumOk 7678073 130241 2770 1729 384 7422 := join (v:=7678073) (i:=130241) (s:=2770) (a:=1729) (n:=192) (m:=192) (z:=2063) (w:=5359) t424501_424502 t424502_424503
private theorem t424499_424503 : SumOk 7678073 130241 2770 1345 768 (-7124) := join (v:=7678073) (i:=130241) (s:=2770) (a:=1345) (n:=384) (m:=384) (z:=(-14546)) (w:=7422) t424499_424501 t424501_424503
private theorem t424503_424504 : SumOk 7678073 130241 2770 2113 192 1117 := Fast.checkedFast (by decide +kernel)
private theorem t424504_424505 : SumOk 7678073 130241 2770 2305 192 601 := Fast.checkedFast (by decide +kernel)
private theorem t424503_424505 : SumOk 7678073 130241 2770 2113 384 1718 := join (v:=7678073) (i:=130241) (s:=2770) (a:=2113) (n:=192) (m:=192) (z:=1117) (w:=601) t424503_424504 t424504_424505
private theorem t424505_424506 : SumOk 7678073 130241 2770 2497 192 (-680) := Fast.checkedFast (by decide +kernel)
private theorem t424506_424507 : SumOk 7678073 130241 2770 2689 82 (-2753) := Fast.checkedFast (by decide +kernel)
private theorem t424505_424507 : SumOk 7678073 130241 2770 2497 274 (-3433) := join (v:=7678073) (i:=130241) (s:=2770) (a:=2497) (n:=192) (m:=82) (z:=(-680)) (w:=(-2753)) t424505_424506 t424506_424507
private theorem t424503_424507 : SumOk 7678073 130241 2770 2113 658 (-1715) := join (v:=7678073) (i:=130241) (s:=2770) (a:=2113) (n:=384) (m:=274) (z:=1718) (w:=(-3433)) t424503_424505 t424505_424507
private theorem t424499_424507 : SumOk 7678073 130241 2770 1345 1426 (-8839) := join (v:=7678073) (i:=130241) (s:=2770) (a:=1345) (n:=768) (m:=658) (z:=(-7124)) (w:=(-1715)) t424499_424503 t424503_424507
private theorem t424492_424507 : SumOk 7678073 130241 2770 1 2770 1 := join (v:=7678073) (i:=130241) (s:=2770) (a:=1) (n:=1344) (m:=1426) (z:=8840) (w:=(-8839)) t424492_424499 t424499_424507
public theorem p12 : SumOk 7678073 130241 2770 1 2770 1 := t424492_424507
private theorem t424507_424508 : SumOk 7677366 130253 2770 1 192 (-105535) := Fast.checkedFast (by decide +kernel)
private theorem t424508_424509 : SumOk 7677366 130253 2770 193 192 111714 := Fast.checkedFast (by decide +kernel)
private theorem t424509_424510 : SumOk 7677366 130253 2770 385 192 72502 := Fast.checkedFast (by decide +kernel)
private theorem t424508_424510 : SumOk 7677366 130253 2770 193 384 184216 := join (v:=7677366) (i:=130253) (s:=2770) (a:=193) (n:=192) (m:=192) (z:=111714) (w:=72502) t424508_424509 t424509_424510
private theorem t424507_424510 : SumOk 7677366 130253 2770 1 576 78681 := join (v:=7677366) (i:=130253) (s:=2770) (a:=1) (n:=192) (m:=384) (z:=(-105535)) (w:=184216) t424507_424508 t424508_424510
private theorem t424510_424511 : SumOk 7677366 130253 2770 577 192 (-77387) := Fast.checkedFast (by decide +kernel)
private theorem t424511_424512 : SumOk 7677366 130253 2770 769 192 36189 := Fast.checkedFast (by decide +kernel)
private theorem t424510_424512 : SumOk 7677366 130253 2770 577 384 (-41198) := join (v:=7677366) (i:=130253) (s:=2770) (a:=577) (n:=192) (m:=192) (z:=(-77387)) (w:=36189) t424510_424511 t424511_424512
private theorem t424512_424513 : SumOk 7677366 130253 2770 961 192 (-51558) := Fast.checkedFast (by decide +kernel)
private theorem t424513_424514 : SumOk 7677366 130253 2770 1153 192 22882 := Fast.checkedFast (by decide +kernel)
private theorem t424512_424514 : SumOk 7677366 130253 2770 961 384 (-28676) := join (v:=7677366) (i:=130253) (s:=2770) (a:=961) (n:=192) (m:=192) (z:=(-51558)) (w:=22882) t424512_424513 t424513_424514
private theorem t424510_424514 : SumOk 7677366 130253 2770 577 768 (-69874) := join (v:=7677366) (i:=130253) (s:=2770) (a:=577) (n:=384) (m:=384) (z:=(-41198)) (w:=(-28676)) t424510_424512 t424512_424514
private theorem t424507_424514 : SumOk 7677366 130253 2770 1 1344 8807 := join (v:=7677366) (i:=130253) (s:=2770) (a:=1) (n:=576) (m:=768) (z:=78681) (w:=(-69874)) t424507_424510 t424510_424514
private theorem t424514_424515 : SumOk 7677366 130253 2770 1345 192 (-1023) := Fast.checkedFast (by decide +kernel)
private theorem t424515_424516 : SumOk 7677366 130253 2770 1537 192 (-13510) := Fast.checkedFast (by decide +kernel)
private theorem t424514_424516 : SumOk 7677366 130253 2770 1345 384 (-14533) := join (v:=7677366) (i:=130253) (s:=2770) (a:=1345) (n:=192) (m:=192) (z:=(-1023)) (w:=(-13510)) t424514_424515 t424515_424516
private theorem t424516_424517 : SumOk 7677366 130253 2770 1729 192 2058 := Fast.checkedFast (by decide +kernel)
private theorem t424517_424518 : SumOk 7677366 130253 2770 1921 192 5374 := Fast.checkedFast (by decide +kernel)
private theorem t424516_424518 : SumOk 7677366 130253 2770 1729 384 7432 := join (v:=7677366) (i:=130253) (s:=2770) (a:=1729) (n:=192) (m:=192) (z:=2058) (w:=5374) t424516_424517 t424517_424518
private theorem t424514_424518 : SumOk 7677366 130253 2770 1345 768 (-7101) := join (v:=7677366) (i:=130253) (s:=2770) (a:=1345) (n:=384) (m:=384) (z:=(-14533)) (w:=7432) t424514_424516 t424516_424518
private theorem t424518_424519 : SumOk 7677366 130253 2770 2113 192 1133 := Fast.checkedFast (by decide +kernel)
private theorem t424519_424520 : SumOk 7677366 130253 2770 2305 192 578 := Fast.checkedFast (by decide +kernel)
private theorem t424518_424520 : SumOk 7677366 130253 2770 2113 384 1711 := join (v:=7677366) (i:=130253) (s:=2770) (a:=2113) (n:=192) (m:=192) (z:=1133) (w:=578) t424518_424519 t424519_424520
private theorem t424520_424521 : SumOk 7677366 130253 2770 2497 192 (-682) := Fast.checkedFast (by decide +kernel)
private theorem t424521_424522 : SumOk 7677366 130253 2770 2689 82 (-2734) := Fast.checkedFast (by decide +kernel)
private theorem t424520_424522 : SumOk 7677366 130253 2770 2497 274 (-3416) := join (v:=7677366) (i:=130253) (s:=2770) (a:=2497) (n:=192) (m:=82) (z:=(-682)) (w:=(-2734)) t424520_424521 t424521_424522
private theorem t424518_424522 : SumOk 7677366 130253 2770 2113 658 (-1705) := join (v:=7677366) (i:=130253) (s:=2770) (a:=2113) (n:=384) (m:=274) (z:=1711) (w:=(-3416)) t424518_424520 t424520_424522
private theorem t424514_424522 : SumOk 7677366 130253 2770 1345 1426 (-8806) := join (v:=7677366) (i:=130253) (s:=2770) (a:=1345) (n:=768) (m:=658) (z:=(-7101)) (w:=(-1705)) t424514_424518 t424518_424522
private theorem t424507_424522 : SumOk 7677366 130253 2770 1 2770 1 := join (v:=7677366) (i:=130253) (s:=2770) (a:=1) (n:=1344) (m:=1426) (z:=8807) (w:=(-8806)) t424507_424514 t424514_424522
public theorem p13 : SumOk 7677366 130253 2770 1 2770 1 := t424507_424522
private theorem t424522_424523 : SumOk 7677012 130259 2770 1 192 (-105539) := Fast.checkedFast (by decide +kernel)
private theorem t424523_424524 : SumOk 7677012 130259 2770 193 192 111713 := Fast.checkedFast (by decide +kernel)
private theorem t424524_424525 : SumOk 7677012 130259 2770 385 192 72500 := Fast.checkedFast (by decide +kernel)
private theorem t424523_424525 : SumOk 7677012 130259 2770 193 384 184213 := join (v:=7677012) (i:=130259) (s:=2770) (a:=193) (n:=192) (m:=192) (z:=111713) (w:=72500) t424523_424524 t424524_424525
private theorem t424522_424525 : SumOk 7677012 130259 2770 1 576 78674 := join (v:=7677012) (i:=130259) (s:=2770) (a:=1) (n:=192) (m:=384) (z:=(-105539)) (w:=184213) t424522_424523 t424523_424525
private theorem t424525_424526 : SumOk 7677012 130259 2770 577 192 (-77382) := Fast.checkedFast (by decide +kernel)
private theorem t424526_424527 : SumOk 7677012 130259 2770 769 192 36193 := Fast.checkedFast (by decide +kernel)
private theorem t424525_424527 : SumOk 7677012 130259 2770 577 384 (-41189) := join (v:=7677012) (i:=130259) (s:=2770) (a:=577) (n:=192) (m:=192) (z:=(-77382)) (w:=36193) t424525_424526 t424526_424527
private theorem t424527_424528 : SumOk 7677012 130259 2770 961 192 (-51549) := Fast.checkedFast (by decide +kernel)
private theorem t424528_424529 : SumOk 7677012 130259 2770 1153 192 22879 := Fast.checkedFast (by decide +kernel)
private theorem t424527_424529 : SumOk 7677012 130259 2770 961 384 (-28670) := join (v:=7677012) (i:=130259) (s:=2770) (a:=961) (n:=192) (m:=192) (z:=(-51549)) (w:=22879) t424527_424528 t424528_424529
private theorem t424525_424529 : SumOk 7677012 130259 2770 577 768 (-69859) := join (v:=7677012) (i:=130259) (s:=2770) (a:=577) (n:=384) (m:=384) (z:=(-41189)) (w:=(-28670)) t424525_424527 t424527_424529
private theorem t424522_424529 : SumOk 7677012 130259 2770 1 1344 8815 := join (v:=7677012) (i:=130259) (s:=2770) (a:=1) (n:=576) (m:=768) (z:=78674) (w:=(-69859)) t424522_424525 t424525_424529
private theorem t424529_424530 : SumOk 7677012 130259 2770 1345 192 (-1019) := Fast.checkedFast (by decide +kernel)
private theorem t424530_424531 : SumOk 7677012 130259 2770 1537 192 (-13519) := Fast.checkedFast (by decide +kernel)
private theorem t424529_424531 : SumOk 7677012 130259 2770 1345 384 (-14538) := join (v:=7677012) (i:=130259) (s:=2770) (a:=1345) (n:=192) (m:=192) (z:=(-1019)) (w:=(-13519)) t424529_424530 t424530_424531
private theorem t424531_424532 : SumOk 7677012 130259 2770 1729 192 2064 := Fast.checkedFast (by decide +kernel)
private theorem t424532_424533 : SumOk 7677012 130259 2770 1921 192 5370 := Fast.checkedFast (by decide +kernel)
private theorem t424531_424533 : SumOk 7677012 130259 2770 1729 384 7434 := join (v:=7677012) (i:=130259) (s:=2770) (a:=1729) (n:=192) (m:=192) (z:=2064) (w:=5370) t424531_424532 t424532_424533
private theorem t424529_424533 : SumOk 7677012 130259 2770 1345 768 (-7104) := join (v:=7677012) (i:=130259) (s:=2770) (a:=1345) (n:=384) (m:=384) (z:=(-14538)) (w:=7434) t424529_424531 t424531_424533
private theorem t424533_424534 : SumOk 7677012 130259 2770 2113 192 1127 := Fast.checkedFast (by decide +kernel)
private theorem t424534_424535 : SumOk 7677012 130259 2770 2305 192 581 := Fast.checkedFast (by decide +kernel)
private theorem t424533_424535 : SumOk 7677012 130259 2770 2113 384 1708 := join (v:=7677012) (i:=130259) (s:=2770) (a:=2113) (n:=192) (m:=192) (z:=1127) (w:=581) t424533_424534 t424534_424535
private theorem t424535_424536 : SumOk 7677012 130259 2770 2497 192 (-684) := Fast.checkedFast (by decide +kernel)
private theorem t424536_424537 : SumOk 7677012 130259 2770 2689 82 (-2734) := Fast.checkedFast (by decide +kernel)
private theorem t424535_424537 : SumOk 7677012 130259 2770 2497 274 (-3418) := join (v:=7677012) (i:=130259) (s:=2770) (a:=2497) (n:=192) (m:=82) (z:=(-684)) (w:=(-2734)) t424535_424536 t424536_424537
private theorem t424533_424537 : SumOk 7677012 130259 2770 2113 658 (-1710) := join (v:=7677012) (i:=130259) (s:=2770) (a:=2113) (n:=384) (m:=274) (z:=1708) (w:=(-3418)) t424533_424535 t424535_424537
private theorem t424529_424537 : SumOk 7677012 130259 2770 1345 1426 (-8814) := join (v:=7677012) (i:=130259) (s:=2770) (a:=1345) (n:=768) (m:=658) (z:=(-7104)) (w:=(-1710)) t424529_424533 t424533_424537
private theorem t424522_424537 : SumOk 7677012 130259 2770 1 2770 1 := join (v:=7677012) (i:=130259) (s:=2770) (a:=1) (n:=1344) (m:=1426) (z:=8815) (w:=(-8814)) t424522_424529 t424529_424537
public theorem p14 : SumOk 7677012 130259 2770 1 2770 1 := t424522_424537
private theorem t424537_424538 : SumOk 7676894 130261 2770 1 192 (-105521) := Fast.checkedFast (by decide +kernel)
private theorem t424538_424539 : SumOk 7676894 130261 2770 193 192 111703 := Fast.checkedFast (by decide +kernel)
private theorem t424539_424540 : SumOk 7676894 130261 2770 385 192 72507 := Fast.checkedFast (by decide +kernel)
private theorem t424538_424540 : SumOk 7676894 130261 2770 193 384 184210 := join (v:=7676894) (i:=130261) (s:=2770) (a:=193) (n:=192) (m:=192) (z:=111703) (w:=72507) t424538_424539 t424539_424540
private theorem t424537_424540 : SumOk 7676894 130261 2770 1 576 78689 := join (v:=7676894) (i:=130261) (s:=2770) (a:=1) (n:=192) (m:=384) (z:=(-105521)) (w:=184210) t424537_424538 t424538_424540
private theorem t424540_424541 : SumOk 7676894 130261 2770 577 192 (-77384) := Fast.checkedFast (by decide +kernel)
private theorem t424541_424542 : SumOk 7676894 130261 2770 769 192 36188 := Fast.checkedFast (by decide +kernel)
private theorem t424540_424542 : SumOk 7676894 130261 2770 577 384 (-41196) := join (v:=7676894) (i:=130261) (s:=2770) (a:=577) (n:=192) (m:=192) (z:=(-77384)) (w:=36188) t424540_424541 t424541_424542
private theorem t424542_424543 : SumOk 7676894 130261 2770 961 192 (-51550) := Fast.checkedFast (by decide +kernel)
private theorem t424543_424544 : SumOk 7676894 130261 2770 1153 192 22877 := Fast.checkedFast (by decide +kernel)
private theorem t424542_424544 : SumOk 7676894 130261 2770 961 384 (-28673) := join (v:=7676894) (i:=130261) (s:=2770) (a:=961) (n:=192) (m:=192) (z:=(-51550)) (w:=22877) t424542_424543 t424543_424544
private theorem t424540_424544 : SumOk 7676894 130261 2770 577 768 (-69869) := join (v:=7676894) (i:=130261) (s:=2770) (a:=577) (n:=384) (m:=384) (z:=(-41196)) (w:=(-28673)) t424540_424542 t424542_424544
private theorem t424537_424544 : SumOk 7676894 130261 2770 1 1344 8820 := join (v:=7676894) (i:=130261) (s:=2770) (a:=1) (n:=576) (m:=768) (z:=78689) (w:=(-69869)) t424537_424540 t424540_424544
private theorem t424544_424545 : SumOk 7676894 130261 2770 1345 192 (-1016) := Fast.checkedFast (by decide +kernel)
private theorem t424545_424546 : SumOk 7676894 130261 2770 1537 192 (-13524) := Fast.checkedFast (by decide +kernel)
private theorem t424544_424546 : SumOk 7676894 130261 2770 1345 384 (-14540) := join (v:=7676894) (i:=130261) (s:=2770) (a:=1345) (n:=192) (m:=192) (z:=(-1016)) (w:=(-13524)) t424544_424545 t424545_424546
private theorem t424546_424547 : SumOk 7676894 130261 2770 1729 192 2063 := Fast.checkedFast (by decide +kernel)
private theorem t424547_424548 : SumOk 7676894 130261 2770 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t424546_424548 : SumOk 7676894 130261 2770 1729 384 7430 := join (v:=7676894) (i:=130261) (s:=2770) (a:=1729) (n:=192) (m:=192) (z:=2063) (w:=5367) t424546_424547 t424547_424548
private theorem t424544_424548 : SumOk 7676894 130261 2770 1345 768 (-7110) := join (v:=7676894) (i:=130261) (s:=2770) (a:=1345) (n:=384) (m:=384) (z:=(-14540)) (w:=7430) t424544_424546 t424546_424548
private theorem t424548_424549 : SumOk 7676894 130261 2770 2113 192 1124 := Fast.checkedFast (by decide +kernel)
private theorem t424549_424550 : SumOk 7676894 130261 2770 2305 192 586 := Fast.checkedFast (by decide +kernel)
private theorem t424548_424550 : SumOk 7676894 130261 2770 2113 384 1710 := join (v:=7676894) (i:=130261) (s:=2770) (a:=2113) (n:=192) (m:=192) (z:=1124) (w:=586) t424548_424549 t424549_424550
private theorem t424550_424551 : SumOk 7676894 130261 2770 2497 192 (-685) := Fast.checkedFast (by decide +kernel)
private theorem t424551_424552 : SumOk 7676894 130261 2770 2689 82 (-2734) := Fast.checkedFast (by decide +kernel)
private theorem t424550_424552 : SumOk 7676894 130261 2770 2497 274 (-3419) := join (v:=7676894) (i:=130261) (s:=2770) (a:=2497) (n:=192) (m:=82) (z:=(-685)) (w:=(-2734)) t424550_424551 t424551_424552
private theorem t424548_424552 : SumOk 7676894 130261 2770 2113 658 (-1709) := join (v:=7676894) (i:=130261) (s:=2770) (a:=2113) (n:=384) (m:=274) (z:=1710) (w:=(-3419)) t424548_424550 t424550_424552
private theorem t424544_424552 : SumOk 7676894 130261 2770 1345 1426 (-8819) := join (v:=7676894) (i:=130261) (s:=2770) (a:=1345) (n:=768) (m:=658) (z:=(-7110)) (w:=(-1709)) t424544_424548 t424548_424552
private theorem t424537_424552 : SumOk 7676894 130261 2770 1 2770 1 := join (v:=7676894) (i:=130261) (s:=2770) (a:=1) (n:=1344) (m:=1426) (z:=8820) (w:=(-8819)) t424537_424544 t424544_424552
public theorem p15 : SumOk 7676894 130261 2770 1 2770 1 := t424537_424552
private theorem t424552_424553 : SumOk 7676541 130267 2770 1 192 (-105503) := Fast.checkedFast (by decide +kernel)
private theorem t424553_424554 : SumOk 7676541 130267 2770 193 192 111689 := Fast.checkedFast (by decide +kernel)
private theorem t424554_424555 : SumOk 7676541 130267 2770 385 192 72499 := Fast.checkedFast (by decide +kernel)
private theorem t424553_424555 : SumOk 7676541 130267 2770 193 384 184188 := join (v:=7676541) (i:=130267) (s:=2770) (a:=193) (n:=192) (m:=192) (z:=111689) (w:=72499) t424553_424554 t424554_424555
private theorem t424552_424555 : SumOk 7676541 130267 2770 1 576 78685 := join (v:=7676541) (i:=130267) (s:=2770) (a:=1) (n:=192) (m:=384) (z:=(-105503)) (w:=184188) t424552_424553 t424553_424555
private theorem t424555_424556 : SumOk 7676541 130267 2770 577 192 (-77369) := Fast.checkedFast (by decide +kernel)
private theorem t424556_424557 : SumOk 7676541 130267 2770 769 192 36195 := Fast.checkedFast (by decide +kernel)
private theorem t424555_424557 : SumOk 7676541 130267 2770 577 384 (-41174) := join (v:=7676541) (i:=130267) (s:=2770) (a:=577) (n:=192) (m:=192) (z:=(-77369)) (w:=36195) t424555_424556 t424556_424557
private theorem t424557_424558 : SumOk 7676541 130267 2770 961 192 (-51565) := Fast.checkedFast (by decide +kernel)
private theorem t424558_424559 : SumOk 7676541 130267 2770 1153 192 22869 := Fast.checkedFast (by decide +kernel)
private theorem t424557_424559 : SumOk 7676541 130267 2770 961 384 (-28696) := join (v:=7676541) (i:=130267) (s:=2770) (a:=961) (n:=192) (m:=192) (z:=(-51565)) (w:=22869) t424557_424558 t424558_424559
private theorem t424555_424559 : SumOk 7676541 130267 2770 577 768 (-69870) := join (v:=7676541) (i:=130267) (s:=2770) (a:=577) (n:=384) (m:=384) (z:=(-41174)) (w:=(-28696)) t424555_424557 t424557_424559
private theorem t424552_424559 : SumOk 7676541 130267 2770 1 1344 8815 := join (v:=7676541) (i:=130267) (s:=2770) (a:=1) (n:=576) (m:=768) (z:=78685) (w:=(-69870)) t424552_424555 t424555_424559
private theorem t424559_424560 : SumOk 7676541 130267 2770 1345 192 (-1011) := Fast.checkedFast (by decide +kernel)
private theorem t424560_424561 : SumOk 7676541 130267 2770 1537 192 (-13531) := Fast.checkedFast (by decide +kernel)
private theorem t424559_424561 : SumOk 7676541 130267 2770 1345 384 (-14542) := join (v:=7676541) (i:=130267) (s:=2770) (a:=1345) (n:=192) (m:=192) (z:=(-1011)) (w:=(-13531)) t424559_424560 t424560_424561
private theorem t424561_424562 : SumOk 7676541 130267 2770 1729 192 2065 := Fast.checkedFast (by decide +kernel)
private theorem t424562_424563 : SumOk 7676541 130267 2770 1921 192 5364 := Fast.checkedFast (by decide +kernel)
private theorem t424561_424563 : SumOk 7676541 130267 2770 1729 384 7429 := join (v:=7676541) (i:=130267) (s:=2770) (a:=1729) (n:=192) (m:=192) (z:=2065) (w:=5364) t424561_424562 t424562_424563
private theorem t424559_424563 : SumOk 7676541 130267 2770 1345 768 (-7113) := join (v:=7676541) (i:=130267) (s:=2770) (a:=1345) (n:=384) (m:=384) (z:=(-14542)) (w:=7429) t424559_424561 t424561_424563
private theorem t424563_424564 : SumOk 7676541 130267 2770 2113 192 1127 := Fast.checkedFast (by decide +kernel)
private theorem t424564_424565 : SumOk 7676541 130267 2770 2305 192 592 := Fast.checkedFast (by decide +kernel)
private theorem t424563_424565 : SumOk 7676541 130267 2770 2113 384 1719 := join (v:=7676541) (i:=130267) (s:=2770) (a:=2113) (n:=192) (m:=192) (z:=1127) (w:=592) t424563_424564 t424564_424565
private theorem t424565_424566 : SumOk 7676541 130267 2770 2497 192 (-683) := Fast.checkedFast (by decide +kernel)
private theorem t424566_424567 : SumOk 7676541 130267 2770 2689 82 (-2737) := Fast.checkedFast (by decide +kernel)
private theorem t424565_424567 : SumOk 7676541 130267 2770 2497 274 (-3420) := join (v:=7676541) (i:=130267) (s:=2770) (a:=2497) (n:=192) (m:=82) (z:=(-683)) (w:=(-2737)) t424565_424566 t424566_424567
private theorem t424563_424567 : SumOk 7676541 130267 2770 2113 658 (-1701) := join (v:=7676541) (i:=130267) (s:=2770) (a:=2113) (n:=384) (m:=274) (z:=1719) (w:=(-3420)) t424563_424565 t424565_424567
private theorem t424559_424567 : SumOk 7676541 130267 2770 1345 1426 (-8814) := join (v:=7676541) (i:=130267) (s:=2770) (a:=1345) (n:=768) (m:=658) (z:=(-7113)) (w:=(-1701)) t424559_424563 t424563_424567
private theorem t424552_424567 : SumOk 7676541 130267 2770 1 2770 1 := join (v:=7676541) (i:=130267) (s:=2770) (a:=1) (n:=1344) (m:=1426) (z:=8815) (w:=(-8814)) t424552_424559 t424559_424567
public theorem p16 : SumOk 7676541 130267 2770 1 2770 1 := t424552_424567
private theorem t424567_424568 : SumOk 7675834 130279 2770 1 192 (-105517) := Fast.checkedFast (by decide +kernel)
private theorem t424568_424569 : SumOk 7675834 130279 2770 193 192 111688 := Fast.checkedFast (by decide +kernel)
private theorem t424569_424570 : SumOk 7675834 130279 2770 385 192 72504 := Fast.checkedFast (by decide +kernel)
private theorem t424568_424570 : SumOk 7675834 130279 2770 193 384 184192 := join (v:=7675834) (i:=130279) (s:=2770) (a:=193) (n:=192) (m:=192) (z:=111688) (w:=72504) t424568_424569 t424569_424570
private theorem t424567_424570 : SumOk 7675834 130279 2770 1 576 78675 := join (v:=7675834) (i:=130279) (s:=2770) (a:=1) (n:=192) (m:=384) (z:=(-105517)) (w:=184192) t424567_424568 t424568_424570
private theorem t424570_424571 : SumOk 7675834 130279 2770 577 192 (-77364) := Fast.checkedFast (by decide +kernel)
private theorem t424571_424572 : SumOk 7675834 130279 2770 769 192 36196 := Fast.checkedFast (by decide +kernel)
private theorem t424570_424572 : SumOk 7675834 130279 2770 577 384 (-41168) := join (v:=7675834) (i:=130279) (s:=2770) (a:=577) (n:=192) (m:=192) (z:=(-77364)) (w:=36196) t424570_424571 t424571_424572
private theorem t424572_424573 : SumOk 7675834 130279 2770 961 192 (-51554) := Fast.checkedFast (by decide +kernel)
private theorem t424573_424574 : SumOk 7675834 130279 2770 1153 192 22870 := Fast.checkedFast (by decide +kernel)
private theorem t424572_424574 : SumOk 7675834 130279 2770 961 384 (-28684) := join (v:=7675834) (i:=130279) (s:=2770) (a:=961) (n:=192) (m:=192) (z:=(-51554)) (w:=22870) t424572_424573 t424573_424574
private theorem t424570_424574 : SumOk 7675834 130279 2770 577 768 (-69852) := join (v:=7675834) (i:=130279) (s:=2770) (a:=577) (n:=384) (m:=384) (z:=(-41168)) (w:=(-28684)) t424570_424572 t424572_424574
private theorem t424567_424574 : SumOk 7675834 130279 2770 1 1344 8823 := join (v:=7675834) (i:=130279) (s:=2770) (a:=1) (n:=576) (m:=768) (z:=78675) (w:=(-69852)) t424567_424570 t424570_424574
private theorem t424574_424575 : SumOk 7675834 130279 2770 1345 192 (-1015) := Fast.checkedFast (by decide +kernel)
private theorem t424575_424576 : SumOk 7675834 130279 2770 1537 192 (-13521) := Fast.checkedFast (by decide +kernel)
private theorem t424574_424576 : SumOk 7675834 130279 2770 1345 384 (-14536) := join (v:=7675834) (i:=130279) (s:=2770) (a:=1345) (n:=192) (m:=192) (z:=(-1015)) (w:=(-13521)) t424574_424575 t424575_424576
private theorem t424576_424577 : SumOk 7675834 130279 2770 1729 192 2056 := Fast.checkedFast (by decide +kernel)
private theorem t424577_424578 : SumOk 7675834 130279 2770 1921 192 5363 := Fast.checkedFast (by decide +kernel)
private theorem t424576_424578 : SumOk 7675834 130279 2770 1729 384 7419 := join (v:=7675834) (i:=130279) (s:=2770) (a:=1729) (n:=192) (m:=192) (z:=2056) (w:=5363) t424576_424577 t424577_424578
private theorem t424574_424578 : SumOk 7675834 130279 2770 1345 768 (-7117) := join (v:=7675834) (i:=130279) (s:=2770) (a:=1345) (n:=384) (m:=384) (z:=(-14536)) (w:=7419) t424574_424576 t424576_424578
private theorem t424578_424579 : SumOk 7675834 130279 2770 2113 192 1140 := Fast.checkedFast (by decide +kernel)
private theorem t424579_424580 : SumOk 7675834 130279 2770 2305 192 587 := Fast.checkedFast (by decide +kernel)
private theorem t424578_424580 : SumOk 7675834 130279 2770 2113 384 1727 := join (v:=7675834) (i:=130279) (s:=2770) (a:=2113) (n:=192) (m:=192) (z:=1140) (w:=587) t424578_424579 t424579_424580
private theorem t424580_424581 : SumOk 7675834 130279 2770 2497 192 (-696) := Fast.checkedFast (by decide +kernel)
private theorem t424581_424582 : SumOk 7675834 130279 2770 2689 82 (-2736) := Fast.checkedFast (by decide +kernel)
private theorem t424580_424582 : SumOk 7675834 130279 2770 2497 274 (-3432) := join (v:=7675834) (i:=130279) (s:=2770) (a:=2497) (n:=192) (m:=82) (z:=(-696)) (w:=(-2736)) t424580_424581 t424581_424582
private theorem t424578_424582 : SumOk 7675834 130279 2770 2113 658 (-1705) := join (v:=7675834) (i:=130279) (s:=2770) (a:=2113) (n:=384) (m:=274) (z:=1727) (w:=(-3432)) t424578_424580 t424580_424582
private theorem t424574_424582 : SumOk 7675834 130279 2770 1345 1426 (-8822) := join (v:=7675834) (i:=130279) (s:=2770) (a:=1345) (n:=768) (m:=658) (z:=(-7117)) (w:=(-1705)) t424574_424578 t424578_424582
private theorem t424567_424582 : SumOk 7675834 130279 2770 1 2770 1 := join (v:=7675834) (i:=130279) (s:=2770) (a:=1) (n:=1344) (m:=1426) (z:=8823) (w:=(-8822)) t424567_424574 t424574_424582
public theorem p17 : SumOk 7675834 130279 2770 1 2770 1 := t424567_424582
private theorem t424582_424583 : SumOk 7674420 130303 2770 1 192 (-105510) := Fast.checkedFast (by decide +kernel)
private theorem t424583_424584 : SumOk 7674420 130303 2770 193 192 111672 := Fast.checkedFast (by decide +kernel)
private theorem t424584_424585 : SumOk 7674420 130303 2770 385 192 72472 := Fast.checkedFast (by decide +kernel)
private theorem t424583_424585 : SumOk 7674420 130303 2770 193 384 184144 := join (v:=7674420) (i:=130303) (s:=2770) (a:=193) (n:=192) (m:=192) (z:=111672) (w:=72472) t424583_424584 t424584_424585
private theorem t424582_424585 : SumOk 7674420 130303 2770 1 576 78634 := join (v:=7674420) (i:=130303) (s:=2770) (a:=1) (n:=192) (m:=384) (z:=(-105510)) (w:=184144) t424582_424583 t424583_424585
private theorem t424585_424586 : SumOk 7674420 130303 2770 577 192 (-77338) := Fast.checkedFast (by decide +kernel)
private theorem t424586_424587 : SumOk 7674420 130303 2770 769 192 36180 := Fast.checkedFast (by decide +kernel)
private theorem t424585_424587 : SumOk 7674420 130303 2770 577 384 (-41158) := join (v:=7674420) (i:=130303) (s:=2770) (a:=577) (n:=192) (m:=192) (z:=(-77338)) (w:=36180) t424585_424586 t424586_424587
private theorem t424587_424588 : SumOk 7674420 130303 2770 961 192 (-51538) := Fast.checkedFast (by decide +kernel)
private theorem t424588_424589 : SumOk 7674420 130303 2770 1153 192 22885 := Fast.checkedFast (by decide +kernel)
private theorem t424587_424589 : SumOk 7674420 130303 2770 961 384 (-28653) := join (v:=7674420) (i:=130303) (s:=2770) (a:=961) (n:=192) (m:=192) (z:=(-51538)) (w:=22885) t424587_424588 t424588_424589
private theorem t424585_424589 : SumOk 7674420 130303 2770 577 768 (-69811) := join (v:=7674420) (i:=130303) (s:=2770) (a:=577) (n:=384) (m:=384) (z:=(-41158)) (w:=(-28653)) t424585_424587 t424587_424589
private theorem t424582_424589 : SumOk 7674420 130303 2770 1 1344 8823 := join (v:=7674420) (i:=130303) (s:=2770) (a:=1) (n:=576) (m:=768) (z:=78634) (w:=(-69811)) t424582_424585 t424585_424589
private theorem t424589_424590 : SumOk 7674420 130303 2770 1345 192 (-1029) := Fast.checkedFast (by decide +kernel)
private theorem t424590_424591 : SumOk 7674420 130303 2770 1537 192 (-13510) := Fast.checkedFast (by decide +kernel)
private theorem t424589_424591 : SumOk 7674420 130303 2770 1345 384 (-14539) := join (v:=7674420) (i:=130303) (s:=2770) (a:=1345) (n:=192) (m:=192) (z:=(-1029)) (w:=(-13510)) t424589_424590 t424590_424591
private theorem t424591_424592 : SumOk 7674420 130303 2770 1729 192 2063 := Fast.checkedFast (by decide +kernel)
private theorem t424592_424593 : SumOk 7674420 130303 2770 1921 192 5354 := Fast.checkedFast (by decide +kernel)
private theorem t424591_424593 : SumOk 7674420 130303 2770 1729 384 7417 := join (v:=7674420) (i:=130303) (s:=2770) (a:=1729) (n:=192) (m:=192) (z:=2063) (w:=5354) t424591_424592 t424592_424593
private theorem t424589_424593 : SumOk 7674420 130303 2770 1345 768 (-7122) := join (v:=7674420) (i:=130303) (s:=2770) (a:=1345) (n:=384) (m:=384) (z:=(-14539)) (w:=7417) t424589_424591 t424591_424593
private theorem t424593_424594 : SumOk 7674420 130303 2770 2113 192 1147 := Fast.checkedFast (by decide +kernel)
private theorem t424594_424595 : SumOk 7674420 130303 2770 2305 192 575 := Fast.checkedFast (by decide +kernel)
private theorem t424593_424595 : SumOk 7674420 130303 2770 2113 384 1722 := join (v:=7674420) (i:=130303) (s:=2770) (a:=2113) (n:=192) (m:=192) (z:=1147) (w:=575) t424593_424594 t424594_424595
private theorem t424595_424596 : SumOk 7674420 130303 2770 2497 192 (-713) := Fast.checkedFast (by decide +kernel)
private theorem t424596_424597 : SumOk 7674420 130303 2770 2689 82 (-2709) := Fast.checkedFast (by decide +kernel)
private theorem t424595_424597 : SumOk 7674420 130303 2770 2497 274 (-3422) := join (v:=7674420) (i:=130303) (s:=2770) (a:=2497) (n:=192) (m:=82) (z:=(-713)) (w:=(-2709)) t424595_424596 t424596_424597
private theorem t424593_424597 : SumOk 7674420 130303 2770 2113 658 (-1700) := join (v:=7674420) (i:=130303) (s:=2770) (a:=2113) (n:=384) (m:=274) (z:=1722) (w:=(-3422)) t424593_424595 t424595_424597
private theorem t424589_424597 : SumOk 7674420 130303 2770 1345 1426 (-8822) := join (v:=7674420) (i:=130303) (s:=2770) (a:=1345) (n:=768) (m:=658) (z:=(-7122)) (w:=(-1700)) t424589_424593 t424593_424597
private theorem t424582_424597 : SumOk 7674420 130303 2770 1 2770 1 := join (v:=7674420) (i:=130303) (s:=2770) (a:=1) (n:=1344) (m:=1426) (z:=8823) (w:=(-8822)) t424582_424589 t424589_424597
public theorem p18 : SumOk 7674420 130303 2770 1 2770 1 := t424582_424597
private theorem t424597_424598 : SumOk 7674184 130307 2770 1 192 (-105516) := Fast.checkedFast (by decide +kernel)
private theorem t424598_424599 : SumOk 7674184 130307 2770 193 192 111671 := Fast.checkedFast (by decide +kernel)
private theorem t424599_424600 : SumOk 7674184 130307 2770 385 192 72479 := Fast.checkedFast (by decide +kernel)
private theorem t424598_424600 : SumOk 7674184 130307 2770 193 384 184150 := join (v:=7674184) (i:=130307) (s:=2770) (a:=193) (n:=192) (m:=192) (z:=111671) (w:=72479) t424598_424599 t424599_424600
private theorem t424597_424600 : SumOk 7674184 130307 2770 1 576 78634 := join (v:=7674184) (i:=130307) (s:=2770) (a:=1) (n:=192) (m:=384) (z:=(-105516)) (w:=184150) t424597_424598 t424598_424600
private theorem t424600_424601 : SumOk 7674184 130307 2770 577 192 (-77320) := Fast.checkedFast (by decide +kernel)
private theorem t424601_424602 : SumOk 7674184 130307 2770 769 192 36180 := Fast.checkedFast (by decide +kernel)
private theorem t424600_424602 : SumOk 7674184 130307 2770 577 384 (-41140) := join (v:=7674184) (i:=130307) (s:=2770) (a:=577) (n:=192) (m:=192) (z:=(-77320)) (w:=36180) t424600_424601 t424601_424602
private theorem t424602_424603 : SumOk 7674184 130307 2770 961 192 (-51533) := Fast.checkedFast (by decide +kernel)
private theorem t424603_424604 : SumOk 7674184 130307 2770 1153 192 22869 := Fast.checkedFast (by decide +kernel)
private theorem t424602_424604 : SumOk 7674184 130307 2770 961 384 (-28664) := join (v:=7674184) (i:=130307) (s:=2770) (a:=961) (n:=192) (m:=192) (z:=(-51533)) (w:=22869) t424602_424603 t424603_424604
private theorem t424600_424604 : SumOk 7674184 130307 2770 577 768 (-69804) := join (v:=7674184) (i:=130307) (s:=2770) (a:=577) (n:=384) (m:=384) (z:=(-41140)) (w:=(-28664)) t424600_424602 t424602_424604
private theorem t424597_424604 : SumOk 7674184 130307 2770 1 1344 8830 := join (v:=7674184) (i:=130307) (s:=2770) (a:=1) (n:=576) (m:=768) (z:=78634) (w:=(-69804)) t424597_424600 t424600_424604
private theorem t424604_424605 : SumOk 7674184 130307 2770 1345 192 (-1021) := Fast.checkedFast (by decide +kernel)
private theorem t424605_424606 : SumOk 7674184 130307 2770 1537 192 (-13511) := Fast.checkedFast (by decide +kernel)
private theorem t424604_424606 : SumOk 7674184 130307 2770 1345 384 (-14532) := join (v:=7674184) (i:=130307) (s:=2770) (a:=1345) (n:=192) (m:=192) (z:=(-1021)) (w:=(-13511)) t424604_424605 t424605_424606
private theorem t424606_424607 : SumOk 7674184 130307 2770 1729 192 2053 := Fast.checkedFast (by decide +kernel)
private theorem t424607_424608 : SumOk 7674184 130307 2770 1921 192 5353 := Fast.checkedFast (by decide +kernel)
private theorem t424606_424608 : SumOk 7674184 130307 2770 1729 384 7406 := join (v:=7674184) (i:=130307) (s:=2770) (a:=1729) (n:=192) (m:=192) (z:=2053) (w:=5353) t424606_424607 t424607_424608
private theorem t424604_424608 : SumOk 7674184 130307 2770 1345 768 (-7126) := join (v:=7674184) (i:=130307) (s:=2770) (a:=1345) (n:=384) (m:=384) (z:=(-14532)) (w:=7406) t424604_424606 t424606_424608
private theorem t424608_424609 : SumOk 7674184 130307 2770 2113 192 1149 := Fast.checkedFast (by decide +kernel)
private theorem t424609_424610 : SumOk 7674184 130307 2770 2305 192 570 := Fast.checkedFast (by decide +kernel)
private theorem t424608_424610 : SumOk 7674184 130307 2770 2113 384 1719 := join (v:=7674184) (i:=130307) (s:=2770) (a:=2113) (n:=192) (m:=192) (z:=1149) (w:=570) t424608_424609 t424609_424610
private theorem t424610_424611 : SumOk 7674184 130307 2770 2497 192 (-710) := Fast.checkedFast (by decide +kernel)
private theorem t424611_424612 : SumOk 7674184 130307 2770 2689 82 (-2712) := Fast.checkedFast (by decide +kernel)
private theorem t424610_424612 : SumOk 7674184 130307 2770 2497 274 (-3422) := join (v:=7674184) (i:=130307) (s:=2770) (a:=2497) (n:=192) (m:=82) (z:=(-710)) (w:=(-2712)) t424610_424611 t424611_424612
private theorem t424608_424612 : SumOk 7674184 130307 2770 2113 658 (-1703) := join (v:=7674184) (i:=130307) (s:=2770) (a:=2113) (n:=384) (m:=274) (z:=1719) (w:=(-3422)) t424608_424610 t424610_424612
private theorem t424604_424612 : SumOk 7674184 130307 2770 1345 1426 (-8829) := join (v:=7674184) (i:=130307) (s:=2770) (a:=1345) (n:=768) (m:=658) (z:=(-7126)) (w:=(-1703)) t424604_424608 t424608_424612
private theorem t424597_424612 : SumOk 7674184 130307 2770 1 2770 1 := join (v:=7674184) (i:=130307) (s:=2770) (a:=1) (n:=1344) (m:=1426) (z:=8830) (w:=(-8829)) t424597_424604 t424604_424612
public theorem p19 : SumOk 7674184 130307 2770 1 2770 1 := t424597_424612
private theorem t424612_424613 : SumOk 7673360 130321 2770 1 192 (-105501) := Fast.checkedFast (by decide +kernel)
private theorem t424613_424614 : SumOk 7673360 130321 2770 193 192 111644 := Fast.checkedFast (by decide +kernel)
private theorem t424614_424615 : SumOk 7673360 130321 2770 385 192 72468 := Fast.checkedFast (by decide +kernel)
private theorem t424613_424615 : SumOk 7673360 130321 2770 193 384 184112 := join (v:=7673360) (i:=130321) (s:=2770) (a:=193) (n:=192) (m:=192) (z:=111644) (w:=72468) t424613_424614 t424614_424615
private theorem t424612_424615 : SumOk 7673360 130321 2770 1 576 78611 := join (v:=7673360) (i:=130321) (s:=2770) (a:=1) (n:=192) (m:=384) (z:=(-105501)) (w:=184112) t424612_424613 t424613_424615
private theorem t424615_424616 : SumOk 7673360 130321 2770 577 192 (-77325) := Fast.checkedFast (by decide +kernel)
private theorem t424616_424617 : SumOk 7673360 130321 2770 769 192 36172 := Fast.checkedFast (by decide +kernel)
private theorem t424615_424617 : SumOk 7673360 130321 2770 577 384 (-41153) := join (v:=7673360) (i:=130321) (s:=2770) (a:=577) (n:=192) (m:=192) (z:=(-77325)) (w:=36172) t424615_424616 t424616_424617
private theorem t424617_424618 : SumOk 7673360 130321 2770 961 192 (-51529) := Fast.checkedFast (by decide +kernel)
private theorem t424618_424619 : SumOk 7673360 130321 2770 1153 192 22873 := Fast.checkedFast (by decide +kernel)
private theorem t424617_424619 : SumOk 7673360 130321 2770 961 384 (-28656) := join (v:=7673360) (i:=130321) (s:=2770) (a:=961) (n:=192) (m:=192) (z:=(-51529)) (w:=22873) t424617_424618 t424618_424619
private theorem t424615_424619 : SumOk 7673360 130321 2770 577 768 (-69809) := join (v:=7673360) (i:=130321) (s:=2770) (a:=577) (n:=384) (m:=384) (z:=(-41153)) (w:=(-28656)) t424615_424617 t424617_424619
private theorem t424612_424619 : SumOk 7673360 130321 2770 1 1344 8802 := join (v:=7673360) (i:=130321) (s:=2770) (a:=1) (n:=576) (m:=768) (z:=78611) (w:=(-69809)) t424612_424615 t424615_424619
private theorem t424619_424620 : SumOk 7673360 130321 2770 1345 192 (-1017) := Fast.checkedFast (by decide +kernel)
private theorem t424620_424621 : SumOk 7673360 130321 2770 1537 192 (-13505) := Fast.checkedFast (by decide +kernel)
private theorem t424619_424621 : SumOk 7673360 130321 2770 1345 384 (-14522) := join (v:=7673360) (i:=130321) (s:=2770) (a:=1345) (n:=192) (m:=192) (z:=(-1017)) (w:=(-13505)) t424619_424620 t424620_424621
private theorem t424621_424622 : SumOk 7673360 130321 2770 1729 192 2049 := Fast.checkedFast (by decide +kernel)
private theorem t424622_424623 : SumOk 7673360 130321 2770 1921 192 5366 := Fast.checkedFast (by decide +kernel)
private theorem t424621_424623 : SumOk 7673360 130321 2770 1729 384 7415 := join (v:=7673360) (i:=130321) (s:=2770) (a:=1729) (n:=192) (m:=192) (z:=2049) (w:=5366) t424621_424622 t424622_424623
private theorem t424619_424623 : SumOk 7673360 130321 2770 1345 768 (-7107) := join (v:=7673360) (i:=130321) (s:=2770) (a:=1345) (n:=384) (m:=384) (z:=(-14522)) (w:=7415) t424619_424621 t424621_424623
private theorem t424623_424624 : SumOk 7673360 130321 2770 2113 192 1162 := Fast.checkedFast (by decide +kernel)
private theorem t424624_424625 : SumOk 7673360 130321 2770 2305 192 568 := Fast.checkedFast (by decide +kernel)
private theorem t424623_424625 : SumOk 7673360 130321 2770 2113 384 1730 := join (v:=7673360) (i:=130321) (s:=2770) (a:=2113) (n:=192) (m:=192) (z:=1162) (w:=568) t424623_424624 t424624_424625
private theorem t424625_424626 : SumOk 7673360 130321 2770 2497 192 (-709) := Fast.checkedFast (by decide +kernel)
private theorem t424626_424627 : SumOk 7673360 130321 2770 2689 82 (-2715) := Fast.checkedFast (by decide +kernel)
private theorem t424625_424627 : SumOk 7673360 130321 2770 2497 274 (-3424) := join (v:=7673360) (i:=130321) (s:=2770) (a:=2497) (n:=192) (m:=82) (z:=(-709)) (w:=(-2715)) t424625_424626 t424626_424627
private theorem t424623_424627 : SumOk 7673360 130321 2770 2113 658 (-1694) := join (v:=7673360) (i:=130321) (s:=2770) (a:=2113) (n:=384) (m:=274) (z:=1730) (w:=(-3424)) t424623_424625 t424625_424627
private theorem t424619_424627 : SumOk 7673360 130321 2770 1345 1426 (-8801) := join (v:=7673360) (i:=130321) (s:=2770) (a:=1345) (n:=768) (m:=658) (z:=(-7107)) (w:=(-1694)) t424619_424623 t424623_424627
private theorem t424612_424627 : SumOk 7673360 130321 2770 1 2770 1 := join (v:=7673360) (i:=130321) (s:=2770) (a:=1) (n:=1344) (m:=1426) (z:=8802) (w:=(-8801)) t424612_424619 t424619_424627
public theorem p20 : SumOk 7673360 130321 2770 1 2770 1 := t424612_424627
private theorem t424627_424628 : SumOk 7672418 130337 2769 1 192 (-105467) := Fast.checkedFast (by decide +kernel)
private theorem t424628_424629 : SumOk 7672418 130337 2769 193 192 111615 := Fast.checkedFast (by decide +kernel)
private theorem t424629_424630 : SumOk 7672418 130337 2769 385 192 72456 := Fast.checkedFast (by decide +kernel)
private theorem t424628_424630 : SumOk 7672418 130337 2769 193 384 184071 := join (v:=7672418) (i:=130337) (s:=2769) (a:=193) (n:=192) (m:=192) (z:=111615) (w:=72456) t424628_424629 t424629_424630
private theorem t424627_424630 : SumOk 7672418 130337 2769 1 576 78604 := join (v:=7672418) (i:=130337) (s:=2769) (a:=1) (n:=192) (m:=384) (z:=(-105467)) (w:=184071) t424627_424628 t424628_424630
private theorem t424630_424631 : SumOk 7672418 130337 2769 577 192 (-77322) := Fast.checkedFast (by decide +kernel)
private theorem t424631_424632 : SumOk 7672418 130337 2769 769 192 36174 := Fast.checkedFast (by decide +kernel)
private theorem t424630_424632 : SumOk 7672418 130337 2769 577 384 (-41148) := join (v:=7672418) (i:=130337) (s:=2769) (a:=577) (n:=192) (m:=192) (z:=(-77322)) (w:=36174) t424630_424631 t424631_424632
private theorem t424632_424633 : SumOk 7672418 130337 2769 961 192 (-51514) := Fast.checkedFast (by decide +kernel)
private theorem t424633_424634 : SumOk 7672418 130337 2769 1153 192 22876 := Fast.checkedFast (by decide +kernel)
private theorem t424632_424634 : SumOk 7672418 130337 2769 961 384 (-28638) := join (v:=7672418) (i:=130337) (s:=2769) (a:=961) (n:=192) (m:=192) (z:=(-51514)) (w:=22876) t424632_424633 t424633_424634
private theorem t424630_424634 : SumOk 7672418 130337 2769 577 768 (-69786) := join (v:=7672418) (i:=130337) (s:=2769) (a:=577) (n:=384) (m:=384) (z:=(-41148)) (w:=(-28638)) t424630_424632 t424632_424634
private theorem t424627_424634 : SumOk 7672418 130337 2769 1 1344 8818 := join (v:=7672418) (i:=130337) (s:=2769) (a:=1) (n:=576) (m:=768) (z:=78604) (w:=(-69786)) t424627_424630 t424630_424634
private theorem t424634_424635 : SumOk 7672418 130337 2769 1345 192 (-1023) := Fast.checkedFast (by decide +kernel)
private theorem t424635_424636 : SumOk 7672418 130337 2769 1537 192 (-13515) := Fast.checkedFast (by decide +kernel)
private theorem t424634_424636 : SumOk 7672418 130337 2769 1345 384 (-14538) := join (v:=7672418) (i:=130337) (s:=2769) (a:=1345) (n:=192) (m:=192) (z:=(-1023)) (w:=(-13515)) t424634_424635 t424635_424636
private theorem t424636_424637 : SumOk 7672418 130337 2769 1729 192 2059 := Fast.checkedFast (by decide +kernel)
private theorem t424637_424638 : SumOk 7672418 130337 2769 1921 192 5360 := Fast.checkedFast (by decide +kernel)
private theorem t424636_424638 : SumOk 7672418 130337 2769 1729 384 7419 := join (v:=7672418) (i:=130337) (s:=2769) (a:=1729) (n:=192) (m:=192) (z:=2059) (w:=5360) t424636_424637 t424637_424638
private theorem t424634_424638 : SumOk 7672418 130337 2769 1345 768 (-7119) := join (v:=7672418) (i:=130337) (s:=2769) (a:=1345) (n:=384) (m:=384) (z:=(-14538)) (w:=7419) t424634_424636 t424636_424638
private theorem t424638_424639 : SumOk 7672418 130337 2769 2113 192 1162 := Fast.checkedFast (by decide +kernel)
private theorem t424639_424640 : SumOk 7672418 130337 2769 2305 192 560 := Fast.checkedFast (by decide +kernel)
private theorem t424638_424640 : SumOk 7672418 130337 2769 2113 384 1722 := join (v:=7672418) (i:=130337) (s:=2769) (a:=2113) (n:=192) (m:=192) (z:=1162) (w:=560) t424638_424639 t424639_424640
private theorem t424640_424641 : SumOk 7672418 130337 2769 2497 192 (-719) := Fast.checkedFast (by decide +kernel)
private theorem t424641_424642 : SumOk 7672418 130337 2769 2689 81 (-2701) := Fast.checkedFast (by decide +kernel)
private theorem t424640_424642 : SumOk 7672418 130337 2769 2497 273 (-3420) := join (v:=7672418) (i:=130337) (s:=2769) (a:=2497) (n:=192) (m:=81) (z:=(-719)) (w:=(-2701)) t424640_424641 t424641_424642
private theorem t424638_424642 : SumOk 7672418 130337 2769 2113 657 (-1698) := join (v:=7672418) (i:=130337) (s:=2769) (a:=2113) (n:=384) (m:=273) (z:=1722) (w:=(-3420)) t424638_424640 t424640_424642
private theorem t424634_424642 : SumOk 7672418 130337 2769 1345 1425 (-8817) := join (v:=7672418) (i:=130337) (s:=2769) (a:=1345) (n:=768) (m:=657) (z:=(-7119)) (w:=(-1698)) t424634_424638 t424638_424642
private theorem t424627_424642 : SumOk 7672418 130337 2769 1 2769 1 := join (v:=7672418) (i:=130337) (s:=2769) (a:=1) (n:=1344) (m:=1425) (z:=8818) (w:=(-8817)) t424627_424634 t424634_424642
public theorem p21 : SumOk 7672418 130337 2769 1 2769 1 := t424627_424642
private theorem t424642_424643 : SumOk 7672065 130343 2769 1 192 (-105450) := Fast.checkedFast (by decide +kernel)
private theorem t424643_424644 : SumOk 7672065 130343 2769 193 192 111603 := Fast.checkedFast (by decide +kernel)
private theorem t424644_424645 : SumOk 7672065 130343 2769 385 192 72440 := Fast.checkedFast (by decide +kernel)
private theorem t424643_424645 : SumOk 7672065 130343 2769 193 384 184043 := join (v:=7672065) (i:=130343) (s:=2769) (a:=193) (n:=192) (m:=192) (z:=111603) (w:=72440) t424643_424644 t424644_424645
private theorem t424642_424645 : SumOk 7672065 130343 2769 1 576 78593 := join (v:=7672065) (i:=130343) (s:=2769) (a:=1) (n:=192) (m:=384) (z:=(-105450)) (w:=184043) t424642_424643 t424643_424645
private theorem t424645_424646 : SumOk 7672065 130343 2769 577 192 (-77312) := Fast.checkedFast (by decide +kernel)
private theorem t424646_424647 : SumOk 7672065 130343 2769 769 192 36180 := Fast.checkedFast (by decide +kernel)
private theorem t424645_424647 : SumOk 7672065 130343 2769 577 384 (-41132) := join (v:=7672065) (i:=130343) (s:=2769) (a:=577) (n:=192) (m:=192) (z:=(-77312)) (w:=36180) t424645_424646 t424646_424647
private theorem t424647_424648 : SumOk 7672065 130343 2769 961 192 (-51509) := Fast.checkedFast (by decide +kernel)
private theorem t424648_424649 : SumOk 7672065 130343 2769 1153 192 22885 := Fast.checkedFast (by decide +kernel)
private theorem t424647_424649 : SumOk 7672065 130343 2769 961 384 (-28624) := join (v:=7672065) (i:=130343) (s:=2769) (a:=961) (n:=192) (m:=192) (z:=(-51509)) (w:=22885) t424647_424648 t424648_424649
private theorem t424645_424649 : SumOk 7672065 130343 2769 577 768 (-69756) := join (v:=7672065) (i:=130343) (s:=2769) (a:=577) (n:=384) (m:=384) (z:=(-41132)) (w:=(-28624)) t424645_424647 t424647_424649
private theorem t424642_424649 : SumOk 7672065 130343 2769 1 1344 8837 := join (v:=7672065) (i:=130343) (s:=2769) (a:=1) (n:=576) (m:=768) (z:=78593) (w:=(-69756)) t424642_424645 t424645_424649
private theorem t424649_424650 : SumOk 7672065 130343 2769 1345 192 (-1029) := Fast.checkedFast (by decide +kernel)
private theorem t424650_424651 : SumOk 7672065 130343 2769 1537 192 (-13520) := Fast.checkedFast (by decide +kernel)
private theorem t424649_424651 : SumOk 7672065 130343 2769 1345 384 (-14549) := join (v:=7672065) (i:=130343) (s:=2769) (a:=1345) (n:=192) (m:=192) (z:=(-1029)) (w:=(-13520)) t424649_424650 t424650_424651
private theorem t424651_424652 : SumOk 7672065 130343 2769 1729 192 2053 := Fast.checkedFast (by decide +kernel)
private theorem t424652_424653 : SumOk 7672065 130343 2769 1921 192 5360 := Fast.checkedFast (by decide +kernel)
private theorem t424651_424653 : SumOk 7672065 130343 2769 1729 384 7413 := join (v:=7672065) (i:=130343) (s:=2769) (a:=1729) (n:=192) (m:=192) (z:=2053) (w:=5360) t424651_424652 t424652_424653
private theorem t424649_424653 : SumOk 7672065 130343 2769 1345 768 (-7136) := join (v:=7672065) (i:=130343) (s:=2769) (a:=1345) (n:=384) (m:=384) (z:=(-14549)) (w:=7413) t424649_424651 t424651_424653
private theorem t424653_424654 : SumOk 7672065 130343 2769 2113 192 1162 := Fast.checkedFast (by decide +kernel)
private theorem t424654_424655 : SumOk 7672065 130343 2769 2305 192 565 := Fast.checkedFast (by decide +kernel)
private theorem t424653_424655 : SumOk 7672065 130343 2769 2113 384 1727 := join (v:=7672065) (i:=130343) (s:=2769) (a:=2113) (n:=192) (m:=192) (z:=1162) (w:=565) t424653_424654 t424654_424655
private theorem t424655_424656 : SumOk 7672065 130343 2769 2497 192 (-732) := Fast.checkedFast (by decide +kernel)
private theorem t424656_424657 : SumOk 7672065 130343 2769 2689 81 (-2695) := Fast.checkedFast (by decide +kernel)
private theorem t424655_424657 : SumOk 7672065 130343 2769 2497 273 (-3427) := join (v:=7672065) (i:=130343) (s:=2769) (a:=2497) (n:=192) (m:=81) (z:=(-732)) (w:=(-2695)) t424655_424656 t424656_424657
private theorem t424653_424657 : SumOk 7672065 130343 2769 2113 657 (-1700) := join (v:=7672065) (i:=130343) (s:=2769) (a:=2113) (n:=384) (m:=273) (z:=1727) (w:=(-3427)) t424653_424655 t424655_424657
private theorem t424649_424657 : SumOk 7672065 130343 2769 1345 1425 (-8836) := join (v:=7672065) (i:=130343) (s:=2769) (a:=1345) (n:=768) (m:=657) (z:=(-7136)) (w:=(-1700)) t424649_424653 t424653_424657
private theorem t424642_424657 : SumOk 7672065 130343 2769 1 2769 1 := join (v:=7672065) (i:=130343) (s:=2769) (a:=1) (n:=1344) (m:=1425) (z:=8837) (w:=(-8836)) t424642_424649 t424649_424657
public theorem p22 : SumOk 7672065 130343 2769 1 2769 1 := t424642_424657
private theorem t424657_424658 : SumOk 7671712 130349 2769 1 192 (-105427) := Fast.checkedFast (by decide +kernel)
private theorem t424658_424659 : SumOk 7671712 130349 2769 193 192 111601 := Fast.checkedFast (by decide +kernel)
private theorem t424659_424660 : SumOk 7671712 130349 2769 385 192 72438 := Fast.checkedFast (by decide +kernel)
private theorem t424658_424660 : SumOk 7671712 130349 2769 193 384 184039 := join (v:=7671712) (i:=130349) (s:=2769) (a:=193) (n:=192) (m:=192) (z:=111601) (w:=72438) t424658_424659 t424659_424660
private theorem t424657_424660 : SumOk 7671712 130349 2769 1 576 78612 := join (v:=7671712) (i:=130349) (s:=2769) (a:=1) (n:=192) (m:=384) (z:=(-105427)) (w:=184039) t424657_424658 t424658_424660
private theorem t424660_424661 : SumOk 7671712 130349 2769 577 192 (-77328) := Fast.checkedFast (by decide +kernel)
private theorem t424661_424662 : SumOk 7671712 130349 2769 769 192 36168 := Fast.checkedFast (by decide +kernel)
private theorem t424660_424662 : SumOk 7671712 130349 2769 577 384 (-41160) := join (v:=7671712) (i:=130349) (s:=2769) (a:=577) (n:=192) (m:=192) (z:=(-77328)) (w:=36168) t424660_424661 t424661_424662
private theorem t424662_424663 : SumOk 7671712 130349 2769 961 192 (-51514) := Fast.checkedFast (by decide +kernel)
private theorem t424663_424664 : SumOk 7671712 130349 2769 1153 192 22888 := Fast.checkedFast (by decide +kernel)
private theorem t424662_424664 : SumOk 7671712 130349 2769 961 384 (-28626) := join (v:=7671712) (i:=130349) (s:=2769) (a:=961) (n:=192) (m:=192) (z:=(-51514)) (w:=22888) t424662_424663 t424663_424664
private theorem t424660_424664 : SumOk 7671712 130349 2769 577 768 (-69786) := join (v:=7671712) (i:=130349) (s:=2769) (a:=577) (n:=384) (m:=384) (z:=(-41160)) (w:=(-28626)) t424660_424662 t424662_424664
private theorem t424657_424664 : SumOk 7671712 130349 2769 1 1344 8826 := join (v:=7671712) (i:=130349) (s:=2769) (a:=1) (n:=576) (m:=768) (z:=78612) (w:=(-69786)) t424657_424660 t424660_424664
private theorem t424664_424665 : SumOk 7671712 130349 2769 1345 192 (-1020) := Fast.checkedFast (by decide +kernel)
private theorem t424665_424666 : SumOk 7671712 130349 2769 1537 192 (-13520) := Fast.checkedFast (by decide +kernel)
private theorem t424664_424666 : SumOk 7671712 130349 2769 1345 384 (-14540) := join (v:=7671712) (i:=130349) (s:=2769) (a:=1345) (n:=192) (m:=192) (z:=(-1020)) (w:=(-13520)) t424664_424665 t424665_424666
private theorem t424666_424667 : SumOk 7671712 130349 2769 1729 192 2054 := Fast.checkedFast (by decide +kernel)
private theorem t424667_424668 : SumOk 7671712 130349 2769 1921 192 5365 := Fast.checkedFast (by decide +kernel)
private theorem t424666_424668 : SumOk 7671712 130349 2769 1729 384 7419 := join (v:=7671712) (i:=130349) (s:=2769) (a:=1729) (n:=192) (m:=192) (z:=2054) (w:=5365) t424666_424667 t424667_424668
private theorem t424664_424668 : SumOk 7671712 130349 2769 1345 768 (-7121) := join (v:=7671712) (i:=130349) (s:=2769) (a:=1345) (n:=384) (m:=384) (z:=(-14540)) (w:=7419) t424664_424666 t424666_424668
private theorem t424668_424669 : SumOk 7671712 130349 2769 2113 192 1163 := Fast.checkedFast (by decide +kernel)
private theorem t424669_424670 : SumOk 7671712 130349 2769 2305 192 553 := Fast.checkedFast (by decide +kernel)
private theorem t424668_424670 : SumOk 7671712 130349 2769 2113 384 1716 := join (v:=7671712) (i:=130349) (s:=2769) (a:=2113) (n:=192) (m:=192) (z:=1163) (w:=553) t424668_424669 t424669_424670
private theorem t424670_424671 : SumOk 7671712 130349 2769 2497 192 (-735) := Fast.checkedFast (by decide +kernel)
private theorem t424671_424672 : SumOk 7671712 130349 2769 2689 81 (-2685) := Fast.checkedFast (by decide +kernel)
private theorem t424670_424672 : SumOk 7671712 130349 2769 2497 273 (-3420) := join (v:=7671712) (i:=130349) (s:=2769) (a:=2497) (n:=192) (m:=81) (z:=(-735)) (w:=(-2685)) t424670_424671 t424671_424672
private theorem t424668_424672 : SumOk 7671712 130349 2769 2113 657 (-1704) := join (v:=7671712) (i:=130349) (s:=2769) (a:=2113) (n:=384) (m:=273) (z:=1716) (w:=(-3420)) t424668_424670 t424670_424672
private theorem t424664_424672 : SumOk 7671712 130349 2769 1345 1425 (-8825) := join (v:=7671712) (i:=130349) (s:=2769) (a:=1345) (n:=768) (m:=657) (z:=(-7121)) (w:=(-1704)) t424664_424668 t424668_424672
private theorem t424657_424672 : SumOk 7671712 130349 2769 1 2769 1 := join (v:=7671712) (i:=130349) (s:=2769) (a:=1) (n:=1344) (m:=1425) (z:=8826) (w:=(-8825)) t424657_424664 t424664_424672
public theorem p23 : SumOk 7671712 130349 2769 1 2769 1 := t424657_424672
private theorem t424672_424673 : SumOk 7670888 130363 2769 1 192 (-105426) := Fast.checkedFast (by decide +kernel)
private theorem t424673_424674 : SumOk 7670888 130363 2769 193 192 111590 := Fast.checkedFast (by decide +kernel)
private theorem t424674_424675 : SumOk 7670888 130363 2769 385 192 72435 := Fast.checkedFast (by decide +kernel)
private theorem t424673_424675 : SumOk 7670888 130363 2769 193 384 184025 := join (v:=7670888) (i:=130363) (s:=2769) (a:=193) (n:=192) (m:=192) (z:=111590) (w:=72435) t424673_424674 t424674_424675
private theorem t424672_424675 : SumOk 7670888 130363 2769 1 576 78599 := join (v:=7670888) (i:=130363) (s:=2769) (a:=1) (n:=192) (m:=384) (z:=(-105426)) (w:=184025) t424672_424673 t424673_424675
private theorem t424675_424676 : SumOk 7670888 130363 2769 577 192 (-77323) := Fast.checkedFast (by decide +kernel)
private theorem t424676_424677 : SumOk 7670888 130363 2769 769 192 36164 := Fast.checkedFast (by decide +kernel)
private theorem t424675_424677 : SumOk 7670888 130363 2769 577 384 (-41159) := join (v:=7670888) (i:=130363) (s:=2769) (a:=577) (n:=192) (m:=192) (z:=(-77323)) (w:=36164) t424675_424676 t424676_424677
private theorem t424677_424678 : SumOk 7670888 130363 2769 961 192 (-51496) := Fast.checkedFast (by decide +kernel)
private theorem t424678_424679 : SumOk 7670888 130363 2769 1153 192 22865 := Fast.checkedFast (by decide +kernel)
private theorem t424677_424679 : SumOk 7670888 130363 2769 961 384 (-28631) := join (v:=7670888) (i:=130363) (s:=2769) (a:=961) (n:=192) (m:=192) (z:=(-51496)) (w:=22865) t424677_424678 t424678_424679
private theorem t424675_424679 : SumOk 7670888 130363 2769 577 768 (-69790) := join (v:=7670888) (i:=130363) (s:=2769) (a:=577) (n:=384) (m:=384) (z:=(-41159)) (w:=(-28631)) t424675_424677 t424677_424679
private theorem t424672_424679 : SumOk 7670888 130363 2769 1 1344 8809 := join (v:=7670888) (i:=130363) (s:=2769) (a:=1) (n:=576) (m:=768) (z:=78599) (w:=(-69790)) t424672_424675 t424675_424679
private theorem t424679_424680 : SumOk 7670888 130363 2769 1345 192 (-1011) := Fast.checkedFast (by decide +kernel)
private theorem t424680_424681 : SumOk 7670888 130363 2769 1537 192 (-13521) := Fast.checkedFast (by decide +kernel)
private theorem t424679_424681 : SumOk 7670888 130363 2769 1345 384 (-14532) := join (v:=7670888) (i:=130363) (s:=2769) (a:=1345) (n:=192) (m:=192) (z:=(-1011)) (w:=(-13521)) t424679_424680 t424680_424681
private theorem t424681_424682 : SumOk 7670888 130363 2769 1729 192 2053 := Fast.checkedFast (by decide +kernel)
private theorem t424682_424683 : SumOk 7670888 130363 2769 1921 192 5360 := Fast.checkedFast (by decide +kernel)
private theorem t424681_424683 : SumOk 7670888 130363 2769 1729 384 7413 := join (v:=7670888) (i:=130363) (s:=2769) (a:=1729) (n:=192) (m:=192) (z:=2053) (w:=5360) t424681_424682 t424682_424683
private theorem t424679_424683 : SumOk 7670888 130363 2769 1345 768 (-7119) := join (v:=7670888) (i:=130363) (s:=2769) (a:=1345) (n:=384) (m:=384) (z:=(-14532)) (w:=7413) t424679_424681 t424681_424683
private theorem t424683_424684 : SumOk 7670888 130363 2769 2113 192 1184 := Fast.checkedFast (by decide +kernel)
private theorem t424684_424685 : SumOk 7670888 130363 2769 2305 192 544 := Fast.checkedFast (by decide +kernel)
private theorem t424683_424685 : SumOk 7670888 130363 2769 2113 384 1728 := join (v:=7670888) (i:=130363) (s:=2769) (a:=2113) (n:=192) (m:=192) (z:=1184) (w:=544) t424683_424684 t424684_424685
private theorem t424685_424686 : SumOk 7670888 130363 2769 2497 192 (-731) := Fast.checkedFast (by decide +kernel)
private theorem t424686_424687 : SumOk 7670888 130363 2769 2689 81 (-2686) := Fast.checkedFast (by decide +kernel)
private theorem t424685_424687 : SumOk 7670888 130363 2769 2497 273 (-3417) := join (v:=7670888) (i:=130363) (s:=2769) (a:=2497) (n:=192) (m:=81) (z:=(-731)) (w:=(-2686)) t424685_424686 t424686_424687
private theorem t424683_424687 : SumOk 7670888 130363 2769 2113 657 (-1689) := join (v:=7670888) (i:=130363) (s:=2769) (a:=2113) (n:=384) (m:=273) (z:=1728) (w:=(-3417)) t424683_424685 t424685_424687
private theorem t424679_424687 : SumOk 7670888 130363 2769 1345 1425 (-8808) := join (v:=7670888) (i:=130363) (s:=2769) (a:=1345) (n:=768) (m:=657) (z:=(-7119)) (w:=(-1689)) t424679_424683 t424683_424687
private theorem t424672_424687 : SumOk 7670888 130363 2769 1 2769 1 := join (v:=7670888) (i:=130363) (s:=2769) (a:=1) (n:=1344) (m:=1425) (z:=8809) (w:=(-8808)) t424672_424679 t424679_424687
public theorem p24 : SumOk 7670888 130363 2769 1 2769 1 := t424672_424687
private theorem t424687_424688 : SumOk 7670652 130367 2769 1 192 (-105418) := Fast.checkedFast (by decide +kernel)
private theorem t424688_424689 : SumOk 7670652 130367 2769 193 192 111594 := Fast.checkedFast (by decide +kernel)
private theorem t424689_424690 : SumOk 7670652 130367 2769 385 192 72430 := Fast.checkedFast (by decide +kernel)
private theorem t424688_424690 : SumOk 7670652 130367 2769 193 384 184024 := join (v:=7670652) (i:=130367) (s:=2769) (a:=193) (n:=192) (m:=192) (z:=111594) (w:=72430) t424688_424689 t424689_424690
private theorem t424687_424690 : SumOk 7670652 130367 2769 1 576 78606 := join (v:=7670652) (i:=130367) (s:=2769) (a:=1) (n:=192) (m:=384) (z:=(-105418)) (w:=184024) t424687_424688 t424688_424690
private theorem t424690_424691 : SumOk 7670652 130367 2769 577 192 (-77309) := Fast.checkedFast (by decide +kernel)
private theorem t424691_424692 : SumOk 7670652 130367 2769 769 192 36149 := Fast.checkedFast (by decide +kernel)
private theorem t424690_424692 : SumOk 7670652 130367 2769 577 384 (-41160) := join (v:=7670652) (i:=130367) (s:=2769) (a:=577) (n:=192) (m:=192) (z:=(-77309)) (w:=36149) t424690_424691 t424691_424692
private theorem t424692_424693 : SumOk 7670652 130367 2769 961 192 (-51495) := Fast.checkedFast (by decide +kernel)
private theorem t424693_424694 : SumOk 7670652 130367 2769 1153 192 22869 := Fast.checkedFast (by decide +kernel)
private theorem t424692_424694 : SumOk 7670652 130367 2769 961 384 (-28626) := join (v:=7670652) (i:=130367) (s:=2769) (a:=961) (n:=192) (m:=192) (z:=(-51495)) (w:=22869) t424692_424693 t424693_424694
private theorem t424690_424694 : SumOk 7670652 130367 2769 577 768 (-69786) := join (v:=7670652) (i:=130367) (s:=2769) (a:=577) (n:=384) (m:=384) (z:=(-41160)) (w:=(-28626)) t424690_424692 t424692_424694
private theorem t424687_424694 : SumOk 7670652 130367 2769 1 1344 8820 := join (v:=7670652) (i:=130367) (s:=2769) (a:=1) (n:=576) (m:=768) (z:=78606) (w:=(-69786)) t424687_424690 t424690_424694
private theorem t424694_424695 : SumOk 7670652 130367 2769 1345 192 (-1008) := Fast.checkedFast (by decide +kernel)
private theorem t424695_424696 : SumOk 7670652 130367 2769 1537 192 (-13513) := Fast.checkedFast (by decide +kernel)
private theorem t424694_424696 : SumOk 7670652 130367 2769 1345 384 (-14521) := join (v:=7670652) (i:=130367) (s:=2769) (a:=1345) (n:=192) (m:=192) (z:=(-1008)) (w:=(-13513)) t424694_424695 t424695_424696
private theorem t424696_424697 : SumOk 7670652 130367 2769 1729 192 2051 := Fast.checkedFast (by decide +kernel)
private theorem t424697_424698 : SumOk 7670652 130367 2769 1921 192 5355 := Fast.checkedFast (by decide +kernel)
private theorem t424696_424698 : SumOk 7670652 130367 2769 1729 384 7406 := join (v:=7670652) (i:=130367) (s:=2769) (a:=1729) (n:=192) (m:=192) (z:=2051) (w:=5355) t424696_424697 t424697_424698
private theorem t424694_424698 : SumOk 7670652 130367 2769 1345 768 (-7115) := join (v:=7670652) (i:=130367) (s:=2769) (a:=1345) (n:=384) (m:=384) (z:=(-14521)) (w:=7406) t424694_424696 t424696_424698
private theorem t424698_424699 : SumOk 7670652 130367 2769 2113 192 1180 := Fast.checkedFast (by decide +kernel)
private theorem t424699_424700 : SumOk 7670652 130367 2769 2305 192 539 := Fast.checkedFast (by decide +kernel)
private theorem t424698_424700 : SumOk 7670652 130367 2769 2113 384 1719 := join (v:=7670652) (i:=130367) (s:=2769) (a:=2113) (n:=192) (m:=192) (z:=1180) (w:=539) t424698_424699 t424699_424700
private theorem t424700_424701 : SumOk 7670652 130367 2769 2497 192 (-733) := Fast.checkedFast (by decide +kernel)
private theorem t424701_424702 : SumOk 7670652 130367 2769 2689 81 (-2690) := Fast.checkedFast (by decide +kernel)
private theorem t424700_424702 : SumOk 7670652 130367 2769 2497 273 (-3423) := join (v:=7670652) (i:=130367) (s:=2769) (a:=2497) (n:=192) (m:=81) (z:=(-733)) (w:=(-2690)) t424700_424701 t424701_424702
private theorem t424698_424702 : SumOk 7670652 130367 2769 2113 657 (-1704) := join (v:=7670652) (i:=130367) (s:=2769) (a:=2113) (n:=384) (m:=273) (z:=1719) (w:=(-3423)) t424698_424700 t424700_424702
private theorem t424694_424702 : SumOk 7670652 130367 2769 1345 1425 (-8819) := join (v:=7670652) (i:=130367) (s:=2769) (a:=1345) (n:=768) (m:=657) (z:=(-7115)) (w:=(-1704)) t424694_424698 t424698_424702
private theorem t424687_424702 : SumOk 7670652 130367 2769 1 2769 1 := join (v:=7670652) (i:=130367) (s:=2769) (a:=1) (n:=1344) (m:=1425) (z:=8820) (w:=(-8819)) t424687_424694 t424694_424702
public theorem p25 : SumOk 7670652 130367 2769 1 2769 1 := t424687_424702
private theorem t424702_424703 : SumOk 7670535 130369 2769 1 192 (-105413) := Fast.checkedFast (by decide +kernel)
private theorem t424703_424704 : SumOk 7670535 130369 2769 193 192 111571 := Fast.checkedFast (by decide +kernel)
private theorem t424702_424704 : SumOk 7670535 130369 2769 1 384 6158 := join (v:=7670535) (i:=130369) (s:=2769) (a:=1) (n:=192) (m:=192) (z:=(-105413)) (w:=111571) t424702_424703 t424703_424704
public theorem p26 : SumOk 7670535 130369 2769 1 384 6158 := t424702_424704
end ButheNumeric.SparseBlock1105
