module
public import FastNumeric
namespace ButheNumeric.SparseBlock1092
private theorem t419328_419329 : SumOk 7925625 126173 2815 2113 192 (-584) := Fast.checkedFast (by decide +kernel)
private theorem t419329_419330 : SumOk 7925625 126173 2815 2305 192 1356 := Fast.checkedFast (by decide +kernel)
private theorem t419328_419330 : SumOk 7925625 126173 2815 2113 384 772 := join (v:=7925625) (i:=126173) (s:=2815) (a:=2113) (n:=192) (m:=192) (z:=(-584)) (w:=1356) t419328_419329 t419329_419330
private theorem t419330_419331 : SumOk 7925625 126173 2815 2497 192 1382 := Fast.checkedFast (by decide +kernel)
private theorem t419331_419332 : SumOk 7925625 126173 2815 2689 127 (-4443) := Fast.checkedFast (by decide +kernel)
private theorem t419330_419332 : SumOk 7925625 126173 2815 2497 319 (-3061) := join (v:=7925625) (i:=126173) (s:=2815) (a:=2497) (n:=192) (m:=127) (z:=1382) (w:=(-4443)) t419330_419331 t419331_419332
private theorem t419328_419332 : SumOk 7925625 126173 2815 2113 703 (-2289) := join (v:=7925625) (i:=126173) (s:=2815) (a:=2113) (n:=384) (m:=319) (z:=772) (w:=(-3061)) t419328_419330 t419330_419332
public theorem p0 : SumOk 7925625 126173 2815 2113 703 (-2289) := t419328_419332
private theorem t419332_419333 : SumOk 7923993 126199 2814 1 192 (-109174) := Fast.checkedFast (by decide +kernel)
private theorem t419333_419334 : SumOk 7923993 126199 2814 193 192 115093 := Fast.checkedFast (by decide +kernel)
private theorem t419334_419335 : SumOk 7923993 126199 2814 385 192 75498 := Fast.checkedFast (by decide +kernel)
private theorem t419333_419335 : SumOk 7923993 126199 2814 193 384 190591 := join (v:=7923993) (i:=126199) (s:=2814) (a:=193) (n:=192) (m:=192) (z:=115093) (w:=75498) t419333_419334 t419334_419335
private theorem t419332_419335 : SumOk 7923993 126199 2814 1 576 81417 := join (v:=7923993) (i:=126199) (s:=2814) (a:=1) (n:=192) (m:=384) (z:=(-109174)) (w:=190591) t419332_419333 t419333_419335
private theorem t419335_419336 : SumOk 7923993 126199 2814 577 192 (-79664) := Fast.checkedFast (by decide +kernel)
private theorem t419336_419337 : SumOk 7923993 126199 2814 769 192 36717 := Fast.checkedFast (by decide +kernel)
private theorem t419335_419337 : SumOk 7923993 126199 2814 577 384 (-42947) := join (v:=7923993) (i:=126199) (s:=2814) (a:=577) (n:=192) (m:=192) (z:=(-79664)) (w:=36717) t419335_419336 t419336_419337
private theorem t419337_419338 : SumOk 7923993 126199 2814 961 192 (-52668) := Fast.checkedFast (by decide +kernel)
private theorem t419338_419339 : SumOk 7923993 126199 2814 1153 192 23203 := Fast.checkedFast (by decide +kernel)
private theorem t419337_419339 : SumOk 7923993 126199 2814 961 384 (-29465) := join (v:=7923993) (i:=126199) (s:=2814) (a:=961) (n:=192) (m:=192) (z:=(-52668)) (w:=23203) t419337_419338 t419338_419339
private theorem t419335_419339 : SumOk 7923993 126199 2814 577 768 (-72412) := join (v:=7923993) (i:=126199) (s:=2814) (a:=577) (n:=384) (m:=384) (z:=(-42947)) (w:=(-29465)) t419335_419337 t419337_419339
private theorem t419332_419339 : SumOk 7923993 126199 2814 1 1344 9005 := join (v:=7923993) (i:=126199) (s:=2814) (a:=1) (n:=576) (m:=768) (z:=81417) (w:=(-72412)) t419332_419335 t419335_419339
private theorem t419339_419340 : SumOk 7923993 126199 2814 1345 192 (-919) := Fast.checkedFast (by decide +kernel)
private theorem t419340_419341 : SumOk 7923993 126199 2814 1537 192 (-14010) := Fast.checkedFast (by decide +kernel)
private theorem t419339_419341 : SumOk 7923993 126199 2814 1345 384 (-14929) := join (v:=7923993) (i:=126199) (s:=2814) (a:=1345) (n:=192) (m:=192) (z:=(-919)) (w:=(-14010)) t419339_419340 t419340_419341
private theorem t419341_419342 : SumOk 7923993 126199 2814 1729 192 2816 := Fast.checkedFast (by decide +kernel)
private theorem t419342_419343 : SumOk 7923993 126199 2814 1921 192 5380 := Fast.checkedFast (by decide +kernel)
private theorem t419341_419343 : SumOk 7923993 126199 2814 1729 384 8196 := join (v:=7923993) (i:=126199) (s:=2814) (a:=1729) (n:=192) (m:=192) (z:=2816) (w:=5380) t419341_419342 t419342_419343
private theorem t419339_419343 : SumOk 7923993 126199 2814 1345 768 (-6733) := join (v:=7923993) (i:=126199) (s:=2814) (a:=1345) (n:=384) (m:=384) (z:=(-14929)) (w:=8196) t419339_419341 t419341_419343
private theorem t419343_419344 : SumOk 7923993 126199 2814 2113 192 (-562) := Fast.checkedFast (by decide +kernel)
private theorem t419344_419345 : SumOk 7923993 126199 2814 2305 192 1345 := Fast.checkedFast (by decide +kernel)
private theorem t419343_419345 : SumOk 7923993 126199 2814 2113 384 783 := join (v:=7923993) (i:=126199) (s:=2814) (a:=2113) (n:=192) (m:=192) (z:=(-562)) (w:=1345) t419343_419344 t419344_419345
private theorem t419345_419346 : SumOk 7923993 126199 2814 2497 192 1377 := Fast.checkedFast (by decide +kernel)
private theorem t419346_419347 : SumOk 7923993 126199 2814 2689 126 (-4431) := Fast.checkedFast (by decide +kernel)
private theorem t419345_419347 : SumOk 7923993 126199 2814 2497 318 (-3054) := join (v:=7923993) (i:=126199) (s:=2814) (a:=2497) (n:=192) (m:=126) (z:=1377) (w:=(-4431)) t419345_419346 t419346_419347
private theorem t419343_419347 : SumOk 7923993 126199 2814 2113 702 (-2271) := join (v:=7923993) (i:=126199) (s:=2814) (a:=2113) (n:=384) (m:=318) (z:=783) (w:=(-3054)) t419343_419345 t419345_419347
private theorem t419339_419347 : SumOk 7923993 126199 2814 1345 1470 (-9004) := join (v:=7923993) (i:=126199) (s:=2814) (a:=1345) (n:=768) (m:=702) (z:=(-6733)) (w:=(-2271)) t419339_419343 t419343_419347
private theorem t419332_419347 : SumOk 7923993 126199 2814 1 2814 1 := join (v:=7923993) (i:=126199) (s:=2814) (a:=1) (n:=1344) (m:=1470) (z:=9005) (w:=(-9004)) t419332_419339 t419339_419347
public theorem p1 : SumOk 7923993 126199 2814 1 2814 1 := t419332_419347
private theorem t419347_419348 : SumOk 7923239 126211 2814 1 192 (-109140) := Fast.checkedFast (by decide +kernel)
private theorem t419348_419349 : SumOk 7923239 126211 2814 193 192 115071 := Fast.checkedFast (by decide +kernel)
private theorem t419349_419350 : SumOk 7923239 126211 2814 385 192 75489 := Fast.checkedFast (by decide +kernel)
private theorem t419348_419350 : SumOk 7923239 126211 2814 193 384 190560 := join (v:=7923239) (i:=126211) (s:=2814) (a:=193) (n:=192) (m:=192) (z:=115071) (w:=75489) t419348_419349 t419349_419350
private theorem t419347_419350 : SumOk 7923239 126211 2814 1 576 81420 := join (v:=7923239) (i:=126211) (s:=2814) (a:=1) (n:=192) (m:=384) (z:=(-109140)) (w:=190560) t419347_419348 t419348_419350
private theorem t419350_419351 : SumOk 7923239 126211 2814 577 192 (-79671) := Fast.checkedFast (by decide +kernel)
private theorem t419351_419352 : SumOk 7923239 126211 2814 769 192 36704 := Fast.checkedFast (by decide +kernel)
private theorem t419350_419352 : SumOk 7923239 126211 2814 577 384 (-42967) := join (v:=7923239) (i:=126211) (s:=2814) (a:=577) (n:=192) (m:=192) (z:=(-79671)) (w:=36704) t419350_419351 t419351_419352
private theorem t419352_419353 : SumOk 7923239 126211 2814 961 192 (-52657) := Fast.checkedFast (by decide +kernel)
private theorem t419353_419354 : SumOk 7923239 126211 2814 1153 192 23203 := Fast.checkedFast (by decide +kernel)
private theorem t419352_419354 : SumOk 7923239 126211 2814 961 384 (-29454) := join (v:=7923239) (i:=126211) (s:=2814) (a:=961) (n:=192) (m:=192) (z:=(-52657)) (w:=23203) t419352_419353 t419353_419354
private theorem t419350_419354 : SumOk 7923239 126211 2814 577 768 (-72421) := join (v:=7923239) (i:=126211) (s:=2814) (a:=577) (n:=384) (m:=384) (z:=(-42967)) (w:=(-29454)) t419350_419352 t419352_419354
private theorem t419347_419354 : SumOk 7923239 126211 2814 1 1344 8999 := join (v:=7923239) (i:=126211) (s:=2814) (a:=1) (n:=576) (m:=768) (z:=81420) (w:=(-72421)) t419347_419350 t419350_419354
private theorem t419354_419355 : SumOk 7923239 126211 2814 1345 192 (-926) := Fast.checkedFast (by decide +kernel)
private theorem t419355_419356 : SumOk 7923239 126211 2814 1537 192 (-14009) := Fast.checkedFast (by decide +kernel)
private theorem t419354_419356 : SumOk 7923239 126211 2814 1345 384 (-14935) := join (v:=7923239) (i:=126211) (s:=2814) (a:=1345) (n:=192) (m:=192) (z:=(-926)) (w:=(-14009)) t419354_419355 t419355_419356
private theorem t419356_419357 : SumOk 7923239 126211 2814 1729 192 2827 := Fast.checkedFast (by decide +kernel)
private theorem t419357_419358 : SumOk 7923239 126211 2814 1921 192 5382 := Fast.checkedFast (by decide +kernel)
private theorem t419356_419358 : SumOk 7923239 126211 2814 1729 384 8209 := join (v:=7923239) (i:=126211) (s:=2814) (a:=1729) (n:=192) (m:=192) (z:=2827) (w:=5382) t419356_419357 t419357_419358
private theorem t419354_419358 : SumOk 7923239 126211 2814 1345 768 (-6726) := join (v:=7923239) (i:=126211) (s:=2814) (a:=1345) (n:=384) (m:=384) (z:=(-14935)) (w:=8209) t419354_419356 t419356_419358
private theorem t419358_419359 : SumOk 7923239 126211 2814 2113 192 (-565) := Fast.checkedFast (by decide +kernel)
private theorem t419359_419360 : SumOk 7923239 126211 2814 2305 192 1348 := Fast.checkedFast (by decide +kernel)
private theorem t419358_419360 : SumOk 7923239 126211 2814 2113 384 783 := join (v:=7923239) (i:=126211) (s:=2814) (a:=2113) (n:=192) (m:=192) (z:=(-565)) (w:=1348) t419358_419359 t419359_419360
private theorem t419360_419361 : SumOk 7923239 126211 2814 2497 192 1374 := Fast.checkedFast (by decide +kernel)
private theorem t419361_419362 : SumOk 7923239 126211 2814 2689 126 (-4429) := Fast.checkedFast (by decide +kernel)
private theorem t419360_419362 : SumOk 7923239 126211 2814 2497 318 (-3055) := join (v:=7923239) (i:=126211) (s:=2814) (a:=2497) (n:=192) (m:=126) (z:=1374) (w:=(-4429)) t419360_419361 t419361_419362
private theorem t419358_419362 : SumOk 7923239 126211 2814 2113 702 (-2272) := join (v:=7923239) (i:=126211) (s:=2814) (a:=2113) (n:=384) (m:=318) (z:=783) (w:=(-3055)) t419358_419360 t419360_419362
private theorem t419354_419362 : SumOk 7923239 126211 2814 1345 1470 (-8998) := join (v:=7923239) (i:=126211) (s:=2814) (a:=1345) (n:=768) (m:=702) (z:=(-6726)) (w:=(-2272)) t419354_419358 t419358_419362
private theorem t419347_419362 : SumOk 7923239 126211 2814 1 2814 1 := join (v:=7923239) (i:=126211) (s:=2814) (a:=1) (n:=1344) (m:=1470) (z:=8999) (w:=(-8998)) t419347_419354 t419354_419362
public theorem p2 : SumOk 7923239 126211 2814 1 2814 1 := t419347_419362
private theorem t419362_419363 : SumOk 7922486 126223 2814 1 192 (-109117) := Fast.checkedFast (by decide +kernel)
private theorem t419363_419364 : SumOk 7922486 126223 2814 193 192 115065 := Fast.checkedFast (by decide +kernel)
private theorem t419364_419365 : SumOk 7922486 126223 2814 385 192 75467 := Fast.checkedFast (by decide +kernel)
private theorem t419363_419365 : SumOk 7922486 126223 2814 193 384 190532 := join (v:=7922486) (i:=126223) (s:=2814) (a:=193) (n:=192) (m:=192) (z:=115065) (w:=75467) t419363_419364 t419364_419365
private theorem t419362_419365 : SumOk 7922486 126223 2814 1 576 81415 := join (v:=7922486) (i:=126223) (s:=2814) (a:=1) (n:=192) (m:=384) (z:=(-109117)) (w:=190532) t419362_419363 t419363_419365
private theorem t419365_419366 : SumOk 7922486 126223 2814 577 192 (-79673) := Fast.checkedFast (by decide +kernel)
private theorem t419366_419367 : SumOk 7922486 126223 2814 769 192 36702 := Fast.checkedFast (by decide +kernel)
private theorem t419365_419367 : SumOk 7922486 126223 2814 577 384 (-42971) := join (v:=7922486) (i:=126223) (s:=2814) (a:=577) (n:=192) (m:=192) (z:=(-79673)) (w:=36702) t419365_419366 t419366_419367
private theorem t419367_419368 : SumOk 7922486 126223 2814 961 192 (-52656) := Fast.checkedFast (by decide +kernel)
private theorem t419368_419369 : SumOk 7922486 126223 2814 1153 192 23207 := Fast.checkedFast (by decide +kernel)
private theorem t419367_419369 : SumOk 7922486 126223 2814 961 384 (-29449) := join (v:=7922486) (i:=126223) (s:=2814) (a:=961) (n:=192) (m:=192) (z:=(-52656)) (w:=23207) t419367_419368 t419368_419369
private theorem t419365_419369 : SumOk 7922486 126223 2814 577 768 (-72420) := join (v:=7922486) (i:=126223) (s:=2814) (a:=577) (n:=384) (m:=384) (z:=(-42971)) (w:=(-29449)) t419365_419367 t419367_419369
private theorem t419362_419369 : SumOk 7922486 126223 2814 1 1344 8995 := join (v:=7922486) (i:=126223) (s:=2814) (a:=1) (n:=576) (m:=768) (z:=81415) (w:=(-72420)) t419362_419365 t419365_419369
private theorem t419369_419370 : SumOk 7922486 126223 2814 1345 192 (-913) := Fast.checkedFast (by decide +kernel)
private theorem t419370_419371 : SumOk 7922486 126223 2814 1537 192 (-14012) := Fast.checkedFast (by decide +kernel)
private theorem t419369_419371 : SumOk 7922486 126223 2814 1345 384 (-14925) := join (v:=7922486) (i:=126223) (s:=2814) (a:=1345) (n:=192) (m:=192) (z:=(-913)) (w:=(-14012)) t419369_419370 t419370_419371
private theorem t419371_419372 : SumOk 7922486 126223 2814 1729 192 2822 := Fast.checkedFast (by decide +kernel)
private theorem t419372_419373 : SumOk 7922486 126223 2814 1921 192 5372 := Fast.checkedFast (by decide +kernel)
private theorem t419371_419373 : SumOk 7922486 126223 2814 1729 384 8194 := join (v:=7922486) (i:=126223) (s:=2814) (a:=1729) (n:=192) (m:=192) (z:=2822) (w:=5372) t419371_419372 t419372_419373
private theorem t419369_419373 : SumOk 7922486 126223 2814 1345 768 (-6731) := join (v:=7922486) (i:=126223) (s:=2814) (a:=1345) (n:=384) (m:=384) (z:=(-14925)) (w:=8194) t419369_419371 t419371_419373
private theorem t419373_419374 : SumOk 7922486 126223 2814 2113 192 (-552) := Fast.checkedFast (by decide +kernel)
private theorem t419374_419375 : SumOk 7922486 126223 2814 2305 192 1353 := Fast.checkedFast (by decide +kernel)
private theorem t419373_419375 : SumOk 7922486 126223 2814 2113 384 801 := join (v:=7922486) (i:=126223) (s:=2814) (a:=2113) (n:=192) (m:=192) (z:=(-552)) (w:=1353) t419373_419374 t419374_419375
private theorem t419375_419376 : SumOk 7922486 126223 2814 2497 192 1358 := Fast.checkedFast (by decide +kernel)
private theorem t419376_419377 : SumOk 7922486 126223 2814 2689 126 (-4422) := Fast.checkedFast (by decide +kernel)
private theorem t419375_419377 : SumOk 7922486 126223 2814 2497 318 (-3064) := join (v:=7922486) (i:=126223) (s:=2814) (a:=2497) (n:=192) (m:=126) (z:=1358) (w:=(-4422)) t419375_419376 t419376_419377
private theorem t419373_419377 : SumOk 7922486 126223 2814 2113 702 (-2263) := join (v:=7922486) (i:=126223) (s:=2814) (a:=2113) (n:=384) (m:=318) (z:=801) (w:=(-3064)) t419373_419375 t419375_419377
private theorem t419369_419377 : SumOk 7922486 126223 2814 1345 1470 (-8994) := join (v:=7922486) (i:=126223) (s:=2814) (a:=1345) (n:=768) (m:=702) (z:=(-6731)) (w:=(-2263)) t419369_419373 t419373_419377
private theorem t419362_419377 : SumOk 7922486 126223 2814 1 2814 1 := join (v:=7922486) (i:=126223) (s:=2814) (a:=1) (n:=1344) (m:=1470) (z:=8995) (w:=(-8994)) t419362_419369 t419369_419377
public theorem p3 : SumOk 7922486 126223 2814 1 2814 1 := t419362_419377
private theorem t419377_419378 : SumOk 7922235 126227 2814 1 192 (-109121) := Fast.checkedFast (by decide +kernel)
private theorem t419378_419379 : SumOk 7922235 126227 2814 193 192 115062 := Fast.checkedFast (by decide +kernel)
private theorem t419379_419380 : SumOk 7922235 126227 2814 385 192 75459 := Fast.checkedFast (by decide +kernel)
private theorem t419378_419380 : SumOk 7922235 126227 2814 193 384 190521 := join (v:=7922235) (i:=126227) (s:=2814) (a:=193) (n:=192) (m:=192) (z:=115062) (w:=75459) t419378_419379 t419379_419380
private theorem t419377_419380 : SumOk 7922235 126227 2814 1 576 81400 := join (v:=7922235) (i:=126227) (s:=2814) (a:=1) (n:=192) (m:=384) (z:=(-109121)) (w:=190521) t419377_419378 t419378_419380
private theorem t419380_419381 : SumOk 7922235 126227 2814 577 192 (-79666) := Fast.checkedFast (by decide +kernel)
private theorem t419381_419382 : SumOk 7922235 126227 2814 769 192 36710 := Fast.checkedFast (by decide +kernel)
private theorem t419380_419382 : SumOk 7922235 126227 2814 577 384 (-42956) := join (v:=7922235) (i:=126227) (s:=2814) (a:=577) (n:=192) (m:=192) (z:=(-79666)) (w:=36710) t419380_419381 t419381_419382
private theorem t419382_419383 : SumOk 7922235 126227 2814 961 192 (-52652) := Fast.checkedFast (by decide +kernel)
private theorem t419383_419384 : SumOk 7922235 126227 2814 1153 192 23202 := Fast.checkedFast (by decide +kernel)
private theorem t419382_419384 : SumOk 7922235 126227 2814 961 384 (-29450) := join (v:=7922235) (i:=126227) (s:=2814) (a:=961) (n:=192) (m:=192) (z:=(-52652)) (w:=23202) t419382_419383 t419383_419384
private theorem t419380_419384 : SumOk 7922235 126227 2814 577 768 (-72406) := join (v:=7922235) (i:=126227) (s:=2814) (a:=577) (n:=384) (m:=384) (z:=(-42956)) (w:=(-29450)) t419380_419382 t419382_419384
private theorem t419377_419384 : SumOk 7922235 126227 2814 1 1344 8994 := join (v:=7922235) (i:=126227) (s:=2814) (a:=1) (n:=576) (m:=768) (z:=81400) (w:=(-72406)) t419377_419380 t419380_419384
private theorem t419384_419385 : SumOk 7922235 126227 2814 1345 192 (-916) := Fast.checkedFast (by decide +kernel)
private theorem t419385_419386 : SumOk 7922235 126227 2814 1537 192 (-14008) := Fast.checkedFast (by decide +kernel)
private theorem t419384_419386 : SumOk 7922235 126227 2814 1345 384 (-14924) := join (v:=7922235) (i:=126227) (s:=2814) (a:=1345) (n:=192) (m:=192) (z:=(-916)) (w:=(-14008)) t419384_419385 t419385_419386
private theorem t419386_419387 : SumOk 7922235 126227 2814 1729 192 2818 := Fast.checkedFast (by decide +kernel)
private theorem t419387_419388 : SumOk 7922235 126227 2814 1921 192 5375 := Fast.checkedFast (by decide +kernel)
private theorem t419386_419388 : SumOk 7922235 126227 2814 1729 384 8193 := join (v:=7922235) (i:=126227) (s:=2814) (a:=1729) (n:=192) (m:=192) (z:=2818) (w:=5375) t419386_419387 t419387_419388
private theorem t419384_419388 : SumOk 7922235 126227 2814 1345 768 (-6731) := join (v:=7922235) (i:=126227) (s:=2814) (a:=1345) (n:=384) (m:=384) (z:=(-14924)) (w:=8193) t419384_419386 t419386_419388
private theorem t419388_419389 : SumOk 7922235 126227 2814 2113 192 (-549) := Fast.checkedFast (by decide +kernel)
private theorem t419389_419390 : SumOk 7922235 126227 2814 2305 192 1352 := Fast.checkedFast (by decide +kernel)
private theorem t419388_419390 : SumOk 7922235 126227 2814 2113 384 803 := join (v:=7922235) (i:=126227) (s:=2814) (a:=2113) (n:=192) (m:=192) (z:=(-549)) (w:=1352) t419388_419389 t419389_419390
private theorem t419390_419391 : SumOk 7922235 126227 2814 2497 192 1358 := Fast.checkedFast (by decide +kernel)
private theorem t419391_419392 : SumOk 7922235 126227 2814 2689 126 (-4423) := Fast.checkedFast (by decide +kernel)
private theorem t419390_419392 : SumOk 7922235 126227 2814 2497 318 (-3065) := join (v:=7922235) (i:=126227) (s:=2814) (a:=2497) (n:=192) (m:=126) (z:=1358) (w:=(-4423)) t419390_419391 t419391_419392
private theorem t419388_419392 : SumOk 7922235 126227 2814 2113 702 (-2262) := join (v:=7922235) (i:=126227) (s:=2814) (a:=2113) (n:=384) (m:=318) (z:=803) (w:=(-3065)) t419388_419390 t419390_419392
private theorem t419384_419392 : SumOk 7922235 126227 2814 1345 1470 (-8993) := join (v:=7922235) (i:=126227) (s:=2814) (a:=1345) (n:=768) (m:=702) (z:=(-6731)) (w:=(-2262)) t419384_419388 t419388_419392
private theorem t419377_419392 : SumOk 7922235 126227 2814 1 2814 1 := join (v:=7922235) (i:=126227) (s:=2814) (a:=1) (n:=1344) (m:=1470) (z:=8994) (w:=(-8993)) t419377_419384 t419384_419392
public theorem p4 : SumOk 7922235 126227 2814 1 2814 1 := t419377_419392
private theorem t419392_419393 : SumOk 7922109 126229 2814 1 192 (-109107) := Fast.checkedFast (by decide +kernel)
private theorem t419393_419394 : SumOk 7922109 126229 2814 193 192 115066 := Fast.checkedFast (by decide +kernel)
private theorem t419394_419395 : SumOk 7922109 126229 2814 385 192 75467 := Fast.checkedFast (by decide +kernel)
private theorem t419393_419395 : SumOk 7922109 126229 2814 193 384 190533 := join (v:=7922109) (i:=126229) (s:=2814) (a:=193) (n:=192) (m:=192) (z:=115066) (w:=75467) t419393_419394 t419394_419395
private theorem t419392_419395 : SumOk 7922109 126229 2814 1 576 81426 := join (v:=7922109) (i:=126229) (s:=2814) (a:=1) (n:=192) (m:=384) (z:=(-109107)) (w:=190533) t419392_419393 t419393_419395
private theorem t419395_419396 : SumOk 7922109 126229 2814 577 192 (-79662) := Fast.checkedFast (by decide +kernel)
private theorem t419396_419397 : SumOk 7922109 126229 2814 769 192 36711 := Fast.checkedFast (by decide +kernel)
private theorem t419395_419397 : SumOk 7922109 126229 2814 577 384 (-42951) := join (v:=7922109) (i:=126229) (s:=2814) (a:=577) (n:=192) (m:=192) (z:=(-79662)) (w:=36711) t419395_419396 t419396_419397
private theorem t419397_419398 : SumOk 7922109 126229 2814 961 192 (-52651) := Fast.checkedFast (by decide +kernel)
private theorem t419398_419399 : SumOk 7922109 126229 2814 1153 192 23203 := Fast.checkedFast (by decide +kernel)
private theorem t419397_419399 : SumOk 7922109 126229 2814 961 384 (-29448) := join (v:=7922109) (i:=126229) (s:=2814) (a:=961) (n:=192) (m:=192) (z:=(-52651)) (w:=23203) t419397_419398 t419398_419399
private theorem t419395_419399 : SumOk 7922109 126229 2814 577 768 (-72399) := join (v:=7922109) (i:=126229) (s:=2814) (a:=577) (n:=384) (m:=384) (z:=(-42951)) (w:=(-29448)) t419395_419397 t419397_419399
private theorem t419392_419399 : SumOk 7922109 126229 2814 1 1344 9027 := join (v:=7922109) (i:=126229) (s:=2814) (a:=1) (n:=576) (m:=768) (z:=81426) (w:=(-72399)) t419392_419395 t419395_419399
private theorem t419399_419400 : SumOk 7922109 126229 2814 1345 192 (-919) := Fast.checkedFast (by decide +kernel)
private theorem t419400_419401 : SumOk 7922109 126229 2814 1537 192 (-14013) := Fast.checkedFast (by decide +kernel)
private theorem t419399_419401 : SumOk 7922109 126229 2814 1345 384 (-14932) := join (v:=7922109) (i:=126229) (s:=2814) (a:=1345) (n:=192) (m:=192) (z:=(-919)) (w:=(-14013)) t419399_419400 t419400_419401
private theorem t419401_419402 : SumOk 7922109 126229 2814 1729 192 2812 := Fast.checkedFast (by decide +kernel)
private theorem t419402_419403 : SumOk 7922109 126229 2814 1921 192 5369 := Fast.checkedFast (by decide +kernel)
private theorem t419401_419403 : SumOk 7922109 126229 2814 1729 384 8181 := join (v:=7922109) (i:=126229) (s:=2814) (a:=1729) (n:=192) (m:=192) (z:=2812) (w:=5369) t419401_419402 t419402_419403
private theorem t419399_419403 : SumOk 7922109 126229 2814 1345 768 (-6751) := join (v:=7922109) (i:=126229) (s:=2814) (a:=1345) (n:=384) (m:=384) (z:=(-14932)) (w:=8181) t419399_419401 t419401_419403
private theorem t419403_419404 : SumOk 7922109 126229 2814 2113 192 (-549) := Fast.checkedFast (by decide +kernel)
private theorem t419404_419405 : SumOk 7922109 126229 2814 2305 192 1347 := Fast.checkedFast (by decide +kernel)
private theorem t419403_419405 : SumOk 7922109 126229 2814 2113 384 798 := join (v:=7922109) (i:=126229) (s:=2814) (a:=2113) (n:=192) (m:=192) (z:=(-549)) (w:=1347) t419403_419404 t419404_419405
private theorem t419405_419406 : SumOk 7922109 126229 2814 2497 192 1349 := Fast.checkedFast (by decide +kernel)
private theorem t419406_419407 : SumOk 7922109 126229 2814 2689 126 (-4422) := Fast.checkedFast (by decide +kernel)
private theorem t419405_419407 : SumOk 7922109 126229 2814 2497 318 (-3073) := join (v:=7922109) (i:=126229) (s:=2814) (a:=2497) (n:=192) (m:=126) (z:=1349) (w:=(-4422)) t419405_419406 t419406_419407
private theorem t419403_419407 : SumOk 7922109 126229 2814 2113 702 (-2275) := join (v:=7922109) (i:=126229) (s:=2814) (a:=2113) (n:=384) (m:=318) (z:=798) (w:=(-3073)) t419403_419405 t419405_419407
private theorem t419399_419407 : SumOk 7922109 126229 2814 1345 1470 (-9026) := join (v:=7922109) (i:=126229) (s:=2814) (a:=1345) (n:=768) (m:=702) (z:=(-6751)) (w:=(-2275)) t419399_419403 t419403_419407
private theorem t419392_419407 : SumOk 7922109 126229 2814 1 2814 1 := join (v:=7922109) (i:=126229) (s:=2814) (a:=1) (n:=1344) (m:=1470) (z:=9027) (w:=(-9026)) t419392_419399 t419399_419407
public theorem p5 : SumOk 7922109 126229 2814 1 2814 1 := t419392_419407
private theorem t419407_419408 : SumOk 7921858 126233 2814 1 192 (-109099) := Fast.checkedFast (by decide +kernel)
private theorem t419408_419409 : SumOk 7921858 126233 2814 193 192 115069 := Fast.checkedFast (by decide +kernel)
private theorem t419409_419410 : SumOk 7921858 126233 2814 385 192 75462 := Fast.checkedFast (by decide +kernel)
private theorem t419408_419410 : SumOk 7921858 126233 2814 193 384 190531 := join (v:=7921858) (i:=126233) (s:=2814) (a:=193) (n:=192) (m:=192) (z:=115069) (w:=75462) t419408_419409 t419409_419410
private theorem t419407_419410 : SumOk 7921858 126233 2814 1 576 81432 := join (v:=7921858) (i:=126233) (s:=2814) (a:=1) (n:=192) (m:=384) (z:=(-109099)) (w:=190531) t419407_419408 t419408_419410
private theorem t419410_419411 : SumOk 7921858 126233 2814 577 192 (-79672) := Fast.checkedFast (by decide +kernel)
private theorem t419411_419412 : SumOk 7921858 126233 2814 769 192 36703 := Fast.checkedFast (by decide +kernel)
private theorem t419410_419412 : SumOk 7921858 126233 2814 577 384 (-42969) := join (v:=7921858) (i:=126233) (s:=2814) (a:=577) (n:=192) (m:=192) (z:=(-79672)) (w:=36703) t419410_419411 t419411_419412
private theorem t419412_419413 : SumOk 7921858 126233 2814 961 192 (-52647) := Fast.checkedFast (by decide +kernel)
private theorem t419413_419414 : SumOk 7921858 126233 2814 1153 192 23209 := Fast.checkedFast (by decide +kernel)
private theorem t419412_419414 : SumOk 7921858 126233 2814 961 384 (-29438) := join (v:=7921858) (i:=126233) (s:=2814) (a:=961) (n:=192) (m:=192) (z:=(-52647)) (w:=23209) t419412_419413 t419413_419414
private theorem t419410_419414 : SumOk 7921858 126233 2814 577 768 (-72407) := join (v:=7921858) (i:=126233) (s:=2814) (a:=577) (n:=384) (m:=384) (z:=(-42969)) (w:=(-29438)) t419410_419412 t419412_419414
private theorem t419407_419414 : SumOk 7921858 126233 2814 1 1344 9025 := join (v:=7921858) (i:=126233) (s:=2814) (a:=1) (n:=576) (m:=768) (z:=81432) (w:=(-72407)) t419407_419410 t419410_419414
private theorem t419414_419415 : SumOk 7921858 126233 2814 1345 192 (-923) := Fast.checkedFast (by decide +kernel)
private theorem t419415_419416 : SumOk 7921858 126233 2814 1537 192 (-14021) := Fast.checkedFast (by decide +kernel)
private theorem t419414_419416 : SumOk 7921858 126233 2814 1345 384 (-14944) := join (v:=7921858) (i:=126233) (s:=2814) (a:=1345) (n:=192) (m:=192) (z:=(-923)) (w:=(-14021)) t419414_419415 t419415_419416
private theorem t419416_419417 : SumOk 7921858 126233 2814 1729 192 2807 := Fast.checkedFast (by decide +kernel)
private theorem t419417_419418 : SumOk 7921858 126233 2814 1921 192 5376 := Fast.checkedFast (by decide +kernel)
private theorem t419416_419418 : SumOk 7921858 126233 2814 1729 384 8183 := join (v:=7921858) (i:=126233) (s:=2814) (a:=1729) (n:=192) (m:=192) (z:=2807) (w:=5376) t419416_419417 t419417_419418
private theorem t419414_419418 : SumOk 7921858 126233 2814 1345 768 (-6761) := join (v:=7921858) (i:=126233) (s:=2814) (a:=1345) (n:=384) (m:=384) (z:=(-14944)) (w:=8183) t419414_419416 t419416_419418
private theorem t419418_419419 : SumOk 7921858 126233 2814 2113 192 (-549) := Fast.checkedFast (by decide +kernel)
private theorem t419419_419420 : SumOk 7921858 126233 2814 2305 192 1351 := Fast.checkedFast (by decide +kernel)
private theorem t419418_419420 : SumOk 7921858 126233 2814 2113 384 802 := join (v:=7921858) (i:=126233) (s:=2814) (a:=2113) (n:=192) (m:=192) (z:=(-549)) (w:=1351) t419418_419419 t419419_419420
private theorem t419420_419421 : SumOk 7921858 126233 2814 2497 192 1353 := Fast.checkedFast (by decide +kernel)
private theorem t419421_419422 : SumOk 7921858 126233 2814 2689 126 (-4418) := Fast.checkedFast (by decide +kernel)
private theorem t419420_419422 : SumOk 7921858 126233 2814 2497 318 (-3065) := join (v:=7921858) (i:=126233) (s:=2814) (a:=2497) (n:=192) (m:=126) (z:=1353) (w:=(-4418)) t419420_419421 t419421_419422
private theorem t419418_419422 : SumOk 7921858 126233 2814 2113 702 (-2263) := join (v:=7921858) (i:=126233) (s:=2814) (a:=2113) (n:=384) (m:=318) (z:=802) (w:=(-3065)) t419418_419420 t419420_419422
private theorem t419414_419422 : SumOk 7921858 126233 2814 1345 1470 (-9024) := join (v:=7921858) (i:=126233) (s:=2814) (a:=1345) (n:=768) (m:=702) (z:=(-6761)) (w:=(-2263)) t419414_419418 t419418_419422
private theorem t419407_419422 : SumOk 7921858 126233 2814 1 2814 1 := join (v:=7921858) (i:=126233) (s:=2814) (a:=1) (n:=1344) (m:=1470) (z:=9025) (w:=(-9024)) t419407_419414 t419414_419422
public theorem p6 : SumOk 7921858 126233 2814 1 2814 1 := t419407_419422
private theorem t419422_419423 : SumOk 7921356 126241 2814 1 192 (-109101) := Fast.checkedFast (by decide +kernel)
private theorem t419423_419424 : SumOk 7921356 126241 2814 193 192 115065 := Fast.checkedFast (by decide +kernel)
private theorem t419424_419425 : SumOk 7921356 126241 2814 385 192 75440 := Fast.checkedFast (by decide +kernel)
private theorem t419423_419425 : SumOk 7921356 126241 2814 193 384 190505 := join (v:=7921356) (i:=126241) (s:=2814) (a:=193) (n:=192) (m:=192) (z:=115065) (w:=75440) t419423_419424 t419424_419425
private theorem t419422_419425 : SumOk 7921356 126241 2814 1 576 81404 := join (v:=7921356) (i:=126241) (s:=2814) (a:=1) (n:=192) (m:=384) (z:=(-109101)) (w:=190505) t419422_419423 t419423_419425
private theorem t419425_419426 : SumOk 7921356 126241 2814 577 192 (-79677) := Fast.checkedFast (by decide +kernel)
private theorem t419426_419427 : SumOk 7921356 126241 2814 769 192 36715 := Fast.checkedFast (by decide +kernel)
private theorem t419425_419427 : SumOk 7921356 126241 2814 577 384 (-42962) := join (v:=7921356) (i:=126241) (s:=2814) (a:=577) (n:=192) (m:=192) (z:=(-79677)) (w:=36715) t419425_419426 t419426_419427
private theorem t419427_419428 : SumOk 7921356 126241 2814 961 192 (-52645) := Fast.checkedFast (by decide +kernel)
private theorem t419428_419429 : SumOk 7921356 126241 2814 1153 192 23222 := Fast.checkedFast (by decide +kernel)
private theorem t419427_419429 : SumOk 7921356 126241 2814 961 384 (-29423) := join (v:=7921356) (i:=126241) (s:=2814) (a:=961) (n:=192) (m:=192) (z:=(-52645)) (w:=23222) t419427_419428 t419428_419429
private theorem t419425_419429 : SumOk 7921356 126241 2814 577 768 (-72385) := join (v:=7921356) (i:=126241) (s:=2814) (a:=577) (n:=384) (m:=384) (z:=(-42962)) (w:=(-29423)) t419425_419427 t419427_419429
private theorem t419422_419429 : SumOk 7921356 126241 2814 1 1344 9019 := join (v:=7921356) (i:=126241) (s:=2814) (a:=1) (n:=576) (m:=768) (z:=81404) (w:=(-72385)) t419422_419425 t419425_419429
private theorem t419429_419430 : SumOk 7921356 126241 2814 1345 192 (-906) := Fast.checkedFast (by decide +kernel)
private theorem t419430_419431 : SumOk 7921356 126241 2814 1537 192 (-14017) := Fast.checkedFast (by decide +kernel)
private theorem t419429_419431 : SumOk 7921356 126241 2814 1345 384 (-14923) := join (v:=7921356) (i:=126241) (s:=2814) (a:=1345) (n:=192) (m:=192) (z:=(-906)) (w:=(-14017)) t419429_419430 t419430_419431
private theorem t419431_419432 : SumOk 7921356 126241 2814 1729 192 2808 := Fast.checkedFast (by decide +kernel)
private theorem t419432_419433 : SumOk 7921356 126241 2814 1921 192 5382 := Fast.checkedFast (by decide +kernel)
private theorem t419431_419433 : SumOk 7921356 126241 2814 1729 384 8190 := join (v:=7921356) (i:=126241) (s:=2814) (a:=1729) (n:=192) (m:=192) (z:=2808) (w:=5382) t419431_419432 t419432_419433
private theorem t419429_419433 : SumOk 7921356 126241 2814 1345 768 (-6733) := join (v:=7921356) (i:=126241) (s:=2814) (a:=1345) (n:=384) (m:=384) (z:=(-14923)) (w:=8190) t419429_419431 t419431_419433
private theorem t419433_419434 : SumOk 7921356 126241 2814 2113 192 (-554) := Fast.checkedFast (by decide +kernel)
private theorem t419434_419435 : SumOk 7921356 126241 2814 2305 192 1338 := Fast.checkedFast (by decide +kernel)
private theorem t419433_419435 : SumOk 7921356 126241 2814 2113 384 784 := join (v:=7921356) (i:=126241) (s:=2814) (a:=2113) (n:=192) (m:=192) (z:=(-554)) (w:=1338) t419433_419434 t419434_419435
private theorem t419435_419436 : SumOk 7921356 126241 2814 2497 192 1347 := Fast.checkedFast (by decide +kernel)
private theorem t419436_419437 : SumOk 7921356 126241 2814 2689 126 (-4416) := Fast.checkedFast (by decide +kernel)
private theorem t419435_419437 : SumOk 7921356 126241 2814 2497 318 (-3069) := join (v:=7921356) (i:=126241) (s:=2814) (a:=2497) (n:=192) (m:=126) (z:=1347) (w:=(-4416)) t419435_419436 t419436_419437
private theorem t419433_419437 : SumOk 7921356 126241 2814 2113 702 (-2285) := join (v:=7921356) (i:=126241) (s:=2814) (a:=2113) (n:=384) (m:=318) (z:=784) (w:=(-3069)) t419433_419435 t419435_419437
private theorem t419429_419437 : SumOk 7921356 126241 2814 1345 1470 (-9018) := join (v:=7921356) (i:=126241) (s:=2814) (a:=1345) (n:=768) (m:=702) (z:=(-6733)) (w:=(-2285)) t419429_419433 t419433_419437
private theorem t419422_419437 : SumOk 7921356 126241 2814 1 2814 1 := join (v:=7921356) (i:=126241) (s:=2814) (a:=1) (n:=1344) (m:=1470) (z:=9019) (w:=(-9018)) t419422_419429 t419429_419437
public theorem p7 : SumOk 7921356 126241 2814 1 2814 1 := t419422_419437
private theorem t419437_419438 : SumOk 7920352 126257 2814 1 192 (-109121) := Fast.checkedFast (by decide +kernel)
private theorem t419438_419439 : SumOk 7920352 126257 2814 193 192 115088 := Fast.checkedFast (by decide +kernel)
private theorem t419439_419440 : SumOk 7920352 126257 2814 385 192 75442 := Fast.checkedFast (by decide +kernel)
private theorem t419438_419440 : SumOk 7920352 126257 2814 193 384 190530 := join (v:=7920352) (i:=126257) (s:=2814) (a:=193) (n:=192) (m:=192) (z:=115088) (w:=75442) t419438_419439 t419439_419440
private theorem t419437_419440 : SumOk 7920352 126257 2814 1 576 81409 := join (v:=7920352) (i:=126257) (s:=2814) (a:=1) (n:=192) (m:=384) (z:=(-109121)) (w:=190530) t419437_419438 t419438_419440
private theorem t419440_419441 : SumOk 7920352 126257 2814 577 192 (-79667) := Fast.checkedFast (by decide +kernel)
private theorem t419441_419442 : SumOk 7920352 126257 2814 769 192 36708 := Fast.checkedFast (by decide +kernel)
private theorem t419440_419442 : SumOk 7920352 126257 2814 577 384 (-42959) := join (v:=7920352) (i:=126257) (s:=2814) (a:=577) (n:=192) (m:=192) (z:=(-79667)) (w:=36708) t419440_419441 t419441_419442
private theorem t419442_419443 : SumOk 7920352 126257 2814 961 192 (-52645) := Fast.checkedFast (by decide +kernel)
private theorem t419443_419444 : SumOk 7920352 126257 2814 1153 192 23210 := Fast.checkedFast (by decide +kernel)
private theorem t419442_419444 : SumOk 7920352 126257 2814 961 384 (-29435) := join (v:=7920352) (i:=126257) (s:=2814) (a:=961) (n:=192) (m:=192) (z:=(-52645)) (w:=23210) t419442_419443 t419443_419444
private theorem t419440_419444 : SumOk 7920352 126257 2814 577 768 (-72394) := join (v:=7920352) (i:=126257) (s:=2814) (a:=577) (n:=384) (m:=384) (z:=(-42959)) (w:=(-29435)) t419440_419442 t419442_419444
private theorem t419437_419444 : SumOk 7920352 126257 2814 1 1344 9015 := join (v:=7920352) (i:=126257) (s:=2814) (a:=1) (n:=576) (m:=768) (z:=81409) (w:=(-72394)) t419437_419440 t419440_419444
private theorem t419444_419445 : SumOk 7920352 126257 2814 1345 192 (-929) := Fast.checkedFast (by decide +kernel)
private theorem t419445_419446 : SumOk 7920352 126257 2814 1537 192 (-14004) := Fast.checkedFast (by decide +kernel)
private theorem t419444_419446 : SumOk 7920352 126257 2814 1345 384 (-14933) := join (v:=7920352) (i:=126257) (s:=2814) (a:=1345) (n:=192) (m:=192) (z:=(-929)) (w:=(-14004)) t419444_419445 t419445_419446
private theorem t419446_419447 : SumOk 7920352 126257 2814 1729 192 2805 := Fast.checkedFast (by decide +kernel)
private theorem t419447_419448 : SumOk 7920352 126257 2814 1921 192 5373 := Fast.checkedFast (by decide +kernel)
private theorem t419446_419448 : SumOk 7920352 126257 2814 1729 384 8178 := join (v:=7920352) (i:=126257) (s:=2814) (a:=1729) (n:=192) (m:=192) (z:=2805) (w:=5373) t419446_419447 t419447_419448
private theorem t419444_419448 : SumOk 7920352 126257 2814 1345 768 (-6755) := join (v:=7920352) (i:=126257) (s:=2814) (a:=1345) (n:=384) (m:=384) (z:=(-14933)) (w:=8178) t419444_419446 t419446_419448
private theorem t419448_419449 : SumOk 7920352 126257 2814 2113 192 (-540) := Fast.checkedFast (by decide +kernel)
private theorem t419449_419450 : SumOk 7920352 126257 2814 2305 192 1346 := Fast.checkedFast (by decide +kernel)
private theorem t419448_419450 : SumOk 7920352 126257 2814 2113 384 806 := join (v:=7920352) (i:=126257) (s:=2814) (a:=2113) (n:=192) (m:=192) (z:=(-540)) (w:=1346) t419448_419449 t419449_419450
private theorem t419450_419451 : SumOk 7920352 126257 2814 2497 192 1343 := Fast.checkedFast (by decide +kernel)
private theorem t419451_419452 : SumOk 7920352 126257 2814 2689 126 (-4408) := Fast.checkedFast (by decide +kernel)
private theorem t419450_419452 : SumOk 7920352 126257 2814 2497 318 (-3065) := join (v:=7920352) (i:=126257) (s:=2814) (a:=2497) (n:=192) (m:=126) (z:=1343) (w:=(-4408)) t419450_419451 t419451_419452
private theorem t419448_419452 : SumOk 7920352 126257 2814 2113 702 (-2259) := join (v:=7920352) (i:=126257) (s:=2814) (a:=2113) (n:=384) (m:=318) (z:=806) (w:=(-3065)) t419448_419450 t419450_419452
private theorem t419444_419452 : SumOk 7920352 126257 2814 1345 1470 (-9014) := join (v:=7920352) (i:=126257) (s:=2814) (a:=1345) (n:=768) (m:=702) (z:=(-6755)) (w:=(-2259)) t419444_419448 t419448_419452
private theorem t419437_419452 : SumOk 7920352 126257 2814 1 2814 1 := join (v:=7920352) (i:=126257) (s:=2814) (a:=1) (n:=1344) (m:=1470) (z:=9015) (w:=(-9014)) t419437_419444 t419444_419452
public theorem p8 : SumOk 7920352 126257 2814 1 2814 1 := t419437_419452
private theorem t419452_419453 : SumOk 7919474 126271 2814 1 192 (-109086) := Fast.checkedFast (by decide +kernel)
private theorem t419453_419454 : SumOk 7919474 126271 2814 193 192 115068 := Fast.checkedFast (by decide +kernel)
private theorem t419454_419455 : SumOk 7919474 126271 2814 385 192 75416 := Fast.checkedFast (by decide +kernel)
private theorem t419453_419455 : SumOk 7919474 126271 2814 193 384 190484 := join (v:=7919474) (i:=126271) (s:=2814) (a:=193) (n:=192) (m:=192) (z:=115068) (w:=75416) t419453_419454 t419454_419455
private theorem t419452_419455 : SumOk 7919474 126271 2814 1 576 81398 := join (v:=7919474) (i:=126271) (s:=2814) (a:=1) (n:=192) (m:=384) (z:=(-109086)) (w:=190484) t419452_419453 t419453_419455
private theorem t419455_419456 : SumOk 7919474 126271 2814 577 192 (-79666) := Fast.checkedFast (by decide +kernel)
private theorem t419456_419457 : SumOk 7919474 126271 2814 769 192 36716 := Fast.checkedFast (by decide +kernel)
private theorem t419455_419457 : SumOk 7919474 126271 2814 577 384 (-42950) := join (v:=7919474) (i:=126271) (s:=2814) (a:=577) (n:=192) (m:=192) (z:=(-79666)) (w:=36716) t419455_419456 t419456_419457
private theorem t419457_419458 : SumOk 7919474 126271 2814 961 192 (-52644) := Fast.checkedFast (by decide +kernel)
private theorem t419458_419459 : SumOk 7919474 126271 2814 1153 192 23206 := Fast.checkedFast (by decide +kernel)
private theorem t419457_419459 : SumOk 7919474 126271 2814 961 384 (-29438) := join (v:=7919474) (i:=126271) (s:=2814) (a:=961) (n:=192) (m:=192) (z:=(-52644)) (w:=23206) t419457_419458 t419458_419459
private theorem t419455_419459 : SumOk 7919474 126271 2814 577 768 (-72388) := join (v:=7919474) (i:=126271) (s:=2814) (a:=577) (n:=384) (m:=384) (z:=(-42950)) (w:=(-29438)) t419455_419457 t419457_419459
private theorem t419452_419459 : SumOk 7919474 126271 2814 1 1344 9010 := join (v:=7919474) (i:=126271) (s:=2814) (a:=1) (n:=576) (m:=768) (z:=81398) (w:=(-72388)) t419452_419455 t419455_419459
private theorem t419459_419460 : SumOk 7919474 126271 2814 1345 192 (-920) := Fast.checkedFast (by decide +kernel)
private theorem t419460_419461 : SumOk 7919474 126271 2814 1537 192 (-14000) := Fast.checkedFast (by decide +kernel)
private theorem t419459_419461 : SumOk 7919474 126271 2814 1345 384 (-14920) := join (v:=7919474) (i:=126271) (s:=2814) (a:=1345) (n:=192) (m:=192) (z:=(-920)) (w:=(-14000)) t419459_419460 t419460_419461
private theorem t419461_419462 : SumOk 7919474 126271 2814 1729 192 2800 := Fast.checkedFast (by decide +kernel)
private theorem t419462_419463 : SumOk 7919474 126271 2814 1921 192 5377 := Fast.checkedFast (by decide +kernel)
private theorem t419461_419463 : SumOk 7919474 126271 2814 1729 384 8177 := join (v:=7919474) (i:=126271) (s:=2814) (a:=1729) (n:=192) (m:=192) (z:=2800) (w:=5377) t419461_419462 t419462_419463
private theorem t419459_419463 : SumOk 7919474 126271 2814 1345 768 (-6743) := join (v:=7919474) (i:=126271) (s:=2814) (a:=1345) (n:=384) (m:=384) (z:=(-14920)) (w:=8177) t419459_419461 t419461_419463
private theorem t419463_419464 : SumOk 7919474 126271 2814 2113 192 (-535) := Fast.checkedFast (by decide +kernel)
private theorem t419464_419465 : SumOk 7919474 126271 2814 2305 192 1349 := Fast.checkedFast (by decide +kernel)
private theorem t419463_419465 : SumOk 7919474 126271 2814 2113 384 814 := join (v:=7919474) (i:=126271) (s:=2814) (a:=2113) (n:=192) (m:=192) (z:=(-535)) (w:=1349) t419463_419464 t419464_419465
private theorem t419465_419466 : SumOk 7919474 126271 2814 2497 192 1324 := Fast.checkedFast (by decide +kernel)
private theorem t419466_419467 : SumOk 7919474 126271 2814 2689 126 (-4404) := Fast.checkedFast (by decide +kernel)
private theorem t419465_419467 : SumOk 7919474 126271 2814 2497 318 (-3080) := join (v:=7919474) (i:=126271) (s:=2814) (a:=2497) (n:=192) (m:=126) (z:=1324) (w:=(-4404)) t419465_419466 t419466_419467
private theorem t419463_419467 : SumOk 7919474 126271 2814 2113 702 (-2266) := join (v:=7919474) (i:=126271) (s:=2814) (a:=2113) (n:=384) (m:=318) (z:=814) (w:=(-3080)) t419463_419465 t419465_419467
private theorem t419459_419467 : SumOk 7919474 126271 2814 1345 1470 (-9009) := join (v:=7919474) (i:=126271) (s:=2814) (a:=1345) (n:=768) (m:=702) (z:=(-6743)) (w:=(-2266)) t419459_419463 t419463_419467
private theorem t419452_419467 : SumOk 7919474 126271 2814 1 2814 1 := join (v:=7919474) (i:=126271) (s:=2814) (a:=1) (n:=1344) (m:=1470) (z:=9010) (w:=(-9009)) t419452_419459 t419459_419467
public theorem p9 : SumOk 7919474 126271 2814 1 2814 1 := t419452_419467
private theorem t419467_419468 : SumOk 7917217 126307 2813 1 192 (-109038) := Fast.checkedFast (by decide +kernel)
private theorem t419468_419469 : SumOk 7917217 126307 2813 193 192 115005 := Fast.checkedFast (by decide +kernel)
private theorem t419469_419470 : SumOk 7917217 126307 2813 385 192 75392 := Fast.checkedFast (by decide +kernel)
private theorem t419468_419470 : SumOk 7917217 126307 2813 193 384 190397 := join (v:=7917217) (i:=126307) (s:=2813) (a:=193) (n:=192) (m:=192) (z:=115005) (w:=75392) t419468_419469 t419469_419470
private theorem t419467_419470 : SumOk 7917217 126307 2813 1 576 81359 := join (v:=7917217) (i:=126307) (s:=2813) (a:=1) (n:=192) (m:=384) (z:=(-109038)) (w:=190397) t419467_419468 t419468_419470
private theorem t419470_419471 : SumOk 7917217 126307 2813 577 192 (-79653) := Fast.checkedFast (by decide +kernel)
private theorem t419471_419472 : SumOk 7917217 126307 2813 769 192 36725 := Fast.checkedFast (by decide +kernel)
private theorem t419470_419472 : SumOk 7917217 126307 2813 577 384 (-42928) := join (v:=7917217) (i:=126307) (s:=2813) (a:=577) (n:=192) (m:=192) (z:=(-79653)) (w:=36725) t419470_419471 t419471_419472
private theorem t419472_419473 : SumOk 7917217 126307 2813 961 192 (-52631) := Fast.checkedFast (by decide +kernel)
private theorem t419473_419474 : SumOk 7917217 126307 2813 1153 192 23180 := Fast.checkedFast (by decide +kernel)
private theorem t419472_419474 : SumOk 7917217 126307 2813 961 384 (-29451) := join (v:=7917217) (i:=126307) (s:=2813) (a:=961) (n:=192) (m:=192) (z:=(-52631)) (w:=23180) t419472_419473 t419473_419474
private theorem t419470_419474 : SumOk 7917217 126307 2813 577 768 (-72379) := join (v:=7917217) (i:=126307) (s:=2813) (a:=577) (n:=384) (m:=384) (z:=(-42928)) (w:=(-29451)) t419470_419472 t419472_419474
private theorem t419467_419474 : SumOk 7917217 126307 2813 1 1344 8980 := join (v:=7917217) (i:=126307) (s:=2813) (a:=1) (n:=576) (m:=768) (z:=81359) (w:=(-72379)) t419467_419470 t419470_419474
private theorem t419474_419475 : SumOk 7917217 126307 2813 1345 192 (-913) := Fast.checkedFast (by decide +kernel)
private theorem t419475_419476 : SumOk 7917217 126307 2813 1537 192 (-13995) := Fast.checkedFast (by decide +kernel)
private theorem t419474_419476 : SumOk 7917217 126307 2813 1345 384 (-14908) := join (v:=7917217) (i:=126307) (s:=2813) (a:=1345) (n:=192) (m:=192) (z:=(-913)) (w:=(-13995)) t419474_419475 t419475_419476
private theorem t419476_419477 : SumOk 7917217 126307 2813 1729 192 2791 := Fast.checkedFast (by decide +kernel)
private theorem t419477_419478 : SumOk 7917217 126307 2813 1921 192 5380 := Fast.checkedFast (by decide +kernel)
private theorem t419476_419478 : SumOk 7917217 126307 2813 1729 384 8171 := join (v:=7917217) (i:=126307) (s:=2813) (a:=1729) (n:=192) (m:=192) (z:=2791) (w:=5380) t419476_419477 t419477_419478
private theorem t419474_419478 : SumOk 7917217 126307 2813 1345 768 (-6737) := join (v:=7917217) (i:=126307) (s:=2813) (a:=1345) (n:=384) (m:=384) (z:=(-14908)) (w:=8171) t419474_419476 t419476_419478
private theorem t419478_419479 : SumOk 7917217 126307 2813 2113 192 (-518) := Fast.checkedFast (by decide +kernel)
private theorem t419479_419480 : SumOk 7917217 126307 2813 2305 192 1340 := Fast.checkedFast (by decide +kernel)
private theorem t419478_419480 : SumOk 7917217 126307 2813 2113 384 822 := join (v:=7917217) (i:=126307) (s:=2813) (a:=2113) (n:=192) (m:=192) (z:=(-518)) (w:=1340) t419478_419479 t419479_419480
private theorem t419480_419481 : SumOk 7917217 126307 2813 2497 192 1323 := Fast.checkedFast (by decide +kernel)
private theorem t419481_419482 : SumOk 7917217 126307 2813 2689 125 (-4387) := Fast.checkedFast (by decide +kernel)
private theorem t419480_419482 : SumOk 7917217 126307 2813 2497 317 (-3064) := join (v:=7917217) (i:=126307) (s:=2813) (a:=2497) (n:=192) (m:=125) (z:=1323) (w:=(-4387)) t419480_419481 t419481_419482
private theorem t419478_419482 : SumOk 7917217 126307 2813 2113 701 (-2242) := join (v:=7917217) (i:=126307) (s:=2813) (a:=2113) (n:=384) (m:=317) (z:=822) (w:=(-3064)) t419478_419480 t419480_419482
private theorem t419474_419482 : SumOk 7917217 126307 2813 1345 1469 (-8979) := join (v:=7917217) (i:=126307) (s:=2813) (a:=1345) (n:=768) (m:=701) (z:=(-6737)) (w:=(-2242)) t419474_419478 t419478_419482
private theorem t419467_419482 : SumOk 7917217 126307 2813 1 2813 1 := join (v:=7917217) (i:=126307) (s:=2813) (a:=1) (n:=1344) (m:=1469) (z:=8980) (w:=(-8979)) t419467_419474 t419474_419482
public theorem p10 : SumOk 7917217 126307 2813 1 2813 1 := t419467_419482
private theorem t419482_419483 : SumOk 7916966 126311 2813 1 192 (-109030) := Fast.checkedFast (by decide +kernel)
private theorem t419483_419484 : SumOk 7916966 126311 2813 193 192 115010 := Fast.checkedFast (by decide +kernel)
private theorem t419484_419485 : SumOk 7916966 126311 2813 385 192 75385 := Fast.checkedFast (by decide +kernel)
private theorem t419483_419485 : SumOk 7916966 126311 2813 193 384 190395 := join (v:=7916966) (i:=126311) (s:=2813) (a:=193) (n:=192) (m:=192) (z:=115010) (w:=75385) t419483_419484 t419484_419485
private theorem t419482_419485 : SumOk 7916966 126311 2813 1 576 81365 := join (v:=7916966) (i:=126311) (s:=2813) (a:=1) (n:=192) (m:=384) (z:=(-109030)) (w:=190395) t419482_419483 t419483_419485
private theorem t419485_419486 : SumOk 7916966 126311 2813 577 192 (-79640) := Fast.checkedFast (by decide +kernel)
private theorem t419486_419487 : SumOk 7916966 126311 2813 769 192 36725 := Fast.checkedFast (by decide +kernel)
private theorem t419485_419487 : SumOk 7916966 126311 2813 577 384 (-42915) := join (v:=7916966) (i:=126311) (s:=2813) (a:=577) (n:=192) (m:=192) (z:=(-79640)) (w:=36725) t419485_419486 t419486_419487
private theorem t419487_419488 : SumOk 7916966 126311 2813 961 192 (-52637) := Fast.checkedFast (by decide +kernel)
private theorem t419488_419489 : SumOk 7916966 126311 2813 1153 192 23190 := Fast.checkedFast (by decide +kernel)
private theorem t419487_419489 : SumOk 7916966 126311 2813 961 384 (-29447) := join (v:=7916966) (i:=126311) (s:=2813) (a:=961) (n:=192) (m:=192) (z:=(-52637)) (w:=23190) t419487_419488 t419488_419489
private theorem t419485_419489 : SumOk 7916966 126311 2813 577 768 (-72362) := join (v:=7916966) (i:=126311) (s:=2813) (a:=577) (n:=384) (m:=384) (z:=(-42915)) (w:=(-29447)) t419485_419487 t419487_419489
private theorem t419482_419489 : SumOk 7916966 126311 2813 1 1344 9003 := join (v:=7916966) (i:=126311) (s:=2813) (a:=1) (n:=576) (m:=768) (z:=81365) (w:=(-72362)) t419482_419485 t419485_419489
private theorem t419489_419490 : SumOk 7916966 126311 2813 1345 192 (-915) := Fast.checkedFast (by decide +kernel)
private theorem t419490_419491 : SumOk 7916966 126311 2813 1537 192 (-13995) := Fast.checkedFast (by decide +kernel)
private theorem t419489_419491 : SumOk 7916966 126311 2813 1345 384 (-14910) := join (v:=7916966) (i:=126311) (s:=2813) (a:=1345) (n:=192) (m:=192) (z:=(-915)) (w:=(-13995)) t419489_419490 t419490_419491
private theorem t419491_419492 : SumOk 7916966 126311 2813 1729 192 2792 := Fast.checkedFast (by decide +kernel)
private theorem t419492_419493 : SumOk 7916966 126311 2813 1921 192 5380 := Fast.checkedFast (by decide +kernel)
private theorem t419491_419493 : SumOk 7916966 126311 2813 1729 384 8172 := join (v:=7916966) (i:=126311) (s:=2813) (a:=1729) (n:=192) (m:=192) (z:=2792) (w:=5380) t419491_419492 t419492_419493
private theorem t419489_419493 : SumOk 7916966 126311 2813 1345 768 (-6738) := join (v:=7916966) (i:=126311) (s:=2813) (a:=1345) (n:=384) (m:=384) (z:=(-14910)) (w:=8172) t419489_419491 t419491_419493
private theorem t419493_419494 : SumOk 7916966 126311 2813 2113 192 (-527) := Fast.checkedFast (by decide +kernel)
private theorem t419494_419495 : SumOk 7916966 126311 2813 2305 192 1336 := Fast.checkedFast (by decide +kernel)
private theorem t419493_419495 : SumOk 7916966 126311 2813 2113 384 809 := join (v:=7916966) (i:=126311) (s:=2813) (a:=2113) (n:=192) (m:=192) (z:=(-527)) (w:=1336) t419493_419494 t419494_419495
private theorem t419495_419496 : SumOk 7916966 126311 2813 2497 192 1313 := Fast.checkedFast (by decide +kernel)
private theorem t419496_419497 : SumOk 7916966 126311 2813 2689 125 (-4386) := Fast.checkedFast (by decide +kernel)
private theorem t419495_419497 : SumOk 7916966 126311 2813 2497 317 (-3073) := join (v:=7916966) (i:=126311) (s:=2813) (a:=2497) (n:=192) (m:=125) (z:=1313) (w:=(-4386)) t419495_419496 t419496_419497
private theorem t419493_419497 : SumOk 7916966 126311 2813 2113 701 (-2264) := join (v:=7916966) (i:=126311) (s:=2813) (a:=2113) (n:=384) (m:=317) (z:=809) (w:=(-3073)) t419493_419495 t419495_419497
private theorem t419489_419497 : SumOk 7916966 126311 2813 1345 1469 (-9002) := join (v:=7916966) (i:=126311) (s:=2813) (a:=1345) (n:=768) (m:=701) (z:=(-6738)) (w:=(-2264)) t419489_419493 t419493_419497
private theorem t419482_419497 : SumOk 7916966 126311 2813 1 2813 1 := join (v:=7916966) (i:=126311) (s:=2813) (a:=1) (n:=1344) (m:=1469) (z:=9003) (w:=(-9002)) t419482_419489 t419489_419497
public theorem p11 : SumOk 7916966 126311 2813 1 2813 1 := t419482_419497
private theorem t419497_419498 : SumOk 7916590 126317 2813 1 192 (-109016) := Fast.checkedFast (by decide +kernel)
private theorem t419498_419499 : SumOk 7916590 126317 2813 193 192 114995 := Fast.checkedFast (by decide +kernel)
private theorem t419499_419500 : SumOk 7916590 126317 2813 385 192 75372 := Fast.checkedFast (by decide +kernel)
private theorem t419498_419500 : SumOk 7916590 126317 2813 193 384 190367 := join (v:=7916590) (i:=126317) (s:=2813) (a:=193) (n:=192) (m:=192) (z:=114995) (w:=75372) t419498_419499 t419499_419500
private theorem t419497_419500 : SumOk 7916590 126317 2813 1 576 81351 := join (v:=7916590) (i:=126317) (s:=2813) (a:=1) (n:=192) (m:=384) (z:=(-109016)) (w:=190367) t419497_419498 t419498_419500
private theorem t419500_419501 : SumOk 7916590 126317 2813 577 192 (-79639) := Fast.checkedFast (by decide +kernel)
private theorem t419501_419502 : SumOk 7916590 126317 2813 769 192 36729 := Fast.checkedFast (by decide +kernel)
private theorem t419500_419502 : SumOk 7916590 126317 2813 577 384 (-42910) := join (v:=7916590) (i:=126317) (s:=2813) (a:=577) (n:=192) (m:=192) (z:=(-79639)) (w:=36729) t419500_419501 t419501_419502
private theorem t419502_419503 : SumOk 7916590 126317 2813 961 192 (-52629) := Fast.checkedFast (by decide +kernel)
private theorem t419503_419504 : SumOk 7916590 126317 2813 1153 192 23191 := Fast.checkedFast (by decide +kernel)
private theorem t419502_419504 : SumOk 7916590 126317 2813 961 384 (-29438) := join (v:=7916590) (i:=126317) (s:=2813) (a:=961) (n:=192) (m:=192) (z:=(-52629)) (w:=23191) t419502_419503 t419503_419504
private theorem t419500_419504 : SumOk 7916590 126317 2813 577 768 (-72348) := join (v:=7916590) (i:=126317) (s:=2813) (a:=577) (n:=384) (m:=384) (z:=(-42910)) (w:=(-29438)) t419500_419502 t419502_419504
private theorem t419497_419504 : SumOk 7916590 126317 2813 1 1344 9003 := join (v:=7916590) (i:=126317) (s:=2813) (a:=1) (n:=576) (m:=768) (z:=81351) (w:=(-72348)) t419497_419500 t419500_419504
private theorem t419504_419505 : SumOk 7916590 126317 2813 1345 192 (-912) := Fast.checkedFast (by decide +kernel)
private theorem t419505_419506 : SumOk 7916590 126317 2813 1537 192 (-13996) := Fast.checkedFast (by decide +kernel)
private theorem t419504_419506 : SumOk 7916590 126317 2813 1345 384 (-14908) := join (v:=7916590) (i:=126317) (s:=2813) (a:=1345) (n:=192) (m:=192) (z:=(-912)) (w:=(-13996)) t419504_419505 t419505_419506
private theorem t419506_419507 : SumOk 7916590 126317 2813 1729 192 2791 := Fast.checkedFast (by decide +kernel)
private theorem t419507_419508 : SumOk 7916590 126317 2813 1921 192 5378 := Fast.checkedFast (by decide +kernel)
private theorem t419506_419508 : SumOk 7916590 126317 2813 1729 384 8169 := join (v:=7916590) (i:=126317) (s:=2813) (a:=1729) (n:=192) (m:=192) (z:=2791) (w:=5378) t419506_419507 t419507_419508
private theorem t419504_419508 : SumOk 7916590 126317 2813 1345 768 (-6739) := join (v:=7916590) (i:=126317) (s:=2813) (a:=1345) (n:=384) (m:=384) (z:=(-14908)) (w:=8169) t419504_419506 t419506_419508
private theorem t419508_419509 : SumOk 7916590 126317 2813 2113 192 (-519) := Fast.checkedFast (by decide +kernel)
private theorem t419509_419510 : SumOk 7916590 126317 2813 2305 192 1339 := Fast.checkedFast (by decide +kernel)
private theorem t419508_419510 : SumOk 7916590 126317 2813 2113 384 820 := join (v:=7916590) (i:=126317) (s:=2813) (a:=2113) (n:=192) (m:=192) (z:=(-519)) (w:=1339) t419508_419509 t419509_419510
private theorem t419510_419511 : SumOk 7916590 126317 2813 2497 192 1304 := Fast.checkedFast (by decide +kernel)
private theorem t419511_419512 : SumOk 7916590 126317 2813 2689 125 (-4387) := Fast.checkedFast (by decide +kernel)
private theorem t419510_419512 : SumOk 7916590 126317 2813 2497 317 (-3083) := join (v:=7916590) (i:=126317) (s:=2813) (a:=2497) (n:=192) (m:=125) (z:=1304) (w:=(-4387)) t419510_419511 t419511_419512
private theorem t419508_419512 : SumOk 7916590 126317 2813 2113 701 (-2263) := join (v:=7916590) (i:=126317) (s:=2813) (a:=2113) (n:=384) (m:=317) (z:=820) (w:=(-3083)) t419508_419510 t419510_419512
private theorem t419504_419512 : SumOk 7916590 126317 2813 1345 1469 (-9002) := join (v:=7916590) (i:=126317) (s:=2813) (a:=1345) (n:=768) (m:=701) (z:=(-6739)) (w:=(-2263)) t419504_419508 t419508_419512
private theorem t419497_419512 : SumOk 7916590 126317 2813 1 2813 1 := join (v:=7916590) (i:=126317) (s:=2813) (a:=1) (n:=1344) (m:=1469) (z:=9003) (w:=(-9002)) t419497_419504 t419504_419512
public theorem p12 : SumOk 7916590 126317 2813 1 2813 1 := t419497_419512
private theorem t419512_419513 : SumOk 7916214 126323 2813 1 192 (-109018) := Fast.checkedFast (by decide +kernel)
private theorem t419513_419514 : SumOk 7916214 126323 2813 193 192 114984 := Fast.checkedFast (by decide +kernel)
private theorem t419514_419515 : SumOk 7916214 126323 2813 385 192 75368 := Fast.checkedFast (by decide +kernel)
private theorem t419513_419515 : SumOk 7916214 126323 2813 193 384 190352 := join (v:=7916214) (i:=126323) (s:=2813) (a:=193) (n:=192) (m:=192) (z:=114984) (w:=75368) t419513_419514 t419514_419515
private theorem t419512_419515 : SumOk 7916214 126323 2813 1 576 81334 := join (v:=7916214) (i:=126323) (s:=2813) (a:=1) (n:=192) (m:=384) (z:=(-109018)) (w:=190352) t419512_419513 t419513_419515
private theorem t419515_419516 : SumOk 7916214 126323 2813 577 192 (-79629) := Fast.checkedFast (by decide +kernel)
private theorem t419516_419517 : SumOk 7916214 126323 2813 769 192 36730 := Fast.checkedFast (by decide +kernel)
private theorem t419515_419517 : SumOk 7916214 126323 2813 577 384 (-42899) := join (v:=7916214) (i:=126323) (s:=2813) (a:=577) (n:=192) (m:=192) (z:=(-79629)) (w:=36730) t419515_419516 t419516_419517
private theorem t419517_419518 : SumOk 7916214 126323 2813 961 192 (-52625) := Fast.checkedFast (by decide +kernel)
private theorem t419518_419519 : SumOk 7916214 126323 2813 1153 192 23181 := Fast.checkedFast (by decide +kernel)
private theorem t419517_419519 : SumOk 7916214 126323 2813 961 384 (-29444) := join (v:=7916214) (i:=126323) (s:=2813) (a:=961) (n:=192) (m:=192) (z:=(-52625)) (w:=23181) t419517_419518 t419518_419519
private theorem t419515_419519 : SumOk 7916214 126323 2813 577 768 (-72343) := join (v:=7916214) (i:=126323) (s:=2813) (a:=577) (n:=384) (m:=384) (z:=(-42899)) (w:=(-29444)) t419515_419517 t419517_419519
private theorem t419512_419519 : SumOk 7916214 126323 2813 1 1344 8991 := join (v:=7916214) (i:=126323) (s:=2813) (a:=1) (n:=576) (m:=768) (z:=81334) (w:=(-72343)) t419512_419515 t419515_419519
private theorem t419519_419520 : SumOk 7916214 126323 2813 1345 192 (-902) := Fast.checkedFast (by decide +kernel)
private theorem t419520_419521 : SumOk 7916214 126323 2813 1537 192 (-13990) := Fast.checkedFast (by decide +kernel)
private theorem t419519_419521 : SumOk 7916214 126323 2813 1345 384 (-14892) := join (v:=7916214) (i:=126323) (s:=2813) (a:=1345) (n:=192) (m:=192) (z:=(-902)) (w:=(-13990)) t419519_419520 t419520_419521
private theorem t419521_419522 : SumOk 7916214 126323 2813 1729 192 2784 := Fast.checkedFast (by decide +kernel)
private theorem t419522_419523 : SumOk 7916214 126323 2813 1921 192 5374 := Fast.checkedFast (by decide +kernel)
private theorem t419521_419523 : SumOk 7916214 126323 2813 1729 384 8158 := join (v:=7916214) (i:=126323) (s:=2813) (a:=1729) (n:=192) (m:=192) (z:=2784) (w:=5374) t419521_419522 t419522_419523
private theorem t419519_419523 : SumOk 7916214 126323 2813 1345 768 (-6734) := join (v:=7916214) (i:=126323) (s:=2813) (a:=1345) (n:=384) (m:=384) (z:=(-14892)) (w:=8158) t419519_419521 t419521_419523
private theorem t419523_419524 : SumOk 7916214 126323 2813 2113 192 (-510) := Fast.checkedFast (by decide +kernel)
private theorem t419524_419525 : SumOk 7916214 126323 2813 2305 192 1340 := Fast.checkedFast (by decide +kernel)
private theorem t419523_419525 : SumOk 7916214 126323 2813 2113 384 830 := join (v:=7916214) (i:=126323) (s:=2813) (a:=2113) (n:=192) (m:=192) (z:=(-510)) (w:=1340) t419523_419524 t419524_419525
private theorem t419525_419526 : SumOk 7916214 126323 2813 2497 192 1297 := Fast.checkedFast (by decide +kernel)
private theorem t419526_419527 : SumOk 7916214 126323 2813 2689 125 (-4383) := Fast.checkedFast (by decide +kernel)
private theorem t419525_419527 : SumOk 7916214 126323 2813 2497 317 (-3086) := join (v:=7916214) (i:=126323) (s:=2813) (a:=2497) (n:=192) (m:=125) (z:=1297) (w:=(-4383)) t419525_419526 t419526_419527
private theorem t419523_419527 : SumOk 7916214 126323 2813 2113 701 (-2256) := join (v:=7916214) (i:=126323) (s:=2813) (a:=2113) (n:=384) (m:=317) (z:=830) (w:=(-3086)) t419523_419525 t419525_419527
private theorem t419519_419527 : SumOk 7916214 126323 2813 1345 1469 (-8990) := join (v:=7916214) (i:=126323) (s:=2813) (a:=1345) (n:=768) (m:=701) (z:=(-6734)) (w:=(-2256)) t419519_419523 t419523_419527
private theorem t419512_419527 : SumOk 7916214 126323 2813 1 2813 1 := join (v:=7916214) (i:=126323) (s:=2813) (a:=1) (n:=1344) (m:=1469) (z:=8991) (w:=(-8990)) t419512_419519 t419519_419527
public theorem p13 : SumOk 7916214 126323 2813 1 2813 1 := t419512_419527
private theorem t419527_419528 : SumOk 7915337 126337 2813 1 192 (-108967) := Fast.checkedFast (by decide +kernel)
private theorem t419528_419529 : SumOk 7915337 126337 2813 193 192 114917 := Fast.checkedFast (by decide +kernel)
private theorem t419529_419530 : SumOk 7915337 126337 2813 385 192 75384 := Fast.checkedFast (by decide +kernel)
private theorem t419528_419530 : SumOk 7915337 126337 2813 193 384 190301 := join (v:=7915337) (i:=126337) (s:=2813) (a:=193) (n:=192) (m:=192) (z:=114917) (w:=75384) t419528_419529 t419529_419530
private theorem t419527_419530 : SumOk 7915337 126337 2813 1 576 81334 := join (v:=7915337) (i:=126337) (s:=2813) (a:=1) (n:=192) (m:=384) (z:=(-108967)) (w:=190301) t419527_419528 t419528_419530
private theorem t419530_419531 : SumOk 7915337 126337 2813 577 192 (-79612) := Fast.checkedFast (by decide +kernel)
private theorem t419531_419532 : SumOk 7915337 126337 2813 769 192 36715 := Fast.checkedFast (by decide +kernel)
private theorem t419530_419532 : SumOk 7915337 126337 2813 577 384 (-42897) := join (v:=7915337) (i:=126337) (s:=2813) (a:=577) (n:=192) (m:=192) (z:=(-79612)) (w:=36715) t419530_419531 t419531_419532
private theorem t419532_419533 : SumOk 7915337 126337 2813 961 192 (-52624) := Fast.checkedFast (by decide +kernel)
private theorem t419533_419534 : SumOk 7915337 126337 2813 1153 192 23187 := Fast.checkedFast (by decide +kernel)
private theorem t419532_419534 : SumOk 7915337 126337 2813 961 384 (-29437) := join (v:=7915337) (i:=126337) (s:=2813) (a:=961) (n:=192) (m:=192) (z:=(-52624)) (w:=23187) t419532_419533 t419533_419534
private theorem t419530_419534 : SumOk 7915337 126337 2813 577 768 (-72334) := join (v:=7915337) (i:=126337) (s:=2813) (a:=577) (n:=384) (m:=384) (z:=(-42897)) (w:=(-29437)) t419530_419532 t419532_419534
private theorem t419527_419534 : SumOk 7915337 126337 2813 1 1344 9000 := join (v:=7915337) (i:=126337) (s:=2813) (a:=1) (n:=576) (m:=768) (z:=81334) (w:=(-72334)) t419527_419530 t419530_419534
private theorem t419534_419535 : SumOk 7915337 126337 2813 1345 192 (-919) := Fast.checkedFast (by decide +kernel)
private theorem t419535_419536 : SumOk 7915337 126337 2813 1537 192 (-13990) := Fast.checkedFast (by decide +kernel)
private theorem t419534_419536 : SumOk 7915337 126337 2813 1345 384 (-14909) := join (v:=7915337) (i:=126337) (s:=2813) (a:=1345) (n:=192) (m:=192) (z:=(-919)) (w:=(-13990)) t419534_419535 t419535_419536
private theorem t419536_419537 : SumOk 7915337 126337 2813 1729 192 2783 := Fast.checkedFast (by decide +kernel)
private theorem t419537_419538 : SumOk 7915337 126337 2813 1921 192 5372 := Fast.checkedFast (by decide +kernel)
private theorem t419536_419538 : SumOk 7915337 126337 2813 1729 384 8155 := join (v:=7915337) (i:=126337) (s:=2813) (a:=1729) (n:=192) (m:=192) (z:=2783) (w:=5372) t419536_419537 t419537_419538
private theorem t419534_419538 : SumOk 7915337 126337 2813 1345 768 (-6754) := join (v:=7915337) (i:=126337) (s:=2813) (a:=1345) (n:=384) (m:=384) (z:=(-14909)) (w:=8155) t419534_419536 t419536_419538
private theorem t419538_419539 : SumOk 7915337 126337 2813 2113 192 (-507) := Fast.checkedFast (by decide +kernel)
private theorem t419539_419540 : SumOk 7915337 126337 2813 2305 192 1337 := Fast.checkedFast (by decide +kernel)
private theorem t419538_419540 : SumOk 7915337 126337 2813 2113 384 830 := join (v:=7915337) (i:=126337) (s:=2813) (a:=2113) (n:=192) (m:=192) (z:=(-507)) (w:=1337) t419538_419539 t419539_419540
private theorem t419540_419541 : SumOk 7915337 126337 2813 2497 192 1305 := Fast.checkedFast (by decide +kernel)
private theorem t419541_419542 : SumOk 7915337 126337 2813 2689 125 (-4380) := Fast.checkedFast (by decide +kernel)
private theorem t419540_419542 : SumOk 7915337 126337 2813 2497 317 (-3075) := join (v:=7915337) (i:=126337) (s:=2813) (a:=2497) (n:=192) (m:=125) (z:=1305) (w:=(-4380)) t419540_419541 t419541_419542
private theorem t419538_419542 : SumOk 7915337 126337 2813 2113 701 (-2245) := join (v:=7915337) (i:=126337) (s:=2813) (a:=2113) (n:=384) (m:=317) (z:=830) (w:=(-3075)) t419538_419540 t419540_419542
private theorem t419534_419542 : SumOk 7915337 126337 2813 1345 1469 (-8999) := join (v:=7915337) (i:=126337) (s:=2813) (a:=1345) (n:=768) (m:=701) (z:=(-6754)) (w:=(-2245)) t419534_419538 t419538_419542
private theorem t419527_419542 : SumOk 7915337 126337 2813 1 2813 1 := join (v:=7915337) (i:=126337) (s:=2813) (a:=1) (n:=1344) (m:=1469) (z:=9000) (w:=(-8999)) t419527_419534 t419534_419542
public theorem p14 : SumOk 7915337 126337 2813 1 2813 1 := t419527_419542
private theorem t419542_419543 : SumOk 7915086 126341 2813 1 192 (-108959) := Fast.checkedFast (by decide +kernel)
private theorem t419543_419544 : SumOk 7915086 126341 2813 193 192 114909 := Fast.checkedFast (by decide +kernel)
private theorem t419544_419545 : SumOk 7915086 126341 2813 385 192 75374 := Fast.checkedFast (by decide +kernel)
private theorem t419543_419545 : SumOk 7915086 126341 2813 193 384 190283 := join (v:=7915086) (i:=126341) (s:=2813) (a:=193) (n:=192) (m:=192) (z:=114909) (w:=75374) t419543_419544 t419544_419545
private theorem t419542_419545 : SumOk 7915086 126341 2813 1 576 81324 := join (v:=7915086) (i:=126341) (s:=2813) (a:=1) (n:=192) (m:=384) (z:=(-108959)) (w:=190283) t419542_419543 t419543_419545
private theorem t419545_419546 : SumOk 7915086 126341 2813 577 192 (-79615) := Fast.checkedFast (by decide +kernel)
private theorem t419546_419547 : SumOk 7915086 126341 2813 769 192 36709 := Fast.checkedFast (by decide +kernel)
private theorem t419545_419547 : SumOk 7915086 126341 2813 577 384 (-42906) := join (v:=7915086) (i:=126341) (s:=2813) (a:=577) (n:=192) (m:=192) (z:=(-79615)) (w:=36709) t419545_419546 t419546_419547
private theorem t419547_419548 : SumOk 7915086 126341 2813 961 192 (-52624) := Fast.checkedFast (by decide +kernel)
private theorem t419548_419549 : SumOk 7915086 126341 2813 1153 192 23197 := Fast.checkedFast (by decide +kernel)
private theorem t419547_419549 : SumOk 7915086 126341 2813 961 384 (-29427) := join (v:=7915086) (i:=126341) (s:=2813) (a:=961) (n:=192) (m:=192) (z:=(-52624)) (w:=23197) t419547_419548 t419548_419549
private theorem t419545_419549 : SumOk 7915086 126341 2813 577 768 (-72333) := join (v:=7915086) (i:=126341) (s:=2813) (a:=577) (n:=384) (m:=384) (z:=(-42906)) (w:=(-29427)) t419545_419547 t419547_419549
private theorem t419542_419549 : SumOk 7915086 126341 2813 1 1344 8991 := join (v:=7915086) (i:=126341) (s:=2813) (a:=1) (n:=576) (m:=768) (z:=81324) (w:=(-72333)) t419542_419545 t419545_419549
private theorem t419549_419550 : SumOk 7915086 126341 2813 1345 192 (-914) := Fast.checkedFast (by decide +kernel)
private theorem t419550_419551 : SumOk 7915086 126341 2813 1537 192 (-13996) := Fast.checkedFast (by decide +kernel)
private theorem t419549_419551 : SumOk 7915086 126341 2813 1345 384 (-14910) := join (v:=7915086) (i:=126341) (s:=2813) (a:=1345) (n:=192) (m:=192) (z:=(-914)) (w:=(-13996)) t419549_419550 t419550_419551
private theorem t419551_419552 : SumOk 7915086 126341 2813 1729 192 2794 := Fast.checkedFast (by decide +kernel)
private theorem t419552_419553 : SumOk 7915086 126341 2813 1921 192 5377 := Fast.checkedFast (by decide +kernel)
private theorem t419551_419553 : SumOk 7915086 126341 2813 1729 384 8171 := join (v:=7915086) (i:=126341) (s:=2813) (a:=1729) (n:=192) (m:=192) (z:=2794) (w:=5377) t419551_419552 t419552_419553
private theorem t419549_419553 : SumOk 7915086 126341 2813 1345 768 (-6739) := join (v:=7915086) (i:=126341) (s:=2813) (a:=1345) (n:=384) (m:=384) (z:=(-14910)) (w:=8171) t419549_419551 t419551_419553
private theorem t419553_419554 : SumOk 7915086 126341 2813 2113 192 (-508) := Fast.checkedFast (by decide +kernel)
private theorem t419554_419555 : SumOk 7915086 126341 2813 2305 192 1340 := Fast.checkedFast (by decide +kernel)
private theorem t419553_419555 : SumOk 7915086 126341 2813 2113 384 832 := join (v:=7915086) (i:=126341) (s:=2813) (a:=2113) (n:=192) (m:=192) (z:=(-508)) (w:=1340) t419553_419554 t419554_419555
private theorem t419555_419556 : SumOk 7915086 126341 2813 2497 192 1297 := Fast.checkedFast (by decide +kernel)
private theorem t419556_419557 : SumOk 7915086 126341 2813 2689 125 (-4380) := Fast.checkedFast (by decide +kernel)
private theorem t419555_419557 : SumOk 7915086 126341 2813 2497 317 (-3083) := join (v:=7915086) (i:=126341) (s:=2813) (a:=2497) (n:=192) (m:=125) (z:=1297) (w:=(-4380)) t419555_419556 t419556_419557
private theorem t419553_419557 : SumOk 7915086 126341 2813 2113 701 (-2251) := join (v:=7915086) (i:=126341) (s:=2813) (a:=2113) (n:=384) (m:=317) (z:=832) (w:=(-3083)) t419553_419555 t419555_419557
private theorem t419549_419557 : SumOk 7915086 126341 2813 1345 1469 (-8990) := join (v:=7915086) (i:=126341) (s:=2813) (a:=1345) (n:=768) (m:=701) (z:=(-6739)) (w:=(-2251)) t419549_419553 t419553_419557
private theorem t419542_419557 : SumOk 7915086 126341 2813 1 2813 1 := join (v:=7915086) (i:=126341) (s:=2813) (a:=1) (n:=1344) (m:=1469) (z:=8991) (w:=(-8990)) t419542_419549 t419549_419557
public theorem p15 : SumOk 7915086 126341 2813 1 2813 1 := t419542_419557
private theorem t419557_419558 : SumOk 7914585 126349 2813 1 192 (-108956) := Fast.checkedFast (by decide +kernel)
private theorem t419558_419559 : SumOk 7914585 126349 2813 193 192 114920 := Fast.checkedFast (by decide +kernel)
private theorem t419559_419560 : SumOk 7914585 126349 2813 385 192 75383 := Fast.checkedFast (by decide +kernel)
private theorem t419558_419560 : SumOk 7914585 126349 2813 193 384 190303 := join (v:=7914585) (i:=126349) (s:=2813) (a:=193) (n:=192) (m:=192) (z:=114920) (w:=75383) t419558_419559 t419559_419560
private theorem t419557_419560 : SumOk 7914585 126349 2813 1 576 81347 := join (v:=7914585) (i:=126349) (s:=2813) (a:=1) (n:=192) (m:=384) (z:=(-108956)) (w:=190303) t419557_419558 t419558_419560
private theorem t419560_419561 : SumOk 7914585 126349 2813 577 192 (-79607) := Fast.checkedFast (by decide +kernel)
private theorem t419561_419562 : SumOk 7914585 126349 2813 769 192 36690 := Fast.checkedFast (by decide +kernel)
private theorem t419560_419562 : SumOk 7914585 126349 2813 577 384 (-42917) := join (v:=7914585) (i:=126349) (s:=2813) (a:=577) (n:=192) (m:=192) (z:=(-79607)) (w:=36690) t419560_419561 t419561_419562
private theorem t419562_419563 : SumOk 7914585 126349 2813 961 192 (-52620) := Fast.checkedFast (by decide +kernel)
private theorem t419563_419564 : SumOk 7914585 126349 2813 1153 192 23194 := Fast.checkedFast (by decide +kernel)
private theorem t419562_419564 : SumOk 7914585 126349 2813 961 384 (-29426) := join (v:=7914585) (i:=126349) (s:=2813) (a:=961) (n:=192) (m:=192) (z:=(-52620)) (w:=23194) t419562_419563 t419563_419564
private theorem t419560_419564 : SumOk 7914585 126349 2813 577 768 (-72343) := join (v:=7914585) (i:=126349) (s:=2813) (a:=577) (n:=384) (m:=384) (z:=(-42917)) (w:=(-29426)) t419560_419562 t419562_419564
private theorem t419557_419564 : SumOk 7914585 126349 2813 1 1344 9004 := join (v:=7914585) (i:=126349) (s:=2813) (a:=1) (n:=576) (m:=768) (z:=81347) (w:=(-72343)) t419557_419560 t419560_419564
private theorem t419564_419565 : SumOk 7914585 126349 2813 1345 192 (-924) := Fast.checkedFast (by decide +kernel)
private theorem t419565_419566 : SumOk 7914585 126349 2813 1537 192 (-13980) := Fast.checkedFast (by decide +kernel)
private theorem t419564_419566 : SumOk 7914585 126349 2813 1345 384 (-14904) := join (v:=7914585) (i:=126349) (s:=2813) (a:=1345) (n:=192) (m:=192) (z:=(-924)) (w:=(-13980)) t419564_419565 t419565_419566
private theorem t419566_419567 : SumOk 7914585 126349 2813 1729 192 2797 := Fast.checkedFast (by decide +kernel)
private theorem t419567_419568 : SumOk 7914585 126349 2813 1921 192 5365 := Fast.checkedFast (by decide +kernel)
private theorem t419566_419568 : SumOk 7914585 126349 2813 1729 384 8162 := join (v:=7914585) (i:=126349) (s:=2813) (a:=1729) (n:=192) (m:=192) (z:=2797) (w:=5365) t419566_419567 t419567_419568
private theorem t419564_419568 : SumOk 7914585 126349 2813 1345 768 (-6742) := join (v:=7914585) (i:=126349) (s:=2813) (a:=1345) (n:=384) (m:=384) (z:=(-14904)) (w:=8162) t419564_419566 t419566_419568
private theorem t419568_419569 : SumOk 7914585 126349 2813 2113 192 (-513) := Fast.checkedFast (by decide +kernel)
private theorem t419569_419570 : SumOk 7914585 126349 2813 2305 192 1331 := Fast.checkedFast (by decide +kernel)
private theorem t419568_419570 : SumOk 7914585 126349 2813 2113 384 818 := join (v:=7914585) (i:=126349) (s:=2813) (a:=2113) (n:=192) (m:=192) (z:=(-513)) (w:=1331) t419568_419569 t419569_419570
private theorem t419570_419571 : SumOk 7914585 126349 2813 2497 192 1297 := Fast.checkedFast (by decide +kernel)
private theorem t419571_419572 : SumOk 7914585 126349 2813 2689 125 (-4376) := Fast.checkedFast (by decide +kernel)
private theorem t419570_419572 : SumOk 7914585 126349 2813 2497 317 (-3079) := join (v:=7914585) (i:=126349) (s:=2813) (a:=2497) (n:=192) (m:=125) (z:=1297) (w:=(-4376)) t419570_419571 t419571_419572
private theorem t419568_419572 : SumOk 7914585 126349 2813 2113 701 (-2261) := join (v:=7914585) (i:=126349) (s:=2813) (a:=2113) (n:=384) (m:=317) (z:=818) (w:=(-3079)) t419568_419570 t419570_419572
private theorem t419564_419572 : SumOk 7914585 126349 2813 1345 1469 (-9003) := join (v:=7914585) (i:=126349) (s:=2813) (a:=1345) (n:=768) (m:=701) (z:=(-6742)) (w:=(-2261)) t419564_419568 t419568_419572
private theorem t419557_419572 : SumOk 7914585 126349 2813 1 2813 1 := join (v:=7914585) (i:=126349) (s:=2813) (a:=1) (n:=1344) (m:=1469) (z:=9004) (w:=(-9003)) t419557_419564 t419564_419572
public theorem p16 : SumOk 7914585 126349 2813 1 2813 1 := t419557_419572
private theorem t419572_419573 : SumOk 7913959 126359 2813 1 192 (-108959) := Fast.checkedFast (by decide +kernel)
private theorem t419573_419574 : SumOk 7913959 126359 2813 193 192 114941 := Fast.checkedFast (by decide +kernel)
private theorem t419574_419575 : SumOk 7913959 126359 2813 385 192 75364 := Fast.checkedFast (by decide +kernel)
private theorem t419573_419575 : SumOk 7913959 126359 2813 193 384 190305 := join (v:=7913959) (i:=126359) (s:=2813) (a:=193) (n:=192) (m:=192) (z:=114941) (w:=75364) t419573_419574 t419574_419575
private theorem t419572_419575 : SumOk 7913959 126359 2813 1 576 81346 := join (v:=7913959) (i:=126359) (s:=2813) (a:=1) (n:=192) (m:=384) (z:=(-108959)) (w:=190305) t419572_419573 t419573_419575
private theorem t419575_419576 : SumOk 7913959 126359 2813 577 192 (-79598) := Fast.checkedFast (by decide +kernel)
private theorem t419576_419577 : SumOk 7913959 126359 2813 769 192 36684 := Fast.checkedFast (by decide +kernel)
private theorem t419575_419577 : SumOk 7913959 126359 2813 577 384 (-42914) := join (v:=7913959) (i:=126359) (s:=2813) (a:=577) (n:=192) (m:=192) (z:=(-79598)) (w:=36684) t419575_419576 t419576_419577
private theorem t419577_419578 : SumOk 7913959 126359 2813 961 192 (-52623) := Fast.checkedFast (by decide +kernel)
private theorem t419578_419579 : SumOk 7913959 126359 2813 1153 192 23186 := Fast.checkedFast (by decide +kernel)
private theorem t419577_419579 : SumOk 7913959 126359 2813 961 384 (-29437) := join (v:=7913959) (i:=126359) (s:=2813) (a:=961) (n:=192) (m:=192) (z:=(-52623)) (w:=23186) t419577_419578 t419578_419579
private theorem t419575_419579 : SumOk 7913959 126359 2813 577 768 (-72351) := join (v:=7913959) (i:=126359) (s:=2813) (a:=577) (n:=384) (m:=384) (z:=(-42914)) (w:=(-29437)) t419575_419577 t419577_419579
private theorem t419572_419579 : SumOk 7913959 126359 2813 1 1344 8995 := join (v:=7913959) (i:=126359) (s:=2813) (a:=1) (n:=576) (m:=768) (z:=81346) (w:=(-72351)) t419572_419575 t419575_419579
private theorem t419579_419580 : SumOk 7913959 126359 2813 1345 192 (-922) := Fast.checkedFast (by decide +kernel)
private theorem t419580_419581 : SumOk 7913959 126359 2813 1537 192 (-13975) := Fast.checkedFast (by decide +kernel)
private theorem t419579_419581 : SumOk 7913959 126359 2813 1345 384 (-14897) := join (v:=7913959) (i:=126359) (s:=2813) (a:=1345) (n:=192) (m:=192) (z:=(-922)) (w:=(-13975)) t419579_419580 t419580_419581
private theorem t419581_419582 : SumOk 7913959 126359 2813 1729 192 2783 := Fast.checkedFast (by decide +kernel)
private theorem t419582_419583 : SumOk 7913959 126359 2813 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t419581_419583 : SumOk 7913959 126359 2813 1729 384 8150 := join (v:=7913959) (i:=126359) (s:=2813) (a:=1729) (n:=192) (m:=192) (z:=2783) (w:=5367) t419581_419582 t419582_419583
private theorem t419579_419583 : SumOk 7913959 126359 2813 1345 768 (-6747) := join (v:=7913959) (i:=126359) (s:=2813) (a:=1345) (n:=384) (m:=384) (z:=(-14897)) (w:=8150) t419579_419581 t419581_419583
private theorem t419583_419584 : SumOk 7913959 126359 2813 2113 192 (-494) := Fast.checkedFast (by decide +kernel)
private theorem t419584_419585 : SumOk 7913959 126359 2813 2305 192 1331 := Fast.checkedFast (by decide +kernel)
private theorem t419583_419585 : SumOk 7913959 126359 2813 2113 384 837 := join (v:=7913959) (i:=126359) (s:=2813) (a:=2113) (n:=192) (m:=192) (z:=(-494)) (w:=1331) t419583_419584 t419584_419585
private theorem t419585_419586 : SumOk 7913959 126359 2813 2497 192 1286 := Fast.checkedFast (by decide +kernel)
private theorem t419586_419587 : SumOk 7913959 126359 2813 2689 125 (-4370) := Fast.checkedFast (by decide +kernel)
private theorem t419585_419587 : SumOk 7913959 126359 2813 2497 317 (-3084) := join (v:=7913959) (i:=126359) (s:=2813) (a:=2497) (n:=192) (m:=125) (z:=1286) (w:=(-4370)) t419585_419586 t419586_419587
private theorem t419583_419587 : SumOk 7913959 126359 2813 2113 701 (-2247) := join (v:=7913959) (i:=126359) (s:=2813) (a:=2113) (n:=384) (m:=317) (z:=837) (w:=(-3084)) t419583_419585 t419585_419587
private theorem t419579_419587 : SumOk 7913959 126359 2813 1345 1469 (-8994) := join (v:=7913959) (i:=126359) (s:=2813) (a:=1345) (n:=768) (m:=701) (z:=(-6747)) (w:=(-2247)) t419579_419583 t419583_419587
private theorem t419572_419587 : SumOk 7913959 126359 2813 1 2813 1 := join (v:=7913959) (i:=126359) (s:=2813) (a:=1) (n:=1344) (m:=1469) (z:=8995) (w:=(-8994)) t419572_419579 t419579_419587
public theorem p17 : SumOk 7913959 126359 2813 1 2813 1 := t419572_419587
private theorem t419587_419588 : SumOk 7911580 126397 2812 1 192 (-108925) := Fast.checkedFast (by decide +kernel)
private theorem t419588_419589 : SumOk 7911580 126397 2812 193 192 114910 := Fast.checkedFast (by decide +kernel)
private theorem t419589_419590 : SumOk 7911580 126397 2812 385 192 75330 := Fast.checkedFast (by decide +kernel)
private theorem t419588_419590 : SumOk 7911580 126397 2812 193 384 190240 := join (v:=7911580) (i:=126397) (s:=2812) (a:=193) (n:=192) (m:=192) (z:=114910) (w:=75330) t419588_419589 t419589_419590
private theorem t419587_419590 : SumOk 7911580 126397 2812 1 576 81315 := join (v:=7911580) (i:=126397) (s:=2812) (a:=1) (n:=192) (m:=384) (z:=(-108925)) (w:=190240) t419587_419588 t419588_419590
private theorem t419590_419591 : SumOk 7911580 126397 2812 577 192 (-79574) := Fast.checkedFast (by decide +kernel)
private theorem t419591_419592 : SumOk 7911580 126397 2812 769 192 36696 := Fast.checkedFast (by decide +kernel)
private theorem t419590_419592 : SumOk 7911580 126397 2812 577 384 (-42878) := join (v:=7911580) (i:=126397) (s:=2812) (a:=577) (n:=192) (m:=192) (z:=(-79574)) (w:=36696) t419590_419591 t419591_419592
private theorem t419592_419593 : SumOk 7911580 126397 2812 961 192 (-52617) := Fast.checkedFast (by decide +kernel)
private theorem t419593_419594 : SumOk 7911580 126397 2812 1153 192 23171 := Fast.checkedFast (by decide +kernel)
private theorem t419592_419594 : SumOk 7911580 126397 2812 961 384 (-29446) := join (v:=7911580) (i:=126397) (s:=2812) (a:=961) (n:=192) (m:=192) (z:=(-52617)) (w:=23171) t419592_419593 t419593_419594
private theorem t419590_419594 : SumOk 7911580 126397 2812 577 768 (-72324) := join (v:=7911580) (i:=126397) (s:=2812) (a:=577) (n:=384) (m:=384) (z:=(-42878)) (w:=(-29446)) t419590_419592 t419592_419594
private theorem t419587_419594 : SumOk 7911580 126397 2812 1 1344 8991 := join (v:=7911580) (i:=126397) (s:=2812) (a:=1) (n:=576) (m:=768) (z:=81315) (w:=(-72324)) t419587_419590 t419590_419594
private theorem t419594_419595 : SumOk 7911580 126397 2812 1345 192 (-897) := Fast.checkedFast (by decide +kernel)
private theorem t419595_419596 : SumOk 7911580 126397 2812 1537 192 (-13980) := Fast.checkedFast (by decide +kernel)
private theorem t419594_419596 : SumOk 7911580 126397 2812 1345 384 (-14877) := join (v:=7911580) (i:=126397) (s:=2812) (a:=1345) (n:=192) (m:=192) (z:=(-897)) (w:=(-13980)) t419594_419595 t419595_419596
private theorem t419596_419597 : SumOk 7911580 126397 2812 1729 192 2758 := Fast.checkedFast (by decide +kernel)
private theorem t419597_419598 : SumOk 7911580 126397 2812 1921 192 5375 := Fast.checkedFast (by decide +kernel)
private theorem t419596_419598 : SumOk 7911580 126397 2812 1729 384 8133 := join (v:=7911580) (i:=126397) (s:=2812) (a:=1729) (n:=192) (m:=192) (z:=2758) (w:=5375) t419596_419597 t419597_419598
private theorem t419594_419598 : SumOk 7911580 126397 2812 1345 768 (-6744) := join (v:=7911580) (i:=126397) (s:=2812) (a:=1345) (n:=384) (m:=384) (z:=(-14877)) (w:=8133) t419594_419596 t419596_419598
private theorem t419598_419599 : SumOk 7911580 126397 2812 2113 192 (-483) := Fast.checkedFast (by decide +kernel)
private theorem t419599_419600 : SumOk 7911580 126397 2812 2305 192 1324 := Fast.checkedFast (by decide +kernel)
private theorem t419598_419600 : SumOk 7911580 126397 2812 2113 384 841 := join (v:=7911580) (i:=126397) (s:=2812) (a:=2113) (n:=192) (m:=192) (z:=(-483)) (w:=1324) t419598_419599 t419599_419600
private theorem t419600_419601 : SumOk 7911580 126397 2812 2497 192 1269 := Fast.checkedFast (by decide +kernel)
private theorem t419601_419602 : SumOk 7911580 126397 2812 2689 124 (-4356) := Fast.checkedFast (by decide +kernel)
private theorem t419600_419602 : SumOk 7911580 126397 2812 2497 316 (-3087) := join (v:=7911580) (i:=126397) (s:=2812) (a:=2497) (n:=192) (m:=124) (z:=1269) (w:=(-4356)) t419600_419601 t419601_419602
private theorem t419598_419602 : SumOk 7911580 126397 2812 2113 700 (-2246) := join (v:=7911580) (i:=126397) (s:=2812) (a:=2113) (n:=384) (m:=316) (z:=841) (w:=(-3087)) t419598_419600 t419600_419602
private theorem t419594_419602 : SumOk 7911580 126397 2812 1345 1468 (-8990) := join (v:=7911580) (i:=126397) (s:=2812) (a:=1345) (n:=768) (m:=700) (z:=(-6744)) (w:=(-2246)) t419594_419598 t419598_419602
private theorem t419587_419602 : SumOk 7911580 126397 2812 1 2812 1 := join (v:=7911580) (i:=126397) (s:=2812) (a:=1) (n:=1344) (m:=1468) (z:=8991) (w:=(-8990)) t419587_419594 t419594_419602
public theorem p18 : SumOk 7911580 126397 2812 1 2812 1 := t419587_419602
private theorem t419602_419603 : SumOk 7910078 126421 2812 1 192 (-108921) := Fast.checkedFast (by decide +kernel)
private theorem t419603_419604 : SumOk 7910078 126421 2812 193 192 114869 := Fast.checkedFast (by decide +kernel)
private theorem t419604_419605 : SumOk 7910078 126421 2812 385 192 75327 := Fast.checkedFast (by decide +kernel)
private theorem t419603_419605 : SumOk 7910078 126421 2812 193 384 190196 := join (v:=7910078) (i:=126421) (s:=2812) (a:=193) (n:=192) (m:=192) (z:=114869) (w:=75327) t419603_419604 t419604_419605
private theorem t419602_419605 : SumOk 7910078 126421 2812 1 576 81275 := join (v:=7910078) (i:=126421) (s:=2812) (a:=1) (n:=192) (m:=384) (z:=(-108921)) (w:=190196) t419602_419603 t419603_419605
private theorem t419605_419606 : SumOk 7910078 126421 2812 577 192 (-79567) := Fast.checkedFast (by decide +kernel)
private theorem t419606_419607 : SumOk 7910078 126421 2812 769 192 36713 := Fast.checkedFast (by decide +kernel)
private theorem t419605_419607 : SumOk 7910078 126421 2812 577 384 (-42854) := join (v:=7910078) (i:=126421) (s:=2812) (a:=577) (n:=192) (m:=192) (z:=(-79567)) (w:=36713) t419605_419606 t419606_419607
private theorem t419607_419608 : SumOk 7910078 126421 2812 961 192 (-52594) := Fast.checkedFast (by decide +kernel)
private theorem t419608_419609 : SumOk 7910078 126421 2812 1153 192 23159 := Fast.checkedFast (by decide +kernel)
private theorem t419607_419609 : SumOk 7910078 126421 2812 961 384 (-29435) := join (v:=7910078) (i:=126421) (s:=2812) (a:=961) (n:=192) (m:=192) (z:=(-52594)) (w:=23159) t419607_419608 t419608_419609
private theorem t419605_419609 : SumOk 7910078 126421 2812 577 768 (-72289) := join (v:=7910078) (i:=126421) (s:=2812) (a:=577) (n:=384) (m:=384) (z:=(-42854)) (w:=(-29435)) t419605_419607 t419607_419609
private theorem t419602_419609 : SumOk 7910078 126421 2812 1 1344 8986 := join (v:=7910078) (i:=126421) (s:=2812) (a:=1) (n:=576) (m:=768) (z:=81275) (w:=(-72289)) t419602_419605 t419605_419609
private theorem t419609_419610 : SumOk 7910078 126421 2812 1345 192 (-896) := Fast.checkedFast (by decide +kernel)
private theorem t419610_419611 : SumOk 7910078 126421 2812 1537 192 (-13977) := Fast.checkedFast (by decide +kernel)
private theorem t419609_419611 : SumOk 7910078 126421 2812 1345 384 (-14873) := join (v:=7910078) (i:=126421) (s:=2812) (a:=1345) (n:=192) (m:=192) (z:=(-896)) (w:=(-13977)) t419609_419610 t419610_419611
private theorem t419611_419612 : SumOk 7910078 126421 2812 1729 192 2768 := Fast.checkedFast (by decide +kernel)
private theorem t419612_419613 : SumOk 7910078 126421 2812 1921 192 5359 := Fast.checkedFast (by decide +kernel)
private theorem t419611_419613 : SumOk 7910078 126421 2812 1729 384 8127 := join (v:=7910078) (i:=126421) (s:=2812) (a:=1729) (n:=192) (m:=192) (z:=2768) (w:=5359) t419611_419612 t419612_419613
private theorem t419609_419613 : SumOk 7910078 126421 2812 1345 768 (-6746) := join (v:=7910078) (i:=126421) (s:=2812) (a:=1345) (n:=384) (m:=384) (z:=(-14873)) (w:=8127) t419609_419611 t419611_419613
private theorem t419613_419614 : SumOk 7910078 126421 2812 2113 192 (-468) := Fast.checkedFast (by decide +kernel)
private theorem t419614_419615 : SumOk 7910078 126421 2812 2305 192 1331 := Fast.checkedFast (by decide +kernel)
private theorem t419613_419615 : SumOk 7910078 126421 2812 2113 384 863 := join (v:=7910078) (i:=126421) (s:=2812) (a:=2113) (n:=192) (m:=192) (z:=(-468)) (w:=1331) t419613_419614 t419614_419615
private theorem t419615_419616 : SumOk 7910078 126421 2812 2497 192 1249 := Fast.checkedFast (by decide +kernel)
private theorem t419616_419617 : SumOk 7910078 126421 2812 2689 124 (-4351) := Fast.checkedFast (by decide +kernel)
private theorem t419615_419617 : SumOk 7910078 126421 2812 2497 316 (-3102) := join (v:=7910078) (i:=126421) (s:=2812) (a:=2497) (n:=192) (m:=124) (z:=1249) (w:=(-4351)) t419615_419616 t419616_419617
private theorem t419613_419617 : SumOk 7910078 126421 2812 2113 700 (-2239) := join (v:=7910078) (i:=126421) (s:=2812) (a:=2113) (n:=384) (m:=316) (z:=863) (w:=(-3102)) t419613_419615 t419615_419617
private theorem t419609_419617 : SumOk 7910078 126421 2812 1345 1468 (-8985) := join (v:=7910078) (i:=126421) (s:=2812) (a:=1345) (n:=768) (m:=700) (z:=(-6746)) (w:=(-2239)) t419609_419613 t419613_419617
private theorem t419602_419617 : SumOk 7910078 126421 2812 1 2812 1 := join (v:=7910078) (i:=126421) (s:=2812) (a:=1) (n:=1344) (m:=1468) (z:=8986) (w:=(-8985)) t419602_419609 t419609_419617
public theorem p19 : SumOk 7910078 126421 2812 1 2812 1 := t419602_419617
private theorem t419617_419618 : SumOk 7909327 126433 2812 1 192 (-108884) := Fast.checkedFast (by decide +kernel)
private theorem t419618_419619 : SumOk 7909327 126433 2812 193 192 114842 := Fast.checkedFast (by decide +kernel)
private theorem t419619_419620 : SumOk 7909327 126433 2812 385 192 75292 := Fast.checkedFast (by decide +kernel)
private theorem t419618_419620 : SumOk 7909327 126433 2812 193 384 190134 := join (v:=7909327) (i:=126433) (s:=2812) (a:=193) (n:=192) (m:=192) (z:=114842) (w:=75292) t419618_419619 t419619_419620
private theorem t419617_419620 : SumOk 7909327 126433 2812 1 576 81250 := join (v:=7909327) (i:=126433) (s:=2812) (a:=1) (n:=192) (m:=384) (z:=(-108884)) (w:=190134) t419617_419618 t419618_419620
private theorem t419620_419621 : SumOk 7909327 126433 2812 577 192 (-79555) := Fast.checkedFast (by decide +kernel)
private theorem t419621_419622 : SumOk 7909327 126433 2812 769 192 36707 := Fast.checkedFast (by decide +kernel)
private theorem t419620_419622 : SumOk 7909327 126433 2812 577 384 (-42848) := join (v:=7909327) (i:=126433) (s:=2812) (a:=577) (n:=192) (m:=192) (z:=(-79555)) (w:=36707) t419620_419621 t419621_419622
private theorem t419622_419623 : SumOk 7909327 126433 2812 961 192 (-52601) := Fast.checkedFast (by decide +kernel)
private theorem t419623_419624 : SumOk 7909327 126433 2812 1153 192 23170 := Fast.checkedFast (by decide +kernel)
private theorem t419622_419624 : SumOk 7909327 126433 2812 961 384 (-29431) := join (v:=7909327) (i:=126433) (s:=2812) (a:=961) (n:=192) (m:=192) (z:=(-52601)) (w:=23170) t419622_419623 t419623_419624
private theorem t419620_419624 : SumOk 7909327 126433 2812 577 768 (-72279) := join (v:=7909327) (i:=126433) (s:=2812) (a:=577) (n:=384) (m:=384) (z:=(-42848)) (w:=(-29431)) t419620_419622 t419622_419624
private theorem t419617_419624 : SumOk 7909327 126433 2812 1 1344 8971 := join (v:=7909327) (i:=126433) (s:=2812) (a:=1) (n:=576) (m:=768) (z:=81250) (w:=(-72279)) t419617_419620 t419620_419624
private theorem t419624_419625 : SumOk 7909327 126433 2812 1345 192 (-913) := Fast.checkedFast (by decide +kernel)
private theorem t419625_419626 : SumOk 7909327 126433 2812 1537 192 (-13965) := Fast.checkedFast (by decide +kernel)
private theorem t419624_419626 : SumOk 7909327 126433 2812 1345 384 (-14878) := join (v:=7909327) (i:=126433) (s:=2812) (a:=1345) (n:=192) (m:=192) (z:=(-913)) (w:=(-13965)) t419624_419625 t419625_419626
private theorem t419626_419627 : SumOk 7909327 126433 2812 1729 192 2774 := Fast.checkedFast (by decide +kernel)
private theorem t419627_419628 : SumOk 7909327 126433 2812 1921 192 5369 := Fast.checkedFast (by decide +kernel)
private theorem t419626_419628 : SumOk 7909327 126433 2812 1729 384 8143 := join (v:=7909327) (i:=126433) (s:=2812) (a:=1729) (n:=192) (m:=192) (z:=2774) (w:=5369) t419626_419627 t419627_419628
private theorem t419624_419628 : SumOk 7909327 126433 2812 1345 768 (-6735) := join (v:=7909327) (i:=126433) (s:=2812) (a:=1345) (n:=384) (m:=384) (z:=(-14878)) (w:=8143) t419624_419626 t419626_419628
private theorem t419628_419629 : SumOk 7909327 126433 2812 2113 192 (-462) := Fast.checkedFast (by decide +kernel)
private theorem t419629_419630 : SumOk 7909327 126433 2812 2305 192 1327 := Fast.checkedFast (by decide +kernel)
private theorem t419628_419630 : SumOk 7909327 126433 2812 2113 384 865 := join (v:=7909327) (i:=126433) (s:=2812) (a:=2113) (n:=192) (m:=192) (z:=(-462)) (w:=1327) t419628_419629 t419629_419630
private theorem t419630_419631 : SumOk 7909327 126433 2812 2497 192 1249 := Fast.checkedFast (by decide +kernel)
private theorem t419631_419632 : SumOk 7909327 126433 2812 2689 124 (-4349) := Fast.checkedFast (by decide +kernel)
private theorem t419630_419632 : SumOk 7909327 126433 2812 2497 316 (-3100) := join (v:=7909327) (i:=126433) (s:=2812) (a:=2497) (n:=192) (m:=124) (z:=1249) (w:=(-4349)) t419630_419631 t419631_419632
private theorem t419628_419632 : SumOk 7909327 126433 2812 2113 700 (-2235) := join (v:=7909327) (i:=126433) (s:=2812) (a:=2113) (n:=384) (m:=316) (z:=865) (w:=(-3100)) t419628_419630 t419630_419632
private theorem t419624_419632 : SumOk 7909327 126433 2812 1345 1468 (-8970) := join (v:=7909327) (i:=126433) (s:=2812) (a:=1345) (n:=768) (m:=700) (z:=(-6735)) (w:=(-2235)) t419624_419628 t419628_419632
private theorem t419617_419632 : SumOk 7909327 126433 2812 1 2812 1 := join (v:=7909327) (i:=126433) (s:=2812) (a:=1) (n:=1344) (m:=1468) (z:=8971) (w:=(-8970)) t419617_419624 t419624_419632
public theorem p20 : SumOk 7909327 126433 2812 1 2812 1 := t419617_419632
private theorem t419632_419633 : SumOk 7908701 126443 2812 1 192 (-108884) := Fast.checkedFast (by decide +kernel)
private theorem t419633_419634 : SumOk 7908701 126443 2812 193 192 114871 := Fast.checkedFast (by decide +kernel)
private theorem t419634_419635 : SumOk 7908701 126443 2812 385 192 75280 := Fast.checkedFast (by decide +kernel)
private theorem t419633_419635 : SumOk 7908701 126443 2812 193 384 190151 := join (v:=7908701) (i:=126443) (s:=2812) (a:=193) (n:=192) (m:=192) (z:=114871) (w:=75280) t419633_419634 t419634_419635
private theorem t419632_419635 : SumOk 7908701 126443 2812 1 576 81267 := join (v:=7908701) (i:=126443) (s:=2812) (a:=1) (n:=192) (m:=384) (z:=(-108884)) (w:=190151) t419632_419633 t419633_419635
private theorem t419635_419636 : SumOk 7908701 126443 2812 577 192 (-79571) := Fast.checkedFast (by decide +kernel)
private theorem t419636_419637 : SumOk 7908701 126443 2812 769 192 36704 := Fast.checkedFast (by decide +kernel)
private theorem t419635_419637 : SumOk 7908701 126443 2812 577 384 (-42867) := join (v:=7908701) (i:=126443) (s:=2812) (a:=577) (n:=192) (m:=192) (z:=(-79571)) (w:=36704) t419635_419636 t419636_419637
private theorem t419637_419638 : SumOk 7908701 126443 2812 961 192 (-52597) := Fast.checkedFast (by decide +kernel)
private theorem t419638_419639 : SumOk 7908701 126443 2812 1153 192 23172 := Fast.checkedFast (by decide +kernel)
private theorem t419637_419639 : SumOk 7908701 126443 2812 961 384 (-29425) := join (v:=7908701) (i:=126443) (s:=2812) (a:=961) (n:=192) (m:=192) (z:=(-52597)) (w:=23172) t419637_419638 t419638_419639
private theorem t419635_419639 : SumOk 7908701 126443 2812 577 768 (-72292) := join (v:=7908701) (i:=126443) (s:=2812) (a:=577) (n:=384) (m:=384) (z:=(-42867)) (w:=(-29425)) t419635_419637 t419637_419639
private theorem t419632_419639 : SumOk 7908701 126443 2812 1 1344 8975 := join (v:=7908701) (i:=126443) (s:=2812) (a:=1) (n:=576) (m:=768) (z:=81267) (w:=(-72292)) t419632_419635 t419635_419639
private theorem t419639_419640 : SumOk 7908701 126443 2812 1345 192 (-912) := Fast.checkedFast (by decide +kernel)
private theorem t419640_419641 : SumOk 7908701 126443 2812 1537 192 (-13961) := Fast.checkedFast (by decide +kernel)
private theorem t419639_419641 : SumOk 7908701 126443 2812 1345 384 (-14873) := join (v:=7908701) (i:=126443) (s:=2812) (a:=1345) (n:=192) (m:=192) (z:=(-912)) (w:=(-13961)) t419639_419640 t419640_419641
private theorem t419641_419642 : SumOk 7908701 126443 2812 1729 192 2750 := Fast.checkedFast (by decide +kernel)
private theorem t419642_419643 : SumOk 7908701 126443 2812 1921 192 5373 := Fast.checkedFast (by decide +kernel)
private theorem t419641_419643 : SumOk 7908701 126443 2812 1729 384 8123 := join (v:=7908701) (i:=126443) (s:=2812) (a:=1729) (n:=192) (m:=192) (z:=2750) (w:=5373) t419641_419642 t419642_419643
private theorem t419639_419643 : SumOk 7908701 126443 2812 1345 768 (-6750) := join (v:=7908701) (i:=126443) (s:=2812) (a:=1345) (n:=384) (m:=384) (z:=(-14873)) (w:=8123) t419639_419641 t419641_419643
private theorem t419643_419644 : SumOk 7908701 126443 2812 2113 192 (-456) := Fast.checkedFast (by decide +kernel)
private theorem t419644_419645 : SumOk 7908701 126443 2812 2305 192 1327 := Fast.checkedFast (by decide +kernel)
private theorem t419643_419645 : SumOk 7908701 126443 2812 2113 384 871 := join (v:=7908701) (i:=126443) (s:=2812) (a:=2113) (n:=192) (m:=192) (z:=(-456)) (w:=1327) t419643_419644 t419644_419645
private theorem t419645_419646 : SumOk 7908701 126443 2812 2497 192 1242 := Fast.checkedFast (by decide +kernel)
private theorem t419646_419647 : SumOk 7908701 126443 2812 2689 124 (-4337) := Fast.checkedFast (by decide +kernel)
private theorem t419645_419647 : SumOk 7908701 126443 2812 2497 316 (-3095) := join (v:=7908701) (i:=126443) (s:=2812) (a:=2497) (n:=192) (m:=124) (z:=1242) (w:=(-4337)) t419645_419646 t419646_419647
private theorem t419643_419647 : SumOk 7908701 126443 2812 2113 700 (-2224) := join (v:=7908701) (i:=126443) (s:=2812) (a:=2113) (n:=384) (m:=316) (z:=871) (w:=(-3095)) t419643_419645 t419645_419647
private theorem t419639_419647 : SumOk 7908701 126443 2812 1345 1468 (-8974) := join (v:=7908701) (i:=126443) (s:=2812) (a:=1345) (n:=768) (m:=700) (z:=(-6750)) (w:=(-2224)) t419639_419643 t419643_419647
private theorem t419632_419647 : SumOk 7908701 126443 2812 1 2812 1 := join (v:=7908701) (i:=126443) (s:=2812) (a:=1) (n:=1344) (m:=1468) (z:=8975) (w:=(-8974)) t419632_419639 t419639_419647
public theorem p21 : SumOk 7908701 126443 2812 1 2812 1 := t419632_419647
private theorem t419647_419648 : SumOk 7907826 126457 2812 1 192 (-108845) := Fast.checkedFast (by decide +kernel)
private theorem t419648_419649 : SumOk 7907826 126457 2812 193 192 114824 := Fast.checkedFast (by decide +kernel)
private theorem t419649_419650 : SumOk 7907826 126457 2812 385 192 75274 := Fast.checkedFast (by decide +kernel)
private theorem t419648_419650 : SumOk 7907826 126457 2812 193 384 190098 := join (v:=7907826) (i:=126457) (s:=2812) (a:=193) (n:=192) (m:=192) (z:=114824) (w:=75274) t419648_419649 t419649_419650
private theorem t419647_419650 : SumOk 7907826 126457 2812 1 576 81253 := join (v:=7907826) (i:=126457) (s:=2812) (a:=1) (n:=192) (m:=384) (z:=(-108845)) (w:=190098) t419647_419648 t419648_419650
private theorem t419650_419651 : SumOk 7907826 126457 2812 577 192 (-79563) := Fast.checkedFast (by decide +kernel)
private theorem t419651_419652 : SumOk 7907826 126457 2812 769 192 36712 := Fast.checkedFast (by decide +kernel)
private theorem t419650_419652 : SumOk 7907826 126457 2812 577 384 (-42851) := join (v:=7907826) (i:=126457) (s:=2812) (a:=577) (n:=192) (m:=192) (z:=(-79563)) (w:=36712) t419650_419651 t419651_419652
private theorem t419652_419653 : SumOk 7907826 126457 2812 961 192 (-52593) := Fast.checkedFast (by decide +kernel)
private theorem t419653_419654 : SumOk 7907826 126457 2812 1153 192 23173 := Fast.checkedFast (by decide +kernel)
private theorem t419652_419654 : SumOk 7907826 126457 2812 961 384 (-29420) := join (v:=7907826) (i:=126457) (s:=2812) (a:=961) (n:=192) (m:=192) (z:=(-52593)) (w:=23173) t419652_419653 t419653_419654
private theorem t419650_419654 : SumOk 7907826 126457 2812 577 768 (-72271) := join (v:=7907826) (i:=126457) (s:=2812) (a:=577) (n:=384) (m:=384) (z:=(-42851)) (w:=(-29420)) t419650_419652 t419652_419654
private theorem t419647_419654 : SumOk 7907826 126457 2812 1 1344 8982 := join (v:=7907826) (i:=126457) (s:=2812) (a:=1) (n:=576) (m:=768) (z:=81253) (w:=(-72271)) t419647_419650 t419650_419654
private theorem t419654_419655 : SumOk 7907826 126457 2812 1345 192 (-899) := Fast.checkedFast (by decide +kernel)
private theorem t419655_419656 : SumOk 7907826 126457 2812 1537 192 (-13960) := Fast.checkedFast (by decide +kernel)
private theorem t419654_419656 : SumOk 7907826 126457 2812 1345 384 (-14859) := join (v:=7907826) (i:=126457) (s:=2812) (a:=1345) (n:=192) (m:=192) (z:=(-899)) (w:=(-13960)) t419654_419655 t419655_419656
private theorem t419656_419657 : SumOk 7907826 126457 2812 1729 192 2751 := Fast.checkedFast (by decide +kernel)
private theorem t419657_419658 : SumOk 7907826 126457 2812 1921 192 5366 := Fast.checkedFast (by decide +kernel)
private theorem t419656_419658 : SumOk 7907826 126457 2812 1729 384 8117 := join (v:=7907826) (i:=126457) (s:=2812) (a:=1729) (n:=192) (m:=192) (z:=2751) (w:=5366) t419656_419657 t419657_419658
private theorem t419654_419658 : SumOk 7907826 126457 2812 1345 768 (-6742) := join (v:=7907826) (i:=126457) (s:=2812) (a:=1345) (n:=384) (m:=384) (z:=(-14859)) (w:=8117) t419654_419656 t419656_419658
private theorem t419658_419659 : SumOk 7907826 126457 2812 2113 192 (-457) := Fast.checkedFast (by decide +kernel)
private theorem t419659_419660 : SumOk 7907826 126457 2812 2305 192 1322 := Fast.checkedFast (by decide +kernel)
private theorem t419658_419660 : SumOk 7907826 126457 2812 2113 384 865 := join (v:=7907826) (i:=126457) (s:=2812) (a:=2113) (n:=192) (m:=192) (z:=(-457)) (w:=1322) t419658_419659 t419659_419660
private theorem t419660_419661 : SumOk 7907826 126457 2812 2497 192 1226 := Fast.checkedFast (by decide +kernel)
private theorem t419661_419662 : SumOk 7907826 126457 2812 2689 124 (-4330) := Fast.checkedFast (by decide +kernel)
private theorem t419660_419662 : SumOk 7907826 126457 2812 2497 316 (-3104) := join (v:=7907826) (i:=126457) (s:=2812) (a:=2497) (n:=192) (m:=124) (z:=1226) (w:=(-4330)) t419660_419661 t419661_419662
private theorem t419658_419662 : SumOk 7907826 126457 2812 2113 700 (-2239) := join (v:=7907826) (i:=126457) (s:=2812) (a:=2113) (n:=384) (m:=316) (z:=865) (w:=(-3104)) t419658_419660 t419660_419662
private theorem t419654_419662 : SumOk 7907826 126457 2812 1345 1468 (-8981) := join (v:=7907826) (i:=126457) (s:=2812) (a:=1345) (n:=768) (m:=700) (z:=(-6742)) (w:=(-2239)) t419654_419658 t419658_419662
private theorem t419647_419662 : SumOk 7907826 126457 2812 1 2812 1 := join (v:=7907826) (i:=126457) (s:=2812) (a:=1) (n:=1344) (m:=1468) (z:=8982) (w:=(-8981)) t419647_419654 t419654_419662
public theorem p22 : SumOk 7907826 126457 2812 1 2812 1 := t419647_419662
private theorem t419662_419663 : SumOk 7907576 126461 2812 1 192 (-108825) := Fast.checkedFast (by decide +kernel)
private theorem t419663_419664 : SumOk 7907576 126461 2812 193 192 114805 := Fast.checkedFast (by decide +kernel)
private theorem t419664_419665 : SumOk 7907576 126461 2812 385 192 75272 := Fast.checkedFast (by decide +kernel)
private theorem t419663_419665 : SumOk 7907576 126461 2812 193 384 190077 := join (v:=7907576) (i:=126461) (s:=2812) (a:=193) (n:=192) (m:=192) (z:=114805) (w:=75272) t419663_419664 t419664_419665
private theorem t419662_419665 : SumOk 7907576 126461 2812 1 576 81252 := join (v:=7907576) (i:=126461) (s:=2812) (a:=1) (n:=192) (m:=384) (z:=(-108825)) (w:=190077) t419662_419663 t419663_419665
private theorem t419665_419666 : SumOk 7907576 126461 2812 577 192 (-79558) := Fast.checkedFast (by decide +kernel)
private theorem t419666_419667 : SumOk 7907576 126461 2812 769 192 36708 := Fast.checkedFast (by decide +kernel)
private theorem t419665_419667 : SumOk 7907576 126461 2812 577 384 (-42850) := join (v:=7907576) (i:=126461) (s:=2812) (a:=577) (n:=192) (m:=192) (z:=(-79558)) (w:=36708) t419665_419666 t419666_419667
private theorem t419667_419668 : SumOk 7907576 126461 2812 961 192 (-52593) := Fast.checkedFast (by decide +kernel)
private theorem t419668_419669 : SumOk 7907576 126461 2812 1153 192 23164 := Fast.checkedFast (by decide +kernel)
private theorem t419667_419669 : SumOk 7907576 126461 2812 961 384 (-29429) := join (v:=7907576) (i:=126461) (s:=2812) (a:=961) (n:=192) (m:=192) (z:=(-52593)) (w:=23164) t419667_419668 t419668_419669
private theorem t419665_419669 : SumOk 7907576 126461 2812 577 768 (-72279) := join (v:=7907576) (i:=126461) (s:=2812) (a:=577) (n:=384) (m:=384) (z:=(-42850)) (w:=(-29429)) t419665_419667 t419667_419669
private theorem t419662_419669 : SumOk 7907576 126461 2812 1 1344 8973 := join (v:=7907576) (i:=126461) (s:=2812) (a:=1) (n:=576) (m:=768) (z:=81252) (w:=(-72279)) t419662_419665 t419665_419669
private theorem t419669_419670 : SumOk 7907576 126461 2812 1345 192 (-901) := Fast.checkedFast (by decide +kernel)
private theorem t419670_419671 : SumOk 7907576 126461 2812 1537 192 (-13964) := Fast.checkedFast (by decide +kernel)
private theorem t419669_419671 : SumOk 7907576 126461 2812 1345 384 (-14865) := join (v:=7907576) (i:=126461) (s:=2812) (a:=1345) (n:=192) (m:=192) (z:=(-901)) (w:=(-13964)) t419669_419670 t419670_419671
private theorem t419671_419672 : SumOk 7907576 126461 2812 1729 192 2749 := Fast.checkedFast (by decide +kernel)
private theorem t419672_419673 : SumOk 7907576 126461 2812 1921 192 5370 := Fast.checkedFast (by decide +kernel)
private theorem t419671_419673 : SumOk 7907576 126461 2812 1729 384 8119 := join (v:=7907576) (i:=126461) (s:=2812) (a:=1729) (n:=192) (m:=192) (z:=2749) (w:=5370) t419671_419672 t419672_419673
private theorem t419669_419673 : SumOk 7907576 126461 2812 1345 768 (-6746) := join (v:=7907576) (i:=126461) (s:=2812) (a:=1345) (n:=384) (m:=384) (z:=(-14865)) (w:=8119) t419669_419671 t419671_419673
private theorem t419673_419674 : SumOk 7907576 126461 2812 2113 192 (-449) := Fast.checkedFast (by decide +kernel)
private theorem t419674_419675 : SumOk 7907576 126461 2812 2305 192 1328 := Fast.checkedFast (by decide +kernel)
private theorem t419673_419675 : SumOk 7907576 126461 2812 2113 384 879 := join (v:=7907576) (i:=126461) (s:=2812) (a:=2113) (n:=192) (m:=192) (z:=(-449)) (w:=1328) t419673_419674 t419674_419675
private theorem t419675_419676 : SumOk 7907576 126461 2812 2497 192 1226 := Fast.checkedFast (by decide +kernel)
private theorem t419676_419677 : SumOk 7907576 126461 2812 2689 124 (-4331) := Fast.checkedFast (by decide +kernel)
private theorem t419675_419677 : SumOk 7907576 126461 2812 2497 316 (-3105) := join (v:=7907576) (i:=126461) (s:=2812) (a:=2497) (n:=192) (m:=124) (z:=1226) (w:=(-4331)) t419675_419676 t419676_419677
private theorem t419673_419677 : SumOk 7907576 126461 2812 2113 700 (-2226) := join (v:=7907576) (i:=126461) (s:=2812) (a:=2113) (n:=384) (m:=316) (z:=879) (w:=(-3105)) t419673_419675 t419675_419677
private theorem t419669_419677 : SumOk 7907576 126461 2812 1345 1468 (-8972) := join (v:=7907576) (i:=126461) (s:=2812) (a:=1345) (n:=768) (m:=700) (z:=(-6746)) (w:=(-2226)) t419669_419673 t419673_419677
private theorem t419662_419677 : SumOk 7907576 126461 2812 1 2812 1 := join (v:=7907576) (i:=126461) (s:=2812) (a:=1) (n:=1344) (m:=1468) (z:=8973) (w:=(-8972)) t419662_419669 t419669_419677
public theorem p23 : SumOk 7907576 126461 2812 1 2812 1 := t419662_419677
private theorem t419677_419678 : SumOk 7906825 126473 2811 1 192 (-108804) := Fast.checkedFast (by decide +kernel)
private theorem t419678_419679 : SumOk 7906825 126473 2811 193 192 114773 := Fast.checkedFast (by decide +kernel)
private theorem t419679_419680 : SumOk 7906825 126473 2811 385 192 75257 := Fast.checkedFast (by decide +kernel)
private theorem t419678_419680 : SumOk 7906825 126473 2811 193 384 190030 := join (v:=7906825) (i:=126473) (s:=2811) (a:=193) (n:=192) (m:=192) (z:=114773) (w:=75257) t419678_419679 t419679_419680
private theorem t419677_419680 : SumOk 7906825 126473 2811 1 576 81226 := join (v:=7906825) (i:=126473) (s:=2811) (a:=1) (n:=192) (m:=384) (z:=(-108804)) (w:=190030) t419677_419678 t419678_419680
private theorem t419680_419681 : SumOk 7906825 126473 2811 577 192 (-79546) := Fast.checkedFast (by decide +kernel)
private theorem t419681_419682 : SumOk 7906825 126473 2811 769 192 36717 := Fast.checkedFast (by decide +kernel)
private theorem t419680_419682 : SumOk 7906825 126473 2811 577 384 (-42829) := join (v:=7906825) (i:=126473) (s:=2811) (a:=577) (n:=192) (m:=192) (z:=(-79546)) (w:=36717) t419680_419681 t419681_419682
private theorem t419682_419683 : SumOk 7906825 126473 2811 961 192 (-52608) := Fast.checkedFast (by decide +kernel)
private theorem t419683_419684 : SumOk 7906825 126473 2811 1153 192 23168 := Fast.checkedFast (by decide +kernel)
private theorem t419682_419684 : SumOk 7906825 126473 2811 961 384 (-29440) := join (v:=7906825) (i:=126473) (s:=2811) (a:=961) (n:=192) (m:=192) (z:=(-52608)) (w:=23168) t419682_419683 t419683_419684
private theorem t419680_419684 : SumOk 7906825 126473 2811 577 768 (-72269) := join (v:=7906825) (i:=126473) (s:=2811) (a:=577) (n:=384) (m:=384) (z:=(-42829)) (w:=(-29440)) t419680_419682 t419682_419684
private theorem t419677_419684 : SumOk 7906825 126473 2811 1 1344 8957 := join (v:=7906825) (i:=126473) (s:=2811) (a:=1) (n:=576) (m:=768) (z:=81226) (w:=(-72269)) t419677_419680 t419680_419684
private theorem t419684_419685 : SumOk 7906825 126473 2811 1345 192 (-895) := Fast.checkedFast (by decide +kernel)
private theorem t419685_419686 : SumOk 7906825 126473 2811 1537 192 (-13959) := Fast.checkedFast (by decide +kernel)
private theorem t419684_419686 : SumOk 7906825 126473 2811 1345 384 (-14854) := join (v:=7906825) (i:=126473) (s:=2811) (a:=1345) (n:=192) (m:=192) (z:=(-895)) (w:=(-13959)) t419684_419685 t419685_419686
private theorem t419686_419687 : SumOk 7906825 126473 2811 1729 192 2747 := Fast.checkedFast (by decide +kernel)
private theorem t419687_419688 : SumOk 7906825 126473 2811 1921 192 5375 := Fast.checkedFast (by decide +kernel)
private theorem t419686_419688 : SumOk 7906825 126473 2811 1729 384 8122 := join (v:=7906825) (i:=126473) (s:=2811) (a:=1729) (n:=192) (m:=192) (z:=2747) (w:=5375) t419686_419687 t419687_419688
private theorem t419684_419688 : SumOk 7906825 126473 2811 1345 768 (-6732) := join (v:=7906825) (i:=126473) (s:=2811) (a:=1345) (n:=384) (m:=384) (z:=(-14854)) (w:=8122) t419684_419686 t419686_419688
private theorem t419688_419689 : SumOk 7906825 126473 2811 2113 192 (-439) := Fast.checkedFast (by decide +kernel)
private theorem t419689_419690 : SumOk 7906825 126473 2811 2305 192 1321 := Fast.checkedFast (by decide +kernel)
private theorem t419688_419690 : SumOk 7906825 126473 2811 2113 384 882 := join (v:=7906825) (i:=126473) (s:=2811) (a:=2113) (n:=192) (m:=192) (z:=(-439)) (w:=1321) t419688_419689 t419689_419690
private theorem t419690_419691 : SumOk 7906825 126473 2811 2497 192 1224 := Fast.checkedFast (by decide +kernel)
private theorem t419691_419692 : SumOk 7906825 126473 2811 2689 123 (-4330) := Fast.checkedFast (by decide +kernel)
private theorem t419690_419692 : SumOk 7906825 126473 2811 2497 315 (-3106) := join (v:=7906825) (i:=126473) (s:=2811) (a:=2497) (n:=192) (m:=123) (z:=1224) (w:=(-4330)) t419690_419691 t419691_419692
private theorem t419688_419692 : SumOk 7906825 126473 2811 2113 699 (-2224) := join (v:=7906825) (i:=126473) (s:=2811) (a:=2113) (n:=384) (m:=315) (z:=882) (w:=(-3106)) t419688_419690 t419690_419692
private theorem t419684_419692 : SumOk 7906825 126473 2811 1345 1467 (-8956) := join (v:=7906825) (i:=126473) (s:=2811) (a:=1345) (n:=768) (m:=699) (z:=(-6732)) (w:=(-2224)) t419684_419688 t419688_419692
private theorem t419677_419692 : SumOk 7906825 126473 2811 1 2811 1 := join (v:=7906825) (i:=126473) (s:=2811) (a:=1) (n:=1344) (m:=1467) (z:=8957) (w:=(-8956)) t419677_419684 t419684_419692
public theorem p24 : SumOk 7906825 126473 2811 1 2811 1 := t419677_419692
private theorem t419692_419693 : SumOk 7906325 126481 2811 1 192 (-108798) := Fast.checkedFast (by decide +kernel)
private theorem t419693_419694 : SumOk 7906325 126481 2811 193 192 114765 := Fast.checkedFast (by decide +kernel)
private theorem t419694_419695 : SumOk 7906325 126481 2811 385 192 75253 := Fast.checkedFast (by decide +kernel)
private theorem t419693_419695 : SumOk 7906325 126481 2811 193 384 190018 := join (v:=7906325) (i:=126481) (s:=2811) (a:=193) (n:=192) (m:=192) (z:=114765) (w:=75253) t419693_419694 t419694_419695
private theorem t419692_419695 : SumOk 7906325 126481 2811 1 576 81220 := join (v:=7906325) (i:=126481) (s:=2811) (a:=1) (n:=192) (m:=384) (z:=(-108798)) (w:=190018) t419692_419693 t419693_419695
private theorem t419695_419696 : SumOk 7906325 126481 2811 577 192 (-79548) := Fast.checkedFast (by decide +kernel)
private theorem t419696_419697 : SumOk 7906325 126481 2811 769 192 36710 := Fast.checkedFast (by decide +kernel)
private theorem t419695_419697 : SumOk 7906325 126481 2811 577 384 (-42838) := join (v:=7906325) (i:=126481) (s:=2811) (a:=577) (n:=192) (m:=192) (z:=(-79548)) (w:=36710) t419695_419696 t419696_419697
private theorem t419697_419698 : SumOk 7906325 126481 2811 961 192 (-52602) := Fast.checkedFast (by decide +kernel)
private theorem t419698_419699 : SumOk 7906325 126481 2811 1153 192 23170 := Fast.checkedFast (by decide +kernel)
private theorem t419697_419699 : SumOk 7906325 126481 2811 961 384 (-29432) := join (v:=7906325) (i:=126481) (s:=2811) (a:=961) (n:=192) (m:=192) (z:=(-52602)) (w:=23170) t419697_419698 t419698_419699
private theorem t419695_419699 : SumOk 7906325 126481 2811 577 768 (-72270) := join (v:=7906325) (i:=126481) (s:=2811) (a:=577) (n:=384) (m:=384) (z:=(-42838)) (w:=(-29432)) t419695_419697 t419697_419699
private theorem t419692_419699 : SumOk 7906325 126481 2811 1 1344 8950 := join (v:=7906325) (i:=126481) (s:=2811) (a:=1) (n:=576) (m:=768) (z:=81220) (w:=(-72270)) t419692_419695 t419695_419699
private theorem t419699_419700 : SumOk 7906325 126481 2811 1345 192 (-896) := Fast.checkedFast (by decide +kernel)
private theorem t419700_419701 : SumOk 7906325 126481 2811 1537 192 (-13967) := Fast.checkedFast (by decide +kernel)
private theorem t419699_419701 : SumOk 7906325 126481 2811 1345 384 (-14863) := join (v:=7906325) (i:=126481) (s:=2811) (a:=1345) (n:=192) (m:=192) (z:=(-896)) (w:=(-13967)) t419699_419700 t419700_419701
private theorem t419701_419702 : SumOk 7906325 126481 2811 1729 192 2764 := Fast.checkedFast (by decide +kernel)
private theorem t419702_419703 : SumOk 7906325 126481 2811 1921 192 5362 := Fast.checkedFast (by decide +kernel)
private theorem t419701_419703 : SumOk 7906325 126481 2811 1729 384 8126 := join (v:=7906325) (i:=126481) (s:=2811) (a:=1729) (n:=192) (m:=192) (z:=2764) (w:=5362) t419701_419702 t419702_419703
private theorem t419699_419703 : SumOk 7906325 126481 2811 1345 768 (-6737) := join (v:=7906325) (i:=126481) (s:=2811) (a:=1345) (n:=384) (m:=384) (z:=(-14863)) (w:=8126) t419699_419701 t419701_419703
private theorem t419703_419704 : SumOk 7906325 126481 2811 2113 192 (-434) := Fast.checkedFast (by decide +kernel)
private theorem t419704_419705 : SumOk 7906325 126481 2811 2305 192 1327 := Fast.checkedFast (by decide +kernel)
private theorem t419703_419705 : SumOk 7906325 126481 2811 2113 384 893 := join (v:=7906325) (i:=126481) (s:=2811) (a:=2113) (n:=192) (m:=192) (z:=(-434)) (w:=1327) t419703_419704 t419704_419705
private theorem t419705_419706 : SumOk 7906325 126481 2811 2497 192 1225 := Fast.checkedFast (by decide +kernel)
private theorem t419706_419707 : SumOk 7906325 126481 2811 2689 123 (-4330) := Fast.checkedFast (by decide +kernel)
private theorem t419705_419707 : SumOk 7906325 126481 2811 2497 315 (-3105) := join (v:=7906325) (i:=126481) (s:=2811) (a:=2497) (n:=192) (m:=123) (z:=1225) (w:=(-4330)) t419705_419706 t419706_419707
private theorem t419703_419707 : SumOk 7906325 126481 2811 2113 699 (-2212) := join (v:=7906325) (i:=126481) (s:=2811) (a:=2113) (n:=384) (m:=315) (z:=893) (w:=(-3105)) t419703_419705 t419705_419707
private theorem t419699_419707 : SumOk 7906325 126481 2811 1345 1467 (-8949) := join (v:=7906325) (i:=126481) (s:=2811) (a:=1345) (n:=768) (m:=699) (z:=(-6737)) (w:=(-2212)) t419699_419703 t419703_419707
private theorem t419692_419707 : SumOk 7906325 126481 2811 1 2811 1 := join (v:=7906325) (i:=126481) (s:=2811) (a:=1) (n:=1344) (m:=1467) (z:=8950) (w:=(-8949)) t419692_419699 t419699_419707
public theorem p25 : SumOk 7906325 126481 2811 1 2811 1 := t419692_419707
private theorem t419707_419708 : SumOk 7905950 126487 2811 1 192 (-108784) := Fast.checkedFast (by decide +kernel)
private theorem t419708_419709 : SumOk 7905950 126487 2811 193 192 114771 := Fast.checkedFast (by decide +kernel)
private theorem t419707_419709 : SumOk 7905950 126487 2811 1 384 5987 := join (v:=7905950) (i:=126487) (s:=2811) (a:=1) (n:=192) (m:=192) (z:=(-108784)) (w:=114771) t419707_419708 t419708_419709
private theorem t419709_419710 : SumOk 7905950 126487 2811 385 192 75253 := Fast.checkedFast (by decide +kernel)
private theorem t419710_419711 : SumOk 7905950 126487 2811 577 192 (-79556) := Fast.checkedFast (by decide +kernel)
private theorem t419711_419712 : SumOk 7905950 126487 2811 769 192 36695 := Fast.checkedFast (by decide +kernel)
private theorem t419710_419712 : SumOk 7905950 126487 2811 577 384 (-42861) := join (v:=7905950) (i:=126487) (s:=2811) (a:=577) (n:=192) (m:=192) (z:=(-79556)) (w:=36695) t419710_419711 t419711_419712
private theorem t419709_419712 : SumOk 7905950 126487 2811 385 576 32392 := join (v:=7905950) (i:=126487) (s:=2811) (a:=385) (n:=192) (m:=384) (z:=75253) (w:=(-42861)) t419709_419710 t419710_419712
private theorem t419707_419712 : SumOk 7905950 126487 2811 1 960 38379 := join (v:=7905950) (i:=126487) (s:=2811) (a:=1) (n:=384) (m:=576) (z:=5987) (w:=32392) t419707_419709 t419709_419712
public theorem p26 : SumOk 7905950 126487 2811 1 960 38379 := t419707_419712
end ButheNumeric.SparseBlock1092
