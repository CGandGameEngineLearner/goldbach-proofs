module
public import FastNumeric
namespace ButheNumeric.SparseBlock1095
private theorem t420480_420481 : SumOk 7863922 127163 2804 1537 192 (-13860) := Fast.checkedFast (by decide +kernel)
private theorem t420481_420482 : SumOk 7863922 127163 2804 1729 192 2565 := Fast.checkedFast (by decide +kernel)
private theorem t420482_420483 : SumOk 7863922 127163 2804 1921 192 5381 := Fast.checkedFast (by decide +kernel)
private theorem t420481_420483 : SumOk 7863922 127163 2804 1729 384 7946 := join (v:=7863922) (i:=127163) (s:=2804) (a:=1729) (n:=192) (m:=192) (z:=2565) (w:=5381) t420481_420482 t420482_420483
private theorem t420480_420483 : SumOk 7863922 127163 2804 1537 576 (-5914) := join (v:=7863922) (i:=127163) (s:=2804) (a:=1537) (n:=192) (m:=384) (z:=(-13860)) (w:=7946) t420480_420481 t420481_420483
private theorem t420483_420484 : SumOk 7863922 127163 2804 2113 192 (-120) := Fast.checkedFast (by decide +kernel)
private theorem t420484_420485 : SumOk 7863922 127163 2804 2305 192 1269 := Fast.checkedFast (by decide +kernel)
private theorem t420483_420485 : SumOk 7863922 127163 2804 2113 384 1149 := join (v:=7863922) (i:=127163) (s:=2804) (a:=2113) (n:=192) (m:=192) (z:=(-120)) (w:=1269) t420483_420484 t420484_420485
private theorem t420485_420486 : SumOk 7863922 127163 2804 2497 192 818 := Fast.checkedFast (by decide +kernel)
private theorem t420486_420487 : SumOk 7863922 127163 2804 2689 116 (-4064) := Fast.checkedFast (by decide +kernel)
private theorem t420485_420487 : SumOk 7863922 127163 2804 2497 308 (-3246) := join (v:=7863922) (i:=127163) (s:=2804) (a:=2497) (n:=192) (m:=116) (z:=818) (w:=(-4064)) t420485_420486 t420486_420487
private theorem t420483_420487 : SumOk 7863922 127163 2804 2113 692 (-2097) := join (v:=7863922) (i:=127163) (s:=2804) (a:=2113) (n:=384) (m:=308) (z:=1149) (w:=(-3246)) t420483_420485 t420485_420487
private theorem t420480_420487 : SumOk 7863922 127163 2804 1537 1268 (-8011) := join (v:=7863922) (i:=127163) (s:=2804) (a:=1537) (n:=576) (m:=692) (z:=(-5914)) (w:=(-2097)) t420480_420483 t420483_420487
public theorem p0 : SumOk 7863922 127163 2804 1537 1268 (-8011) := t420480_420487
private theorem t420487_420488 : SumOk 7862315 127189 2803 1 192 (-108220) := Fast.checkedFast (by decide +kernel)
private theorem t420488_420489 : SumOk 7862315 127189 2803 193 192 114256 := Fast.checkedFast (by decide +kernel)
private theorem t420489_420490 : SumOk 7862315 127189 2803 385 192 74754 := Fast.checkedFast (by decide +kernel)
private theorem t420488_420490 : SumOk 7862315 127189 2803 193 384 189010 := join (v:=7862315) (i:=127189) (s:=2803) (a:=193) (n:=192) (m:=192) (z:=114256) (w:=74754) t420488_420489 t420489_420490
private theorem t420487_420490 : SumOk 7862315 127189 2803 1 576 80790 := join (v:=7862315) (i:=127189) (s:=2803) (a:=1) (n:=192) (m:=384) (z:=(-108220)) (w:=189010) t420487_420488 t420488_420490
private theorem t420490_420491 : SumOk 7862315 127189 2803 577 192 (-79186) := Fast.checkedFast (by decide +kernel)
private theorem t420491_420492 : SumOk 7862315 127189 2803 769 192 36647 := Fast.checkedFast (by decide +kernel)
private theorem t420490_420492 : SumOk 7862315 127189 2803 577 384 (-42539) := join (v:=7862315) (i:=127189) (s:=2803) (a:=577) (n:=192) (m:=192) (z:=(-79186)) (w:=36647) t420490_420491 t420491_420492
private theorem t420492_420493 : SumOk 7862315 127189 2803 961 192 (-52435) := Fast.checkedFast (by decide +kernel)
private theorem t420493_420494 : SumOk 7862315 127189 2803 1153 192 23065 := Fast.checkedFast (by decide +kernel)
private theorem t420492_420494 : SumOk 7862315 127189 2803 961 384 (-29370) := join (v:=7862315) (i:=127189) (s:=2803) (a:=961) (n:=192) (m:=192) (z:=(-52435)) (w:=23065) t420492_420493 t420493_420494
private theorem t420490_420494 : SumOk 7862315 127189 2803 577 768 (-71909) := join (v:=7862315) (i:=127189) (s:=2803) (a:=577) (n:=384) (m:=384) (z:=(-42539)) (w:=(-29370)) t420490_420492 t420492_420494
private theorem t420487_420494 : SumOk 7862315 127189 2803 1 1344 8881 := join (v:=7862315) (i:=127189) (s:=2803) (a:=1) (n:=576) (m:=768) (z:=80790) (w:=(-71909)) t420487_420490 t420490_420494
private theorem t420494_420495 : SumOk 7862315 127189 2803 1345 192 (-875) := Fast.checkedFast (by decide +kernel)
private theorem t420495_420496 : SumOk 7862315 127189 2803 1537 192 (-13865) := Fast.checkedFast (by decide +kernel)
private theorem t420494_420496 : SumOk 7862315 127189 2803 1345 384 (-14740) := join (v:=7862315) (i:=127189) (s:=2803) (a:=1345) (n:=192) (m:=192) (z:=(-875)) (w:=(-13865)) t420494_420495 t420495_420496
private theorem t420496_420497 : SumOk 7862315 127189 2803 1729 192 2564 := Fast.checkedFast (by decide +kernel)
private theorem t420497_420498 : SumOk 7862315 127189 2803 1921 192 5380 := Fast.checkedFast (by decide +kernel)
private theorem t420496_420498 : SumOk 7862315 127189 2803 1729 384 7944 := join (v:=7862315) (i:=127189) (s:=2803) (a:=1729) (n:=192) (m:=192) (z:=2564) (w:=5380) t420496_420497 t420497_420498
private theorem t420494_420498 : SumOk 7862315 127189 2803 1345 768 (-6796) := join (v:=7862315) (i:=127189) (s:=2803) (a:=1345) (n:=384) (m:=384) (z:=(-14740)) (w:=7944) t420494_420496 t420496_420498
private theorem t420498_420499 : SumOk 7862315 127189 2803 2113 192 (-112) := Fast.checkedFast (by decide +kernel)
private theorem t420499_420500 : SumOk 7862315 127189 2803 2305 192 1279 := Fast.checkedFast (by decide +kernel)
private theorem t420498_420500 : SumOk 7862315 127189 2803 2113 384 1167 := join (v:=7862315) (i:=127189) (s:=2803) (a:=2113) (n:=192) (m:=192) (z:=(-112)) (w:=1279) t420498_420499 t420499_420500
private theorem t420500_420501 : SumOk 7862315 127189 2803 2497 192 803 := Fast.checkedFast (by decide +kernel)
private theorem t420501_420502 : SumOk 7862315 127189 2803 2689 115 (-4054) := Fast.checkedFast (by decide +kernel)
private theorem t420500_420502 : SumOk 7862315 127189 2803 2497 307 (-3251) := join (v:=7862315) (i:=127189) (s:=2803) (a:=2497) (n:=192) (m:=115) (z:=803) (w:=(-4054)) t420500_420501 t420501_420502
private theorem t420498_420502 : SumOk 7862315 127189 2803 2113 691 (-2084) := join (v:=7862315) (i:=127189) (s:=2803) (a:=2113) (n:=384) (m:=307) (z:=1167) (w:=(-3251)) t420498_420500 t420500_420502
private theorem t420494_420502 : SumOk 7862315 127189 2803 1345 1459 (-8880) := join (v:=7862315) (i:=127189) (s:=2803) (a:=1345) (n:=768) (m:=691) (z:=(-6796)) (w:=(-2084)) t420494_420498 t420498_420502
private theorem t420487_420502 : SumOk 7862315 127189 2803 1 2803 1 := join (v:=7862315) (i:=127189) (s:=2803) (a:=1) (n:=1344) (m:=1459) (z:=8881) (w:=(-8880)) t420487_420494 t420494_420502
public theorem p1 : SumOk 7862315 127189 2803 1 2803 1 := t420487_420502
private theorem t420502_420503 : SumOk 7861202 127207 2803 1 192 (-108214) := Fast.checkedFast (by decide +kernel)
private theorem t420503_420504 : SumOk 7861202 127207 2803 193 192 114242 := Fast.checkedFast (by decide +kernel)
private theorem t420504_420505 : SumOk 7861202 127207 2803 385 192 74745 := Fast.checkedFast (by decide +kernel)
private theorem t420503_420505 : SumOk 7861202 127207 2803 193 384 188987 := join (v:=7861202) (i:=127207) (s:=2803) (a:=193) (n:=192) (m:=192) (z:=114242) (w:=74745) t420503_420504 t420504_420505
private theorem t420502_420505 : SumOk 7861202 127207 2803 1 576 80773 := join (v:=7861202) (i:=127207) (s:=2803) (a:=1) (n:=192) (m:=384) (z:=(-108214)) (w:=188987) t420502_420503 t420503_420505
private theorem t420505_420506 : SumOk 7861202 127207 2803 577 192 (-79165) := Fast.checkedFast (by decide +kernel)
private theorem t420506_420507 : SumOk 7861202 127207 2803 769 192 36652 := Fast.checkedFast (by decide +kernel)
private theorem t420505_420507 : SumOk 7861202 127207 2803 577 384 (-42513) := join (v:=7861202) (i:=127207) (s:=2803) (a:=577) (n:=192) (m:=192) (z:=(-79165)) (w:=36652) t420505_420506 t420506_420507
private theorem t420507_420508 : SumOk 7861202 127207 2803 961 192 (-52429) := Fast.checkedFast (by decide +kernel)
private theorem t420508_420509 : SumOk 7861202 127207 2803 1153 192 23065 := Fast.checkedFast (by decide +kernel)
private theorem t420507_420509 : SumOk 7861202 127207 2803 961 384 (-29364) := join (v:=7861202) (i:=127207) (s:=2803) (a:=961) (n:=192) (m:=192) (z:=(-52429)) (w:=23065) t420507_420508 t420508_420509
private theorem t420505_420509 : SumOk 7861202 127207 2803 577 768 (-71877) := join (v:=7861202) (i:=127207) (s:=2803) (a:=577) (n:=384) (m:=384) (z:=(-42513)) (w:=(-29364)) t420505_420507 t420507_420509
private theorem t420502_420509 : SumOk 7861202 127207 2803 1 1344 8896 := join (v:=7861202) (i:=127207) (s:=2803) (a:=1) (n:=576) (m:=768) (z:=80773) (w:=(-71877)) t420502_420505 t420505_420509
private theorem t420509_420510 : SumOk 7861202 127207 2803 1345 192 (-868) := Fast.checkedFast (by decide +kernel)
private theorem t420510_420511 : SumOk 7861202 127207 2803 1537 192 (-13874) := Fast.checkedFast (by decide +kernel)
private theorem t420509_420511 : SumOk 7861202 127207 2803 1345 384 (-14742) := join (v:=7861202) (i:=127207) (s:=2803) (a:=1345) (n:=192) (m:=192) (z:=(-868)) (w:=(-13874)) t420509_420510 t420510_420511
private theorem t420511_420512 : SumOk 7861202 127207 2803 1729 192 2567 := Fast.checkedFast (by decide +kernel)
private theorem t420512_420513 : SumOk 7861202 127207 2803 1921 192 5375 := Fast.checkedFast (by decide +kernel)
private theorem t420511_420513 : SumOk 7861202 127207 2803 1729 384 7942 := join (v:=7861202) (i:=127207) (s:=2803) (a:=1729) (n:=192) (m:=192) (z:=2567) (w:=5375) t420511_420512 t420512_420513
private theorem t420509_420513 : SumOk 7861202 127207 2803 1345 768 (-6800) := join (v:=7861202) (i:=127207) (s:=2803) (a:=1345) (n:=384) (m:=384) (z:=(-14742)) (w:=7942) t420509_420511 t420511_420513
private theorem t420513_420514 : SumOk 7861202 127207 2803 2113 192 (-103) := Fast.checkedFast (by decide +kernel)
private theorem t420514_420515 : SumOk 7861202 127207 2803 2305 192 1258 := Fast.checkedFast (by decide +kernel)
private theorem t420513_420515 : SumOk 7861202 127207 2803 2113 384 1155 := join (v:=7861202) (i:=127207) (s:=2803) (a:=2113) (n:=192) (m:=192) (z:=(-103)) (w:=1258) t420513_420514 t420514_420515
private theorem t420515_420516 : SumOk 7861202 127207 2803 2497 192 796 := Fast.checkedFast (by decide +kernel)
private theorem t420516_420517 : SumOk 7861202 127207 2803 2689 115 (-4046) := Fast.checkedFast (by decide +kernel)
private theorem t420515_420517 : SumOk 7861202 127207 2803 2497 307 (-3250) := join (v:=7861202) (i:=127207) (s:=2803) (a:=2497) (n:=192) (m:=115) (z:=796) (w:=(-4046)) t420515_420516 t420516_420517
private theorem t420513_420517 : SumOk 7861202 127207 2803 2113 691 (-2095) := join (v:=7861202) (i:=127207) (s:=2803) (a:=2113) (n:=384) (m:=307) (z:=1155) (w:=(-3250)) t420513_420515 t420515_420517
private theorem t420509_420517 : SumOk 7861202 127207 2803 1345 1459 (-8895) := join (v:=7861202) (i:=127207) (s:=2803) (a:=1345) (n:=768) (m:=691) (z:=(-6800)) (w:=(-2095)) t420509_420513 t420513_420517
private theorem t420502_420517 : SumOk 7861202 127207 2803 1 2803 1 := join (v:=7861202) (i:=127207) (s:=2803) (a:=1) (n:=1344) (m:=1459) (z:=8896) (w:=(-8895)) t420502_420509 t420509_420517
public theorem p2 : SumOk 7861202 127207 2803 1 2803 1 := t420502_420517
private theorem t420517_420518 : SumOk 7860584 127217 2803 1 192 (-108215) := Fast.checkedFast (by decide +kernel)
private theorem t420518_420519 : SumOk 7860584 127217 2803 193 192 114286 := Fast.checkedFast (by decide +kernel)
private theorem t420519_420520 : SumOk 7860584 127217 2803 385 192 74733 := Fast.checkedFast (by decide +kernel)
private theorem t420518_420520 : SumOk 7860584 127217 2803 193 384 189019 := join (v:=7860584) (i:=127217) (s:=2803) (a:=193) (n:=192) (m:=192) (z:=114286) (w:=74733) t420518_420519 t420519_420520
private theorem t420517_420520 : SumOk 7860584 127217 2803 1 576 80804 := join (v:=7860584) (i:=127217) (s:=2803) (a:=1) (n:=192) (m:=384) (z:=(-108215)) (w:=189019) t420517_420518 t420518_420520
private theorem t420520_420521 : SumOk 7860584 127217 2803 577 192 (-79170) := Fast.checkedFast (by decide +kernel)
private theorem t420521_420522 : SumOk 7860584 127217 2803 769 192 36644 := Fast.checkedFast (by decide +kernel)
private theorem t420520_420522 : SumOk 7860584 127217 2803 577 384 (-42526) := join (v:=7860584) (i:=127217) (s:=2803) (a:=577) (n:=192) (m:=192) (z:=(-79170)) (w:=36644) t420520_420521 t420521_420522
private theorem t420522_420523 : SumOk 7860584 127217 2803 961 192 (-52439) := Fast.checkedFast (by decide +kernel)
private theorem t420523_420524 : SumOk 7860584 127217 2803 1153 192 23073 := Fast.checkedFast (by decide +kernel)
private theorem t420522_420524 : SumOk 7860584 127217 2803 961 384 (-29366) := join (v:=7860584) (i:=127217) (s:=2803) (a:=961) (n:=192) (m:=192) (z:=(-52439)) (w:=23073) t420522_420523 t420523_420524
private theorem t420520_420524 : SumOk 7860584 127217 2803 577 768 (-71892) := join (v:=7860584) (i:=127217) (s:=2803) (a:=577) (n:=384) (m:=384) (z:=(-42526)) (w:=(-29366)) t420520_420522 t420522_420524
private theorem t420517_420524 : SumOk 7860584 127217 2803 1 1344 8912 := join (v:=7860584) (i:=127217) (s:=2803) (a:=1) (n:=576) (m:=768) (z:=80804) (w:=(-71892)) t420517_420520 t420520_420524
private theorem t420524_420525 : SumOk 7860584 127217 2803 1345 192 (-882) := Fast.checkedFast (by decide +kernel)
private theorem t420525_420526 : SumOk 7860584 127217 2803 1537 192 (-13867) := Fast.checkedFast (by decide +kernel)
private theorem t420524_420526 : SumOk 7860584 127217 2803 1345 384 (-14749) := join (v:=7860584) (i:=127217) (s:=2803) (a:=1345) (n:=192) (m:=192) (z:=(-882)) (w:=(-13867)) t420524_420525 t420525_420526
private theorem t420526_420527 : SumOk 7860584 127217 2803 1729 192 2564 := Fast.checkedFast (by decide +kernel)
private theorem t420527_420528 : SumOk 7860584 127217 2803 1921 192 5380 := Fast.checkedFast (by decide +kernel)
private theorem t420526_420528 : SumOk 7860584 127217 2803 1729 384 7944 := join (v:=7860584) (i:=127217) (s:=2803) (a:=1729) (n:=192) (m:=192) (z:=2564) (w:=5380) t420526_420527 t420527_420528
private theorem t420524_420528 : SumOk 7860584 127217 2803 1345 768 (-6805) := join (v:=7860584) (i:=127217) (s:=2803) (a:=1345) (n:=384) (m:=384) (z:=(-14749)) (w:=7944) t420524_420526 t420526_420528
private theorem t420528_420529 : SumOk 7860584 127217 2803 2113 192 (-102) := Fast.checkedFast (by decide +kernel)
private theorem t420529_420530 : SumOk 7860584 127217 2803 2305 192 1256 := Fast.checkedFast (by decide +kernel)
private theorem t420528_420530 : SumOk 7860584 127217 2803 2113 384 1154 := join (v:=7860584) (i:=127217) (s:=2803) (a:=2113) (n:=192) (m:=192) (z:=(-102)) (w:=1256) t420528_420529 t420529_420530
private theorem t420530_420531 : SumOk 7860584 127217 2803 2497 192 785 := Fast.checkedFast (by decide +kernel)
private theorem t420531_420532 : SumOk 7860584 127217 2803 2689 115 (-4045) := Fast.checkedFast (by decide +kernel)
private theorem t420530_420532 : SumOk 7860584 127217 2803 2497 307 (-3260) := join (v:=7860584) (i:=127217) (s:=2803) (a:=2497) (n:=192) (m:=115) (z:=785) (w:=(-4045)) t420530_420531 t420531_420532
private theorem t420528_420532 : SumOk 7860584 127217 2803 2113 691 (-2106) := join (v:=7860584) (i:=127217) (s:=2803) (a:=2113) (n:=384) (m:=307) (z:=1154) (w:=(-3260)) t420528_420530 t420530_420532
private theorem t420524_420532 : SumOk 7860584 127217 2803 1345 1459 (-8911) := join (v:=7860584) (i:=127217) (s:=2803) (a:=1345) (n:=768) (m:=691) (z:=(-6805)) (w:=(-2106)) t420524_420528 t420528_420532
private theorem t420517_420532 : SumOk 7860584 127217 2803 1 2803 1 := join (v:=7860584) (i:=127217) (s:=2803) (a:=1) (n:=1344) (m:=1459) (z:=8912) (w:=(-8911)) t420517_420524 t420524_420532
public theorem p3 : SumOk 7860584 127217 2803 1 2803 1 := t420517_420532
private theorem t420532_420533 : SumOk 7860461 127219 2803 1 192 (-108216) := Fast.checkedFast (by decide +kernel)
private theorem t420533_420534 : SumOk 7860461 127219 2803 193 192 114277 := Fast.checkedFast (by decide +kernel)
private theorem t420534_420535 : SumOk 7860461 127219 2803 385 192 74735 := Fast.checkedFast (by decide +kernel)
private theorem t420533_420535 : SumOk 7860461 127219 2803 193 384 189012 := join (v:=7860461) (i:=127219) (s:=2803) (a:=193) (n:=192) (m:=192) (z:=114277) (w:=74735) t420533_420534 t420534_420535
private theorem t420532_420535 : SumOk 7860461 127219 2803 1 576 80796 := join (v:=7860461) (i:=127219) (s:=2803) (a:=1) (n:=192) (m:=384) (z:=(-108216)) (w:=189012) t420532_420533 t420533_420535
private theorem t420535_420536 : SumOk 7860461 127219 2803 577 192 (-79163) := Fast.checkedFast (by decide +kernel)
private theorem t420536_420537 : SumOk 7860461 127219 2803 769 192 36643 := Fast.checkedFast (by decide +kernel)
private theorem t420535_420537 : SumOk 7860461 127219 2803 577 384 (-42520) := join (v:=7860461) (i:=127219) (s:=2803) (a:=577) (n:=192) (m:=192) (z:=(-79163)) (w:=36643) t420535_420536 t420536_420537
private theorem t420537_420538 : SumOk 7860461 127219 2803 961 192 (-52437) := Fast.checkedFast (by decide +kernel)
private theorem t420538_420539 : SumOk 7860461 127219 2803 1153 192 23066 := Fast.checkedFast (by decide +kernel)
private theorem t420537_420539 : SumOk 7860461 127219 2803 961 384 (-29371) := join (v:=7860461) (i:=127219) (s:=2803) (a:=961) (n:=192) (m:=192) (z:=(-52437)) (w:=23066) t420537_420538 t420538_420539
private theorem t420535_420539 : SumOk 7860461 127219 2803 577 768 (-71891) := join (v:=7860461) (i:=127219) (s:=2803) (a:=577) (n:=384) (m:=384) (z:=(-42520)) (w:=(-29371)) t420535_420537 t420537_420539
private theorem t420532_420539 : SumOk 7860461 127219 2803 1 1344 8905 := join (v:=7860461) (i:=127219) (s:=2803) (a:=1) (n:=576) (m:=768) (z:=80796) (w:=(-71891)) t420532_420535 t420535_420539
private theorem t420539_420540 : SumOk 7860461 127219 2803 1345 192 (-883) := Fast.checkedFast (by decide +kernel)
private theorem t420540_420541 : SumOk 7860461 127219 2803 1537 192 (-13865) := Fast.checkedFast (by decide +kernel)
private theorem t420539_420541 : SumOk 7860461 127219 2803 1345 384 (-14748) := join (v:=7860461) (i:=127219) (s:=2803) (a:=1345) (n:=192) (m:=192) (z:=(-883)) (w:=(-13865)) t420539_420540 t420540_420541
private theorem t420541_420542 : SumOk 7860461 127219 2803 1729 192 2563 := Fast.checkedFast (by decide +kernel)
private theorem t420542_420543 : SumOk 7860461 127219 2803 1921 192 5382 := Fast.checkedFast (by decide +kernel)
private theorem t420541_420543 : SumOk 7860461 127219 2803 1729 384 7945 := join (v:=7860461) (i:=127219) (s:=2803) (a:=1729) (n:=192) (m:=192) (z:=2563) (w:=5382) t420541_420542 t420542_420543
private theorem t420539_420543 : SumOk 7860461 127219 2803 1345 768 (-6803) := join (v:=7860461) (i:=127219) (s:=2803) (a:=1345) (n:=384) (m:=384) (z:=(-14748)) (w:=7945) t420539_420541 t420541_420543
private theorem t420543_420544 : SumOk 7860461 127219 2803 2113 192 (-95) := Fast.checkedFast (by decide +kernel)
private theorem t420544_420545 : SumOk 7860461 127219 2803 2305 192 1257 := Fast.checkedFast (by decide +kernel)
private theorem t420543_420545 : SumOk 7860461 127219 2803 2113 384 1162 := join (v:=7860461) (i:=127219) (s:=2803) (a:=2113) (n:=192) (m:=192) (z:=(-95)) (w:=1257) t420543_420544 t420544_420545
private theorem t420545_420546 : SumOk 7860461 127219 2803 2497 192 782 := Fast.checkedFast (by decide +kernel)
private theorem t420546_420547 : SumOk 7860461 127219 2803 2689 115 (-4045) := Fast.checkedFast (by decide +kernel)
private theorem t420545_420547 : SumOk 7860461 127219 2803 2497 307 (-3263) := join (v:=7860461) (i:=127219) (s:=2803) (a:=2497) (n:=192) (m:=115) (z:=782) (w:=(-4045)) t420545_420546 t420546_420547
private theorem t420543_420547 : SumOk 7860461 127219 2803 2113 691 (-2101) := join (v:=7860461) (i:=127219) (s:=2803) (a:=2113) (n:=384) (m:=307) (z:=1162) (w:=(-3263)) t420543_420545 t420545_420547
private theorem t420539_420547 : SumOk 7860461 127219 2803 1345 1459 (-8904) := join (v:=7860461) (i:=127219) (s:=2803) (a:=1345) (n:=768) (m:=691) (z:=(-6803)) (w:=(-2101)) t420539_420543 t420543_420547
private theorem t420532_420547 : SumOk 7860461 127219 2803 1 2803 1 := join (v:=7860461) (i:=127219) (s:=2803) (a:=1) (n:=1344) (m:=1459) (z:=8905) (w:=(-8904)) t420532_420539 t420539_420547
public theorem p4 : SumOk 7860461 127219 2803 1 2803 1 := t420532_420547
private theorem t420547_420548 : SumOk 7859102 127241 2803 1 192 (-108186) := Fast.checkedFast (by decide +kernel)
private theorem t420548_420549 : SumOk 7859102 127241 2803 193 192 114230 := Fast.checkedFast (by decide +kernel)
private theorem t420549_420550 : SumOk 7859102 127241 2803 385 192 74703 := Fast.checkedFast (by decide +kernel)
private theorem t420548_420550 : SumOk 7859102 127241 2803 193 384 188933 := join (v:=7859102) (i:=127241) (s:=2803) (a:=193) (n:=192) (m:=192) (z:=114230) (w:=74703) t420548_420549 t420549_420550
private theorem t420547_420550 : SumOk 7859102 127241 2803 1 576 80747 := join (v:=7859102) (i:=127241) (s:=2803) (a:=1) (n:=192) (m:=384) (z:=(-108186)) (w:=188933) t420547_420548 t420548_420550
private theorem t420550_420551 : SumOk 7859102 127241 2803 577 192 (-79122) := Fast.checkedFast (by decide +kernel)
private theorem t420551_420552 : SumOk 7859102 127241 2803 769 192 36641 := Fast.checkedFast (by decide +kernel)
private theorem t420550_420552 : SumOk 7859102 127241 2803 577 384 (-42481) := join (v:=7859102) (i:=127241) (s:=2803) (a:=577) (n:=192) (m:=192) (z:=(-79122)) (w:=36641) t420550_420551 t420551_420552
private theorem t420552_420553 : SumOk 7859102 127241 2803 961 192 (-52427) := Fast.checkedFast (by decide +kernel)
private theorem t420553_420554 : SumOk 7859102 127241 2803 1153 192 23039 := Fast.checkedFast (by decide +kernel)
private theorem t420552_420554 : SumOk 7859102 127241 2803 961 384 (-29388) := join (v:=7859102) (i:=127241) (s:=2803) (a:=961) (n:=192) (m:=192) (z:=(-52427)) (w:=23039) t420552_420553 t420553_420554
private theorem t420550_420554 : SumOk 7859102 127241 2803 577 768 (-71869) := join (v:=7859102) (i:=127241) (s:=2803) (a:=577) (n:=384) (m:=384) (z:=(-42481)) (w:=(-29388)) t420550_420552 t420552_420554
private theorem t420547_420554 : SumOk 7859102 127241 2803 1 1344 8878 := join (v:=7859102) (i:=127241) (s:=2803) (a:=1) (n:=576) (m:=768) (z:=80747) (w:=(-71869)) t420547_420550 t420550_420554
private theorem t420554_420555 : SumOk 7859102 127241 2803 1345 192 (-860) := Fast.checkedFast (by decide +kernel)
private theorem t420555_420556 : SumOk 7859102 127241 2803 1537 192 (-13857) := Fast.checkedFast (by decide +kernel)
private theorem t420554_420556 : SumOk 7859102 127241 2803 1345 384 (-14717) := join (v:=7859102) (i:=127241) (s:=2803) (a:=1345) (n:=192) (m:=192) (z:=(-860)) (w:=(-13857)) t420554_420555 t420555_420556
private theorem t420556_420557 : SumOk 7859102 127241 2803 1729 192 2539 := Fast.checkedFast (by decide +kernel)
private theorem t420557_420558 : SumOk 7859102 127241 2803 1921 192 5384 := Fast.checkedFast (by decide +kernel)
private theorem t420556_420558 : SumOk 7859102 127241 2803 1729 384 7923 := join (v:=7859102) (i:=127241) (s:=2803) (a:=1729) (n:=192) (m:=192) (z:=2539) (w:=5384) t420556_420557 t420557_420558
private theorem t420554_420558 : SumOk 7859102 127241 2803 1345 768 (-6794) := join (v:=7859102) (i:=127241) (s:=2803) (a:=1345) (n:=384) (m:=384) (z:=(-14717)) (w:=7923) t420554_420556 t420556_420558
private theorem t420558_420559 : SumOk 7859102 127241 2803 2113 192 (-88) := Fast.checkedFast (by decide +kernel)
private theorem t420559_420560 : SumOk 7859102 127241 2803 2305 192 1269 := Fast.checkedFast (by decide +kernel)
private theorem t420558_420560 : SumOk 7859102 127241 2803 2113 384 1181 := join (v:=7859102) (i:=127241) (s:=2803) (a:=2113) (n:=192) (m:=192) (z:=(-88)) (w:=1269) t420558_420559 t420559_420560
private theorem t420560_420561 : SumOk 7859102 127241 2803 2497 192 767 := Fast.checkedFast (by decide +kernel)
private theorem t420561_420562 : SumOk 7859102 127241 2803 2689 115 (-4031) := Fast.checkedFast (by decide +kernel)
private theorem t420560_420562 : SumOk 7859102 127241 2803 2497 307 (-3264) := join (v:=7859102) (i:=127241) (s:=2803) (a:=2497) (n:=192) (m:=115) (z:=767) (w:=(-4031)) t420560_420561 t420561_420562
private theorem t420558_420562 : SumOk 7859102 127241 2803 2113 691 (-2083) := join (v:=7859102) (i:=127241) (s:=2803) (a:=2113) (n:=384) (m:=307) (z:=1181) (w:=(-3264)) t420558_420560 t420560_420562
private theorem t420554_420562 : SumOk 7859102 127241 2803 1345 1459 (-8877) := join (v:=7859102) (i:=127241) (s:=2803) (a:=1345) (n:=768) (m:=691) (z:=(-6794)) (w:=(-2083)) t420554_420558 t420558_420562
private theorem t420547_420562 : SumOk 7859102 127241 2803 1 2803 1 := join (v:=7859102) (i:=127241) (s:=2803) (a:=1) (n:=1344) (m:=1459) (z:=8878) (w:=(-8877)) t420547_420554 t420554_420562
public theorem p5 : SumOk 7859102 127241 2803 1 2803 1 := t420547_420562
private theorem t420562_420563 : SumOk 7858731 127247 2803 1 192 (-108161) := Fast.checkedFast (by decide +kernel)
private theorem t420563_420564 : SumOk 7858731 127247 2803 193 192 114217 := Fast.checkedFast (by decide +kernel)
private theorem t420564_420565 : SumOk 7858731 127247 2803 385 192 74684 := Fast.checkedFast (by decide +kernel)
private theorem t420563_420565 : SumOk 7858731 127247 2803 193 384 188901 := join (v:=7858731) (i:=127247) (s:=2803) (a:=193) (n:=192) (m:=192) (z:=114217) (w:=74684) t420563_420564 t420564_420565
private theorem t420562_420565 : SumOk 7858731 127247 2803 1 576 80740 := join (v:=7858731) (i:=127247) (s:=2803) (a:=1) (n:=192) (m:=384) (z:=(-108161)) (w:=188901) t420562_420563 t420563_420565
private theorem t420565_420566 : SumOk 7858731 127247 2803 577 192 (-79126) := Fast.checkedFast (by decide +kernel)
private theorem t420566_420567 : SumOk 7858731 127247 2803 769 192 36642 := Fast.checkedFast (by decide +kernel)
private theorem t420565_420567 : SumOk 7858731 127247 2803 577 384 (-42484) := join (v:=7858731) (i:=127247) (s:=2803) (a:=577) (n:=192) (m:=192) (z:=(-79126)) (w:=36642) t420565_420566 t420566_420567
private theorem t420567_420568 : SumOk 7858731 127247 2803 961 192 (-52424) := Fast.checkedFast (by decide +kernel)
private theorem t420568_420569 : SumOk 7858731 127247 2803 1153 192 23032 := Fast.checkedFast (by decide +kernel)
private theorem t420567_420569 : SumOk 7858731 127247 2803 961 384 (-29392) := join (v:=7858731) (i:=127247) (s:=2803) (a:=961) (n:=192) (m:=192) (z:=(-52424)) (w:=23032) t420567_420568 t420568_420569
private theorem t420565_420569 : SumOk 7858731 127247 2803 577 768 (-71876) := join (v:=7858731) (i:=127247) (s:=2803) (a:=577) (n:=384) (m:=384) (z:=(-42484)) (w:=(-29392)) t420565_420567 t420567_420569
private theorem t420562_420569 : SumOk 7858731 127247 2803 1 1344 8864 := join (v:=7858731) (i:=127247) (s:=2803) (a:=1) (n:=576) (m:=768) (z:=80740) (w:=(-71876)) t420562_420565 t420565_420569
private theorem t420569_420570 : SumOk 7858731 127247 2803 1345 192 (-858) := Fast.checkedFast (by decide +kernel)
private theorem t420570_420571 : SumOk 7858731 127247 2803 1537 192 (-13854) := Fast.checkedFast (by decide +kernel)
private theorem t420569_420571 : SumOk 7858731 127247 2803 1345 384 (-14712) := join (v:=7858731) (i:=127247) (s:=2803) (a:=1345) (n:=192) (m:=192) (z:=(-858)) (w:=(-13854)) t420569_420570 t420570_420571
private theorem t420571_420572 : SumOk 7858731 127247 2803 1729 192 2543 := Fast.checkedFast (by decide +kernel)
private theorem t420572_420573 : SumOk 7858731 127247 2803 1921 192 5384 := Fast.checkedFast (by decide +kernel)
private theorem t420571_420573 : SumOk 7858731 127247 2803 1729 384 7927 := join (v:=7858731) (i:=127247) (s:=2803) (a:=1729) (n:=192) (m:=192) (z:=2543) (w:=5384) t420571_420572 t420572_420573
private theorem t420569_420573 : SumOk 7858731 127247 2803 1345 768 (-6785) := join (v:=7858731) (i:=127247) (s:=2803) (a:=1345) (n:=384) (m:=384) (z:=(-14712)) (w:=7927) t420569_420571 t420571_420573
private theorem t420573_420574 : SumOk 7858731 127247 2803 2113 192 (-94) := Fast.checkedFast (by decide +kernel)
private theorem t420574_420575 : SumOk 7858731 127247 2803 2305 192 1266 := Fast.checkedFast (by decide +kernel)
private theorem t420573_420575 : SumOk 7858731 127247 2803 2113 384 1172 := join (v:=7858731) (i:=127247) (s:=2803) (a:=2113) (n:=192) (m:=192) (z:=(-94)) (w:=1266) t420573_420574 t420574_420575
private theorem t420575_420576 : SumOk 7858731 127247 2803 2497 192 777 := Fast.checkedFast (by decide +kernel)
private theorem t420576_420577 : SumOk 7858731 127247 2803 2689 115 (-4027) := Fast.checkedFast (by decide +kernel)
private theorem t420575_420577 : SumOk 7858731 127247 2803 2497 307 (-3250) := join (v:=7858731) (i:=127247) (s:=2803) (a:=2497) (n:=192) (m:=115) (z:=777) (w:=(-4027)) t420575_420576 t420576_420577
private theorem t420573_420577 : SumOk 7858731 127247 2803 2113 691 (-2078) := join (v:=7858731) (i:=127247) (s:=2803) (a:=2113) (n:=384) (m:=307) (z:=1172) (w:=(-3250)) t420573_420575 t420575_420577
private theorem t420569_420577 : SumOk 7858731 127247 2803 1345 1459 (-8863) := join (v:=7858731) (i:=127247) (s:=2803) (a:=1345) (n:=768) (m:=691) (z:=(-6785)) (w:=(-2078)) t420569_420573 t420573_420577
private theorem t420562_420577 : SumOk 7858731 127247 2803 1 2803 1 := join (v:=7858731) (i:=127247) (s:=2803) (a:=1) (n:=1344) (m:=1459) (z:=8864) (w:=(-8863)) t420562_420569 t420569_420577
public theorem p6 : SumOk 7858731 127247 2803 1 2803 1 := t420562_420577
private theorem t420577_420578 : SumOk 7858607 127249 2803 1 192 (-108165) := Fast.checkedFast (by decide +kernel)
private theorem t420578_420579 : SumOk 7858607 127249 2803 193 192 114200 := Fast.checkedFast (by decide +kernel)
private theorem t420579_420580 : SumOk 7858607 127249 2803 385 192 74689 := Fast.checkedFast (by decide +kernel)
private theorem t420578_420580 : SumOk 7858607 127249 2803 193 384 188889 := join (v:=7858607) (i:=127249) (s:=2803) (a:=193) (n:=192) (m:=192) (z:=114200) (w:=74689) t420578_420579 t420579_420580
private theorem t420577_420580 : SumOk 7858607 127249 2803 1 576 80724 := join (v:=7858607) (i:=127249) (s:=2803) (a:=1) (n:=192) (m:=384) (z:=(-108165)) (w:=188889) t420577_420578 t420578_420580
private theorem t420580_420581 : SumOk 7858607 127249 2803 577 192 (-79114) := Fast.checkedFast (by decide +kernel)
private theorem t420581_420582 : SumOk 7858607 127249 2803 769 192 36652 := Fast.checkedFast (by decide +kernel)
private theorem t420580_420582 : SumOk 7858607 127249 2803 577 384 (-42462) := join (v:=7858607) (i:=127249) (s:=2803) (a:=577) (n:=192) (m:=192) (z:=(-79114)) (w:=36652) t420580_420581 t420581_420582
private theorem t420582_420583 : SumOk 7858607 127249 2803 961 192 (-52416) := Fast.checkedFast (by decide +kernel)
private theorem t420583_420584 : SumOk 7858607 127249 2803 1153 192 23038 := Fast.checkedFast (by decide +kernel)
private theorem t420582_420584 : SumOk 7858607 127249 2803 961 384 (-29378) := join (v:=7858607) (i:=127249) (s:=2803) (a:=961) (n:=192) (m:=192) (z:=(-52416)) (w:=23038) t420582_420583 t420583_420584
private theorem t420580_420584 : SumOk 7858607 127249 2803 577 768 (-71840) := join (v:=7858607) (i:=127249) (s:=2803) (a:=577) (n:=384) (m:=384) (z:=(-42462)) (w:=(-29378)) t420580_420582 t420582_420584
private theorem t420577_420584 : SumOk 7858607 127249 2803 1 1344 8884 := join (v:=7858607) (i:=127249) (s:=2803) (a:=1) (n:=576) (m:=768) (z:=80724) (w:=(-71840)) t420577_420580 t420580_420584
private theorem t420584_420585 : SumOk 7858607 127249 2803 1345 192 (-856) := Fast.checkedFast (by decide +kernel)
private theorem t420585_420586 : SumOk 7858607 127249 2803 1537 192 (-13860) := Fast.checkedFast (by decide +kernel)
private theorem t420584_420586 : SumOk 7858607 127249 2803 1345 384 (-14716) := join (v:=7858607) (i:=127249) (s:=2803) (a:=1345) (n:=192) (m:=192) (z:=(-856)) (w:=(-13860)) t420584_420585 t420585_420586
private theorem t420586_420587 : SumOk 7858607 127249 2803 1729 192 2541 := Fast.checkedFast (by decide +kernel)
private theorem t420587_420588 : SumOk 7858607 127249 2803 1921 192 5382 := Fast.checkedFast (by decide +kernel)
private theorem t420586_420588 : SumOk 7858607 127249 2803 1729 384 7923 := join (v:=7858607) (i:=127249) (s:=2803) (a:=1729) (n:=192) (m:=192) (z:=2541) (w:=5382) t420586_420587 t420587_420588
private theorem t420584_420588 : SumOk 7858607 127249 2803 1345 768 (-6793) := join (v:=7858607) (i:=127249) (s:=2803) (a:=1345) (n:=384) (m:=384) (z:=(-14716)) (w:=7923) t420584_420586 t420586_420588
private theorem t420588_420589 : SumOk 7858607 127249 2803 2113 192 (-93) := Fast.checkedFast (by decide +kernel)
private theorem t420589_420590 : SumOk 7858607 127249 2803 2305 192 1260 := Fast.checkedFast (by decide +kernel)
private theorem t420588_420590 : SumOk 7858607 127249 2803 2113 384 1167 := join (v:=7858607) (i:=127249) (s:=2803) (a:=2113) (n:=192) (m:=192) (z:=(-93)) (w:=1260) t420588_420589 t420589_420590
private theorem t420590_420591 : SumOk 7858607 127249 2803 2497 192 771 := Fast.checkedFast (by decide +kernel)
private theorem t420591_420592 : SumOk 7858607 127249 2803 2689 115 (-4028) := Fast.checkedFast (by decide +kernel)
private theorem t420590_420592 : SumOk 7858607 127249 2803 2497 307 (-3257) := join (v:=7858607) (i:=127249) (s:=2803) (a:=2497) (n:=192) (m:=115) (z:=771) (w:=(-4028)) t420590_420591 t420591_420592
private theorem t420588_420592 : SumOk 7858607 127249 2803 2113 691 (-2090) := join (v:=7858607) (i:=127249) (s:=2803) (a:=2113) (n:=384) (m:=307) (z:=1167) (w:=(-3257)) t420588_420590 t420590_420592
private theorem t420584_420592 : SumOk 7858607 127249 2803 1345 1459 (-8883) := join (v:=7858607) (i:=127249) (s:=2803) (a:=1345) (n:=768) (m:=691) (z:=(-6793)) (w:=(-2090)) t420584_420588 t420588_420592
private theorem t420577_420592 : SumOk 7858607 127249 2803 1 2803 1 := join (v:=7858607) (i:=127249) (s:=2803) (a:=1) (n:=1344) (m:=1459) (z:=8884) (w:=(-8883)) t420577_420584 t420584_420592
public theorem p7 : SumOk 7858607 127249 2803 1 2803 1 := t420577_420592
private theorem t420592_420593 : SumOk 7857866 127261 2803 1 192 (-108165) := Fast.checkedFast (by decide +kernel)
private theorem t420593_420594 : SumOk 7857866 127261 2803 193 192 114203 := Fast.checkedFast (by decide +kernel)
private theorem t420594_420595 : SumOk 7857866 127261 2803 385 192 74682 := Fast.checkedFast (by decide +kernel)
private theorem t420593_420595 : SumOk 7857866 127261 2803 193 384 188885 := join (v:=7857866) (i:=127261) (s:=2803) (a:=193) (n:=192) (m:=192) (z:=114203) (w:=74682) t420593_420594 t420594_420595
private theorem t420592_420595 : SumOk 7857866 127261 2803 1 576 80720 := join (v:=7857866) (i:=127261) (s:=2803) (a:=1) (n:=192) (m:=384) (z:=(-108165)) (w:=188885) t420592_420593 t420593_420595
private theorem t420595_420596 : SumOk 7857866 127261 2803 577 192 (-79119) := Fast.checkedFast (by decide +kernel)
private theorem t420596_420597 : SumOk 7857866 127261 2803 769 192 36651 := Fast.checkedFast (by decide +kernel)
private theorem t420595_420597 : SumOk 7857866 127261 2803 577 384 (-42468) := join (v:=7857866) (i:=127261) (s:=2803) (a:=577) (n:=192) (m:=192) (z:=(-79119)) (w:=36651) t420595_420596 t420596_420597
private theorem t420597_420598 : SumOk 7857866 127261 2803 961 192 (-52409) := Fast.checkedFast (by decide +kernel)
private theorem t420598_420599 : SumOk 7857866 127261 2803 1153 192 23035 := Fast.checkedFast (by decide +kernel)
private theorem t420597_420599 : SumOk 7857866 127261 2803 961 384 (-29374) := join (v:=7857866) (i:=127261) (s:=2803) (a:=961) (n:=192) (m:=192) (z:=(-52409)) (w:=23035) t420597_420598 t420598_420599
private theorem t420595_420599 : SumOk 7857866 127261 2803 577 768 (-71842) := join (v:=7857866) (i:=127261) (s:=2803) (a:=577) (n:=384) (m:=384) (z:=(-42468)) (w:=(-29374)) t420595_420597 t420597_420599
private theorem t420592_420599 : SumOk 7857866 127261 2803 1 1344 8878 := join (v:=7857866) (i:=127261) (s:=2803) (a:=1) (n:=576) (m:=768) (z:=80720) (w:=(-71842)) t420592_420595 t420595_420599
private theorem t420599_420600 : SumOk 7857866 127261 2803 1345 192 (-855) := Fast.checkedFast (by decide +kernel)
private theorem t420600_420601 : SumOk 7857866 127261 2803 1537 192 (-13849) := Fast.checkedFast (by decide +kernel)
private theorem t420599_420601 : SumOk 7857866 127261 2803 1345 384 (-14704) := join (v:=7857866) (i:=127261) (s:=2803) (a:=1345) (n:=192) (m:=192) (z:=(-855)) (w:=(-13849)) t420599_420600 t420600_420601
private theorem t420601_420602 : SumOk 7857866 127261 2803 1729 192 2541 := Fast.checkedFast (by decide +kernel)
private theorem t420602_420603 : SumOk 7857866 127261 2803 1921 192 5372 := Fast.checkedFast (by decide +kernel)
private theorem t420601_420603 : SumOk 7857866 127261 2803 1729 384 7913 := join (v:=7857866) (i:=127261) (s:=2803) (a:=1729) (n:=192) (m:=192) (z:=2541) (w:=5372) t420601_420602 t420602_420603
private theorem t420599_420603 : SumOk 7857866 127261 2803 1345 768 (-6791) := join (v:=7857866) (i:=127261) (s:=2803) (a:=1345) (n:=384) (m:=384) (z:=(-14704)) (w:=7913) t420599_420601 t420601_420603
private theorem t420603_420604 : SumOk 7857866 127261 2803 2113 192 (-75) := Fast.checkedFast (by decide +kernel)
private theorem t420604_420605 : SumOk 7857866 127261 2803 2305 192 1254 := Fast.checkedFast (by decide +kernel)
private theorem t420603_420605 : SumOk 7857866 127261 2803 2113 384 1179 := join (v:=7857866) (i:=127261) (s:=2803) (a:=2113) (n:=192) (m:=192) (z:=(-75)) (w:=1254) t420603_420604 t420604_420605
private theorem t420605_420606 : SumOk 7857866 127261 2803 2497 192 760 := Fast.checkedFast (by decide +kernel)
private theorem t420606_420607 : SumOk 7857866 127261 2803 2689 115 (-4025) := Fast.checkedFast (by decide +kernel)
private theorem t420605_420607 : SumOk 7857866 127261 2803 2497 307 (-3265) := join (v:=7857866) (i:=127261) (s:=2803) (a:=2497) (n:=192) (m:=115) (z:=760) (w:=(-4025)) t420605_420606 t420606_420607
private theorem t420603_420607 : SumOk 7857866 127261 2803 2113 691 (-2086) := join (v:=7857866) (i:=127261) (s:=2803) (a:=2113) (n:=384) (m:=307) (z:=1179) (w:=(-3265)) t420603_420605 t420605_420607
private theorem t420599_420607 : SumOk 7857866 127261 2803 1345 1459 (-8877) := join (v:=7857866) (i:=127261) (s:=2803) (a:=1345) (n:=768) (m:=691) (z:=(-6791)) (w:=(-2086)) t420599_420603 t420603_420607
private theorem t420592_420607 : SumOk 7857866 127261 2803 1 2803 1 := join (v:=7857866) (i:=127261) (s:=2803) (a:=1) (n:=1344) (m:=1459) (z:=8878) (w:=(-8877)) t420592_420599 t420599_420607
public theorem p8 : SumOk 7857866 127261 2803 1 2803 1 := t420592_420607
private theorem t420607_420608 : SumOk 7857249 127271 2803 1 192 (-108160) := Fast.checkedFast (by decide +kernel)
private theorem t420608_420609 : SumOk 7857249 127271 2803 193 192 114183 := Fast.checkedFast (by decide +kernel)
private theorem t420609_420610 : SumOk 7857249 127271 2803 385 192 74683 := Fast.checkedFast (by decide +kernel)
private theorem t420608_420610 : SumOk 7857249 127271 2803 193 384 188866 := join (v:=7857249) (i:=127271) (s:=2803) (a:=193) (n:=192) (m:=192) (z:=114183) (w:=74683) t420608_420609 t420609_420610
private theorem t420607_420610 : SumOk 7857249 127271 2803 1 576 80706 := join (v:=7857249) (i:=127271) (s:=2803) (a:=1) (n:=192) (m:=384) (z:=(-108160)) (w:=188866) t420607_420608 t420608_420610
private theorem t420610_420611 : SumOk 7857249 127271 2803 577 192 (-79116) := Fast.checkedFast (by decide +kernel)
private theorem t420611_420612 : SumOk 7857249 127271 2803 769 192 36668 := Fast.checkedFast (by decide +kernel)
private theorem t420610_420612 : SumOk 7857249 127271 2803 577 384 (-42448) := join (v:=7857249) (i:=127271) (s:=2803) (a:=577) (n:=192) (m:=192) (z:=(-79116)) (w:=36668) t420610_420611 t420611_420612
private theorem t420612_420613 : SumOk 7857249 127271 2803 961 192 (-52407) := Fast.checkedFast (by decide +kernel)
private theorem t420613_420614 : SumOk 7857249 127271 2803 1153 192 23036 := Fast.checkedFast (by decide +kernel)
private theorem t420612_420614 : SumOk 7857249 127271 2803 961 384 (-29371) := join (v:=7857249) (i:=127271) (s:=2803) (a:=961) (n:=192) (m:=192) (z:=(-52407)) (w:=23036) t420612_420613 t420613_420614
private theorem t420610_420614 : SumOk 7857249 127271 2803 577 768 (-71819) := join (v:=7857249) (i:=127271) (s:=2803) (a:=577) (n:=384) (m:=384) (z:=(-42448)) (w:=(-29371)) t420610_420612 t420612_420614
private theorem t420607_420614 : SumOk 7857249 127271 2803 1 1344 8887 := join (v:=7857249) (i:=127271) (s:=2803) (a:=1) (n:=576) (m:=768) (z:=80706) (w:=(-71819)) t420607_420610 t420610_420614
private theorem t420614_420615 : SumOk 7857249 127271 2803 1345 192 (-869) := Fast.checkedFast (by decide +kernel)
private theorem t420615_420616 : SumOk 7857249 127271 2803 1537 192 (-13861) := Fast.checkedFast (by decide +kernel)
private theorem t420614_420616 : SumOk 7857249 127271 2803 1345 384 (-14730) := join (v:=7857249) (i:=127271) (s:=2803) (a:=1345) (n:=192) (m:=192) (z:=(-869)) (w:=(-13861)) t420614_420615 t420615_420616
private theorem t420616_420617 : SumOk 7857249 127271 2803 1729 192 2548 := Fast.checkedFast (by decide +kernel)
private theorem t420617_420618 : SumOk 7857249 127271 2803 1921 192 5374 := Fast.checkedFast (by decide +kernel)
private theorem t420616_420618 : SumOk 7857249 127271 2803 1729 384 7922 := join (v:=7857249) (i:=127271) (s:=2803) (a:=1729) (n:=192) (m:=192) (z:=2548) (w:=5374) t420616_420617 t420617_420618
private theorem t420614_420618 : SumOk 7857249 127271 2803 1345 768 (-6808) := join (v:=7857249) (i:=127271) (s:=2803) (a:=1345) (n:=384) (m:=384) (z:=(-14730)) (w:=7922) t420614_420616 t420616_420618
private theorem t420618_420619 : SumOk 7857249 127271 2803 2113 192 (-61) := Fast.checkedFast (by decide +kernel)
private theorem t420619_420620 : SumOk 7857249 127271 2803 2305 192 1255 := Fast.checkedFast (by decide +kernel)
private theorem t420618_420620 : SumOk 7857249 127271 2803 2113 384 1194 := join (v:=7857249) (i:=127271) (s:=2803) (a:=2113) (n:=192) (m:=192) (z:=(-61)) (w:=1255) t420618_420619 t420619_420620
private theorem t420620_420621 : SumOk 7857249 127271 2803 2497 192 751 := Fast.checkedFast (by decide +kernel)
private theorem t420621_420622 : SumOk 7857249 127271 2803 2689 115 (-4023) := Fast.checkedFast (by decide +kernel)
private theorem t420620_420622 : SumOk 7857249 127271 2803 2497 307 (-3272) := join (v:=7857249) (i:=127271) (s:=2803) (a:=2497) (n:=192) (m:=115) (z:=751) (w:=(-4023)) t420620_420621 t420621_420622
private theorem t420618_420622 : SumOk 7857249 127271 2803 2113 691 (-2078) := join (v:=7857249) (i:=127271) (s:=2803) (a:=2113) (n:=384) (m:=307) (z:=1194) (w:=(-3272)) t420618_420620 t420620_420622
private theorem t420614_420622 : SumOk 7857249 127271 2803 1345 1459 (-8886) := join (v:=7857249) (i:=127271) (s:=2803) (a:=1345) (n:=768) (m:=691) (z:=(-6808)) (w:=(-2078)) t420614_420618 t420618_420622
private theorem t420607_420622 : SumOk 7857249 127271 2803 1 2803 1 := join (v:=7857249) (i:=127271) (s:=2803) (a:=1) (n:=1344) (m:=1459) (z:=8887) (w:=(-8886)) t420607_420614 t420614_420622
public theorem p9 : SumOk 7857249 127271 2803 1 2803 1 := t420607_420622
private theorem t420622_420623 : SumOk 7856879 127277 2803 1 192 (-108188) := Fast.checkedFast (by decide +kernel)
private theorem t420623_420624 : SumOk 7856879 127277 2803 193 192 114187 := Fast.checkedFast (by decide +kernel)
private theorem t420624_420625 : SumOk 7856879 127277 2803 385 192 74704 := Fast.checkedFast (by decide +kernel)
private theorem t420623_420625 : SumOk 7856879 127277 2803 193 384 188891 := join (v:=7856879) (i:=127277) (s:=2803) (a:=193) (n:=192) (m:=192) (z:=114187) (w:=74704) t420623_420624 t420624_420625
private theorem t420622_420625 : SumOk 7856879 127277 2803 1 576 80703 := join (v:=7856879) (i:=127277) (s:=2803) (a:=1) (n:=192) (m:=384) (z:=(-108188)) (w:=188891) t420622_420623 t420623_420625
private theorem t420625_420626 : SumOk 7856879 127277 2803 577 192 (-79095) := Fast.checkedFast (by decide +kernel)
private theorem t420626_420627 : SumOk 7856879 127277 2803 769 192 36662 := Fast.checkedFast (by decide +kernel)
private theorem t420625_420627 : SumOk 7856879 127277 2803 577 384 (-42433) := join (v:=7856879) (i:=127277) (s:=2803) (a:=577) (n:=192) (m:=192) (z:=(-79095)) (w:=36662) t420625_420626 t420626_420627
private theorem t420627_420628 : SumOk 7856879 127277 2803 961 192 (-52407) := Fast.checkedFast (by decide +kernel)
private theorem t420628_420629 : SumOk 7856879 127277 2803 1153 192 23047 := Fast.checkedFast (by decide +kernel)
private theorem t420627_420629 : SumOk 7856879 127277 2803 961 384 (-29360) := join (v:=7856879) (i:=127277) (s:=2803) (a:=961) (n:=192) (m:=192) (z:=(-52407)) (w:=23047) t420627_420628 t420628_420629
private theorem t420625_420629 : SumOk 7856879 127277 2803 577 768 (-71793) := join (v:=7856879) (i:=127277) (s:=2803) (a:=577) (n:=384) (m:=384) (z:=(-42433)) (w:=(-29360)) t420625_420627 t420627_420629
private theorem t420622_420629 : SumOk 7856879 127277 2803 1 1344 8910 := join (v:=7856879) (i:=127277) (s:=2803) (a:=1) (n:=576) (m:=768) (z:=80703) (w:=(-71793)) t420622_420625 t420625_420629
private theorem t420629_420630 : SumOk 7856879 127277 2803 1345 192 (-867) := Fast.checkedFast (by decide +kernel)
private theorem t420630_420631 : SumOk 7856879 127277 2803 1537 192 (-13864) := Fast.checkedFast (by decide +kernel)
private theorem t420629_420631 : SumOk 7856879 127277 2803 1345 384 (-14731) := join (v:=7856879) (i:=127277) (s:=2803) (a:=1345) (n:=192) (m:=192) (z:=(-867)) (w:=(-13864)) t420629_420630 t420630_420631
private theorem t420631_420632 : SumOk 7856879 127277 2803 1729 192 2544 := Fast.checkedFast (by decide +kernel)
private theorem t420632_420633 : SumOk 7856879 127277 2803 1921 192 5376 := Fast.checkedFast (by decide +kernel)
private theorem t420631_420633 : SumOk 7856879 127277 2803 1729 384 7920 := join (v:=7856879) (i:=127277) (s:=2803) (a:=1729) (n:=192) (m:=192) (z:=2544) (w:=5376) t420631_420632 t420632_420633
private theorem t420629_420633 : SumOk 7856879 127277 2803 1345 768 (-6811) := join (v:=7856879) (i:=127277) (s:=2803) (a:=1345) (n:=384) (m:=384) (z:=(-14731)) (w:=7920) t420629_420631 t420631_420633
private theorem t420633_420634 : SumOk 7856879 127277 2803 2113 192 (-71) := Fast.checkedFast (by decide +kernel)
private theorem t420634_420635 : SumOk 7856879 127277 2803 2305 192 1255 := Fast.checkedFast (by decide +kernel)
private theorem t420633_420635 : SumOk 7856879 127277 2803 2113 384 1184 := join (v:=7856879) (i:=127277) (s:=2803) (a:=2113) (n:=192) (m:=192) (z:=(-71)) (w:=1255) t420633_420634 t420634_420635
private theorem t420635_420636 : SumOk 7856879 127277 2803 2497 192 739 := Fast.checkedFast (by decide +kernel)
private theorem t420636_420637 : SumOk 7856879 127277 2803 2689 115 (-4021) := Fast.checkedFast (by decide +kernel)
private theorem t420635_420637 : SumOk 7856879 127277 2803 2497 307 (-3282) := join (v:=7856879) (i:=127277) (s:=2803) (a:=2497) (n:=192) (m:=115) (z:=739) (w:=(-4021)) t420635_420636 t420636_420637
private theorem t420633_420637 : SumOk 7856879 127277 2803 2113 691 (-2098) := join (v:=7856879) (i:=127277) (s:=2803) (a:=2113) (n:=384) (m:=307) (z:=1184) (w:=(-3282)) t420633_420635 t420635_420637
private theorem t420629_420637 : SumOk 7856879 127277 2803 1345 1459 (-8909) := join (v:=7856879) (i:=127277) (s:=2803) (a:=1345) (n:=768) (m:=691) (z:=(-6811)) (w:=(-2098)) t420629_420633 t420633_420637
private theorem t420622_420637 : SumOk 7856879 127277 2803 1 2803 1 := join (v:=7856879) (i:=127277) (s:=2803) (a:=1) (n:=1344) (m:=1459) (z:=8910) (w:=(-8909)) t420622_420629 t420629_420637
public theorem p10 : SumOk 7856879 127277 2803 1 2803 1 := t420622_420637
private theorem t420637_420638 : SumOk 7856138 127289 2802 1 192 (-108181) := Fast.checkedFast (by decide +kernel)
private theorem t420638_420639 : SumOk 7856138 127289 2802 193 192 114157 := Fast.checkedFast (by decide +kernel)
private theorem t420639_420640 : SumOk 7856138 127289 2802 385 192 74704 := Fast.checkedFast (by decide +kernel)
private theorem t420638_420640 : SumOk 7856138 127289 2802 193 384 188861 := join (v:=7856138) (i:=127289) (s:=2802) (a:=193) (n:=192) (m:=192) (z:=114157) (w:=74704) t420638_420639 t420639_420640
private theorem t420637_420640 : SumOk 7856138 127289 2802 1 576 80680 := join (v:=7856138) (i:=127289) (s:=2802) (a:=1) (n:=192) (m:=384) (z:=(-108181)) (w:=188861) t420637_420638 t420638_420640
private theorem t420640_420641 : SumOk 7856138 127289 2802 577 192 (-79106) := Fast.checkedFast (by decide +kernel)
private theorem t420641_420642 : SumOk 7856138 127289 2802 769 192 36672 := Fast.checkedFast (by decide +kernel)
private theorem t420640_420642 : SumOk 7856138 127289 2802 577 384 (-42434) := join (v:=7856138) (i:=127289) (s:=2802) (a:=577) (n:=192) (m:=192) (z:=(-79106)) (w:=36672) t420640_420641 t420641_420642
private theorem t420642_420643 : SumOk 7856138 127289 2802 961 192 (-52420) := Fast.checkedFast (by decide +kernel)
private theorem t420643_420644 : SumOk 7856138 127289 2802 1153 192 23056 := Fast.checkedFast (by decide +kernel)
private theorem t420642_420644 : SumOk 7856138 127289 2802 961 384 (-29364) := join (v:=7856138) (i:=127289) (s:=2802) (a:=961) (n:=192) (m:=192) (z:=(-52420)) (w:=23056) t420642_420643 t420643_420644
private theorem t420640_420644 : SumOk 7856138 127289 2802 577 768 (-71798) := join (v:=7856138) (i:=127289) (s:=2802) (a:=577) (n:=384) (m:=384) (z:=(-42434)) (w:=(-29364)) t420640_420642 t420642_420644
private theorem t420637_420644 : SumOk 7856138 127289 2802 1 1344 8882 := join (v:=7856138) (i:=127289) (s:=2802) (a:=1) (n:=576) (m:=768) (z:=80680) (w:=(-71798)) t420637_420640 t420640_420644
private theorem t420644_420645 : SumOk 7856138 127289 2802 1345 192 (-868) := Fast.checkedFast (by decide +kernel)
private theorem t420645_420646 : SumOk 7856138 127289 2802 1537 192 (-13861) := Fast.checkedFast (by decide +kernel)
private theorem t420644_420646 : SumOk 7856138 127289 2802 1345 384 (-14729) := join (v:=7856138) (i:=127289) (s:=2802) (a:=1345) (n:=192) (m:=192) (z:=(-868)) (w:=(-13861)) t420644_420645 t420645_420646
private theorem t420646_420647 : SumOk 7856138 127289 2802 1729 192 2542 := Fast.checkedFast (by decide +kernel)
private theorem t420647_420648 : SumOk 7856138 127289 2802 1921 192 5393 := Fast.checkedFast (by decide +kernel)
private theorem t420646_420648 : SumOk 7856138 127289 2802 1729 384 7935 := join (v:=7856138) (i:=127289) (s:=2802) (a:=1729) (n:=192) (m:=192) (z:=2542) (w:=5393) t420646_420647 t420647_420648
private theorem t420644_420648 : SumOk 7856138 127289 2802 1345 768 (-6794) := join (v:=7856138) (i:=127289) (s:=2802) (a:=1345) (n:=384) (m:=384) (z:=(-14729)) (w:=7935) t420644_420646 t420646_420648
private theorem t420648_420649 : SumOk 7856138 127289 2802 2113 192 (-74) := Fast.checkedFast (by decide +kernel)
private theorem t420649_420650 : SumOk 7856138 127289 2802 2305 192 1247 := Fast.checkedFast (by decide +kernel)
private theorem t420648_420650 : SumOk 7856138 127289 2802 2113 384 1173 := join (v:=7856138) (i:=127289) (s:=2802) (a:=2113) (n:=192) (m:=192) (z:=(-74)) (w:=1247) t420648_420649 t420649_420650
private theorem t420650_420651 : SumOk 7856138 127289 2802 2497 192 751 := Fast.checkedFast (by decide +kernel)
private theorem t420651_420652 : SumOk 7856138 127289 2802 2689 114 (-4011) := Fast.checkedFast (by decide +kernel)
private theorem t420650_420652 : SumOk 7856138 127289 2802 2497 306 (-3260) := join (v:=7856138) (i:=127289) (s:=2802) (a:=2497) (n:=192) (m:=114) (z:=751) (w:=(-4011)) t420650_420651 t420651_420652
private theorem t420648_420652 : SumOk 7856138 127289 2802 2113 690 (-2087) := join (v:=7856138) (i:=127289) (s:=2802) (a:=2113) (n:=384) (m:=306) (z:=1173) (w:=(-3260)) t420648_420650 t420650_420652
private theorem t420644_420652 : SumOk 7856138 127289 2802 1345 1458 (-8881) := join (v:=7856138) (i:=127289) (s:=2802) (a:=1345) (n:=768) (m:=690) (z:=(-6794)) (w:=(-2087)) t420644_420648 t420648_420652
private theorem t420637_420652 : SumOk 7856138 127289 2802 1 2802 1 := join (v:=7856138) (i:=127289) (s:=2802) (a:=1) (n:=1344) (m:=1458) (z:=8882) (w:=(-8881)) t420637_420644 t420644_420652
public theorem p11 : SumOk 7856138 127289 2802 1 2802 1 := t420637_420652
private theorem t420652_420653 : SumOk 7856014 127291 2802 1 192 (-108178) := Fast.checkedFast (by decide +kernel)
private theorem t420653_420654 : SumOk 7856014 127291 2802 193 192 114152 := Fast.checkedFast (by decide +kernel)
private theorem t420654_420655 : SumOk 7856014 127291 2802 385 192 74691 := Fast.checkedFast (by decide +kernel)
private theorem t420653_420655 : SumOk 7856014 127291 2802 193 384 188843 := join (v:=7856014) (i:=127291) (s:=2802) (a:=193) (n:=192) (m:=192) (z:=114152) (w:=74691) t420653_420654 t420654_420655
private theorem t420652_420655 : SumOk 7856014 127291 2802 1 576 80665 := join (v:=7856014) (i:=127291) (s:=2802) (a:=1) (n:=192) (m:=384) (z:=(-108178)) (w:=188843) t420652_420653 t420653_420655
private theorem t420655_420656 : SumOk 7856014 127291 2802 577 192 (-79117) := Fast.checkedFast (by decide +kernel)
private theorem t420656_420657 : SumOk 7856014 127291 2802 769 192 36678 := Fast.checkedFast (by decide +kernel)
private theorem t420655_420657 : SumOk 7856014 127291 2802 577 384 (-42439) := join (v:=7856014) (i:=127291) (s:=2802) (a:=577) (n:=192) (m:=192) (z:=(-79117)) (w:=36678) t420655_420656 t420656_420657
private theorem t420657_420658 : SumOk 7856014 127291 2802 961 192 (-52410) := Fast.checkedFast (by decide +kernel)
private theorem t420658_420659 : SumOk 7856014 127291 2802 1153 192 23054 := Fast.checkedFast (by decide +kernel)
private theorem t420657_420659 : SumOk 7856014 127291 2802 961 384 (-29356) := join (v:=7856014) (i:=127291) (s:=2802) (a:=961) (n:=192) (m:=192) (z:=(-52410)) (w:=23054) t420657_420658 t420658_420659
private theorem t420655_420659 : SumOk 7856014 127291 2802 577 768 (-71795) := join (v:=7856014) (i:=127291) (s:=2802) (a:=577) (n:=384) (m:=384) (z:=(-42439)) (w:=(-29356)) t420655_420657 t420657_420659
private theorem t420652_420659 : SumOk 7856014 127291 2802 1 1344 8870 := join (v:=7856014) (i:=127291) (s:=2802) (a:=1) (n:=576) (m:=768) (z:=80665) (w:=(-71795)) t420652_420655 t420655_420659
private theorem t420659_420660 : SumOk 7856014 127291 2802 1345 192 (-867) := Fast.checkedFast (by decide +kernel)
private theorem t420660_420661 : SumOk 7856014 127291 2802 1537 192 (-13864) := Fast.checkedFast (by decide +kernel)
private theorem t420659_420661 : SumOk 7856014 127291 2802 1345 384 (-14731) := join (v:=7856014) (i:=127291) (s:=2802) (a:=1345) (n:=192) (m:=192) (z:=(-867)) (w:=(-13864)) t420659_420660 t420660_420661
private theorem t420661_420662 : SumOk 7856014 127291 2802 1729 192 2542 := Fast.checkedFast (by decide +kernel)
private theorem t420662_420663 : SumOk 7856014 127291 2802 1921 192 5392 := Fast.checkedFast (by decide +kernel)
private theorem t420661_420663 : SumOk 7856014 127291 2802 1729 384 7934 := join (v:=7856014) (i:=127291) (s:=2802) (a:=1729) (n:=192) (m:=192) (z:=2542) (w:=5392) t420661_420662 t420662_420663
private theorem t420659_420663 : SumOk 7856014 127291 2802 1345 768 (-6797) := join (v:=7856014) (i:=127291) (s:=2802) (a:=1345) (n:=384) (m:=384) (z:=(-14731)) (w:=7934) t420659_420661 t420661_420663
private theorem t420663_420664 : SumOk 7856014 127291 2802 2113 192 (-67) := Fast.checkedFast (by decide +kernel)
private theorem t420664_420665 : SumOk 7856014 127291 2802 2305 192 1253 := Fast.checkedFast (by decide +kernel)
private theorem t420663_420665 : SumOk 7856014 127291 2802 2113 384 1186 := join (v:=7856014) (i:=127291) (s:=2802) (a:=2113) (n:=192) (m:=192) (z:=(-67)) (w:=1253) t420663_420664 t420664_420665
private theorem t420665_420666 : SumOk 7856014 127291 2802 2497 192 752 := Fast.checkedFast (by decide +kernel)
private theorem t420666_420667 : SumOk 7856014 127291 2802 2689 114 (-4010) := Fast.checkedFast (by decide +kernel)
private theorem t420665_420667 : SumOk 7856014 127291 2802 2497 306 (-3258) := join (v:=7856014) (i:=127291) (s:=2802) (a:=2497) (n:=192) (m:=114) (z:=752) (w:=(-4010)) t420665_420666 t420666_420667
private theorem t420663_420667 : SumOk 7856014 127291 2802 2113 690 (-2072) := join (v:=7856014) (i:=127291) (s:=2802) (a:=2113) (n:=384) (m:=306) (z:=1186) (w:=(-3258)) t420663_420665 t420665_420667
private theorem t420659_420667 : SumOk 7856014 127291 2802 1345 1458 (-8869) := join (v:=7856014) (i:=127291) (s:=2802) (a:=1345) (n:=768) (m:=690) (z:=(-6797)) (w:=(-2072)) t420659_420663 t420663_420667
private theorem t420652_420667 : SumOk 7856014 127291 2802 1 2802 1 := join (v:=7856014) (i:=127291) (s:=2802) (a:=1) (n:=1344) (m:=1458) (z:=8870) (w:=(-8869)) t420652_420659 t420659_420667
public theorem p12 : SumOk 7856014 127291 2802 1 2802 1 := t420652_420667
private theorem t420667_420668 : SumOk 7855644 127297 2802 1 192 (-108180) := Fast.checkedFast (by decide +kernel)
private theorem t420668_420669 : SumOk 7855644 127297 2802 193 192 114127 := Fast.checkedFast (by decide +kernel)
private theorem t420669_420670 : SumOk 7855644 127297 2802 385 192 74690 := Fast.checkedFast (by decide +kernel)
private theorem t420668_420670 : SumOk 7855644 127297 2802 193 384 188817 := join (v:=7855644) (i:=127297) (s:=2802) (a:=193) (n:=192) (m:=192) (z:=114127) (w:=74690) t420668_420669 t420669_420670
private theorem t420667_420670 : SumOk 7855644 127297 2802 1 576 80637 := join (v:=7855644) (i:=127297) (s:=2802) (a:=1) (n:=192) (m:=384) (z:=(-108180)) (w:=188817) t420667_420668 t420668_420670
private theorem t420670_420671 : SumOk 7855644 127297 2802 577 192 (-79093) := Fast.checkedFast (by decide +kernel)
private theorem t420671_420672 : SumOk 7855644 127297 2802 769 192 36667 := Fast.checkedFast (by decide +kernel)
private theorem t420670_420672 : SumOk 7855644 127297 2802 577 384 (-42426) := join (v:=7855644) (i:=127297) (s:=2802) (a:=577) (n:=192) (m:=192) (z:=(-79093)) (w:=36667) t420670_420671 t420671_420672
private theorem t420672_420673 : SumOk 7855644 127297 2802 961 192 (-52406) := Fast.checkedFast (by decide +kernel)
private theorem t420673_420674 : SumOk 7855644 127297 2802 1153 192 23052 := Fast.checkedFast (by decide +kernel)
private theorem t420672_420674 : SumOk 7855644 127297 2802 961 384 (-29354) := join (v:=7855644) (i:=127297) (s:=2802) (a:=961) (n:=192) (m:=192) (z:=(-52406)) (w:=23052) t420672_420673 t420673_420674
private theorem t420670_420674 : SumOk 7855644 127297 2802 577 768 (-71780) := join (v:=7855644) (i:=127297) (s:=2802) (a:=577) (n:=384) (m:=384) (z:=(-42426)) (w:=(-29354)) t420670_420672 t420672_420674
private theorem t420667_420674 : SumOk 7855644 127297 2802 1 1344 8857 := join (v:=7855644) (i:=127297) (s:=2802) (a:=1) (n:=576) (m:=768) (z:=80637) (w:=(-71780)) t420667_420670 t420670_420674
private theorem t420674_420675 : SumOk 7855644 127297 2802 1345 192 (-880) := Fast.checkedFast (by decide +kernel)
private theorem t420675_420676 : SumOk 7855644 127297 2802 1537 192 (-13858) := Fast.checkedFast (by decide +kernel)
private theorem t420674_420676 : SumOk 7855644 127297 2802 1345 384 (-14738) := join (v:=7855644) (i:=127297) (s:=2802) (a:=1345) (n:=192) (m:=192) (z:=(-880)) (w:=(-13858)) t420674_420675 t420675_420676
private theorem t420676_420677 : SumOk 7855644 127297 2802 1729 192 2542 := Fast.checkedFast (by decide +kernel)
private theorem t420677_420678 : SumOk 7855644 127297 2802 1921 192 5392 := Fast.checkedFast (by decide +kernel)
private theorem t420676_420678 : SumOk 7855644 127297 2802 1729 384 7934 := join (v:=7855644) (i:=127297) (s:=2802) (a:=1729) (n:=192) (m:=192) (z:=2542) (w:=5392) t420676_420677 t420677_420678
private theorem t420674_420678 : SumOk 7855644 127297 2802 1345 768 (-6804) := join (v:=7855644) (i:=127297) (s:=2802) (a:=1345) (n:=384) (m:=384) (z:=(-14738)) (w:=7934) t420674_420676 t420676_420678
private theorem t420678_420679 : SumOk 7855644 127297 2802 2113 192 (-57) := Fast.checkedFast (by decide +kernel)
private theorem t420679_420680 : SumOk 7855644 127297 2802 2305 192 1261 := Fast.checkedFast (by decide +kernel)
private theorem t420678_420680 : SumOk 7855644 127297 2802 2113 384 1204 := join (v:=7855644) (i:=127297) (s:=2802) (a:=2113) (n:=192) (m:=192) (z:=(-57)) (w:=1261) t420678_420679 t420679_420680
private theorem t420680_420681 : SumOk 7855644 127297 2802 2497 192 752 := Fast.checkedFast (by decide +kernel)
private theorem t420681_420682 : SumOk 7855644 127297 2802 2689 114 (-4008) := Fast.checkedFast (by decide +kernel)
private theorem t420680_420682 : SumOk 7855644 127297 2802 2497 306 (-3256) := join (v:=7855644) (i:=127297) (s:=2802) (a:=2497) (n:=192) (m:=114) (z:=752) (w:=(-4008)) t420680_420681 t420681_420682
private theorem t420678_420682 : SumOk 7855644 127297 2802 2113 690 (-2052) := join (v:=7855644) (i:=127297) (s:=2802) (a:=2113) (n:=384) (m:=306) (z:=1204) (w:=(-3256)) t420678_420680 t420680_420682
private theorem t420674_420682 : SumOk 7855644 127297 2802 1345 1458 (-8856) := join (v:=7855644) (i:=127297) (s:=2802) (a:=1345) (n:=768) (m:=690) (z:=(-6804)) (w:=(-2052)) t420674_420678 t420678_420682
private theorem t420667_420682 : SumOk 7855644 127297 2802 1 2802 1 := join (v:=7855644) (i:=127297) (s:=2802) (a:=1) (n:=1344) (m:=1458) (z:=8857) (w:=(-8856)) t420667_420674 t420674_420682
public theorem p13 : SumOk 7855644 127297 2802 1 2802 1 := t420667_420682
private theorem t420682_420683 : SumOk 7855397 127301 2802 1 192 (-108163) := Fast.checkedFast (by decide +kernel)
private theorem t420683_420684 : SumOk 7855397 127301 2802 193 192 114123 := Fast.checkedFast (by decide +kernel)
private theorem t420684_420685 : SumOk 7855397 127301 2802 385 192 74697 := Fast.checkedFast (by decide +kernel)
private theorem t420683_420685 : SumOk 7855397 127301 2802 193 384 188820 := join (v:=7855397) (i:=127301) (s:=2802) (a:=193) (n:=192) (m:=192) (z:=114123) (w:=74697) t420683_420684 t420684_420685
private theorem t420682_420685 : SumOk 7855397 127301 2802 1 576 80657 := join (v:=7855397) (i:=127301) (s:=2802) (a:=1) (n:=192) (m:=384) (z:=(-108163)) (w:=188820) t420682_420683 t420683_420685
private theorem t420685_420686 : SumOk 7855397 127301 2802 577 192 (-79089) := Fast.checkedFast (by decide +kernel)
private theorem t420686_420687 : SumOk 7855397 127301 2802 769 192 36660 := Fast.checkedFast (by decide +kernel)
private theorem t420685_420687 : SumOk 7855397 127301 2802 577 384 (-42429) := join (v:=7855397) (i:=127301) (s:=2802) (a:=577) (n:=192) (m:=192) (z:=(-79089)) (w:=36660) t420685_420686 t420686_420687
private theorem t420687_420688 : SumOk 7855397 127301 2802 961 192 (-52407) := Fast.checkedFast (by decide +kernel)
private theorem t420688_420689 : SumOk 7855397 127301 2802 1153 192 23057 := Fast.checkedFast (by decide +kernel)
private theorem t420687_420689 : SumOk 7855397 127301 2802 961 384 (-29350) := join (v:=7855397) (i:=127301) (s:=2802) (a:=961) (n:=192) (m:=192) (z:=(-52407)) (w:=23057) t420687_420688 t420688_420689
private theorem t420685_420689 : SumOk 7855397 127301 2802 577 768 (-71779) := join (v:=7855397) (i:=127301) (s:=2802) (a:=577) (n:=384) (m:=384) (z:=(-42429)) (w:=(-29350)) t420685_420687 t420687_420689
private theorem t420682_420689 : SumOk 7855397 127301 2802 1 1344 8878 := join (v:=7855397) (i:=127301) (s:=2802) (a:=1) (n:=576) (m:=768) (z:=80657) (w:=(-71779)) t420682_420685 t420685_420689
private theorem t420689_420690 : SumOk 7855397 127301 2802 1345 192 (-877) := Fast.checkedFast (by decide +kernel)
private theorem t420690_420691 : SumOk 7855397 127301 2802 1537 192 (-13855) := Fast.checkedFast (by decide +kernel)
private theorem t420689_420691 : SumOk 7855397 127301 2802 1345 384 (-14732) := join (v:=7855397) (i:=127301) (s:=2802) (a:=1345) (n:=192) (m:=192) (z:=(-877)) (w:=(-13855)) t420689_420690 t420690_420691
private theorem t420691_420692 : SumOk 7855397 127301 2802 1729 192 2525 := Fast.checkedFast (by decide +kernel)
private theorem t420692_420693 : SumOk 7855397 127301 2802 1921 192 5394 := Fast.checkedFast (by decide +kernel)
private theorem t420691_420693 : SumOk 7855397 127301 2802 1729 384 7919 := join (v:=7855397) (i:=127301) (s:=2802) (a:=1729) (n:=192) (m:=192) (z:=2525) (w:=5394) t420691_420692 t420692_420693
private theorem t420689_420693 : SumOk 7855397 127301 2802 1345 768 (-6813) := join (v:=7855397) (i:=127301) (s:=2802) (a:=1345) (n:=384) (m:=384) (z:=(-14732)) (w:=7919) t420689_420691 t420691_420693
private theorem t420693_420694 : SumOk 7855397 127301 2802 2113 192 (-61) := Fast.checkedFast (by decide +kernel)
private theorem t420694_420695 : SumOk 7855397 127301 2802 2305 192 1259 := Fast.checkedFast (by decide +kernel)
private theorem t420693_420695 : SumOk 7855397 127301 2802 2113 384 1198 := join (v:=7855397) (i:=127301) (s:=2802) (a:=2113) (n:=192) (m:=192) (z:=(-61)) (w:=1259) t420693_420694 t420694_420695
private theorem t420695_420696 : SumOk 7855397 127301 2802 2497 192 744 := Fast.checkedFast (by decide +kernel)
private theorem t420696_420697 : SumOk 7855397 127301 2802 2689 114 (-4006) := Fast.checkedFast (by decide +kernel)
private theorem t420695_420697 : SumOk 7855397 127301 2802 2497 306 (-3262) := join (v:=7855397) (i:=127301) (s:=2802) (a:=2497) (n:=192) (m:=114) (z:=744) (w:=(-4006)) t420695_420696 t420696_420697
private theorem t420693_420697 : SumOk 7855397 127301 2802 2113 690 (-2064) := join (v:=7855397) (i:=127301) (s:=2802) (a:=2113) (n:=384) (m:=306) (z:=1198) (w:=(-3262)) t420693_420695 t420695_420697
private theorem t420689_420697 : SumOk 7855397 127301 2802 1345 1458 (-8877) := join (v:=7855397) (i:=127301) (s:=2802) (a:=1345) (n:=768) (m:=690) (z:=(-6813)) (w:=(-2064)) t420689_420693 t420693_420697
private theorem t420682_420697 : SumOk 7855397 127301 2802 1 2802 1 := join (v:=7855397) (i:=127301) (s:=2802) (a:=1) (n:=1344) (m:=1458) (z:=8878) (w:=(-8877)) t420682_420689 t420689_420697
public theorem p14 : SumOk 7855397 127301 2802 1 2802 1 := t420682_420697
private theorem t420697_420698 : SumOk 7854163 127321 2802 1 192 (-108115) := Fast.checkedFast (by decide +kernel)
private theorem t420698_420699 : SumOk 7854163 127321 2802 193 192 114100 := Fast.checkedFast (by decide +kernel)
private theorem t420699_420700 : SumOk 7854163 127321 2802 385 192 74665 := Fast.checkedFast (by decide +kernel)
private theorem t420698_420700 : SumOk 7854163 127321 2802 193 384 188765 := join (v:=7854163) (i:=127321) (s:=2802) (a:=193) (n:=192) (m:=192) (z:=114100) (w:=74665) t420698_420699 t420699_420700
private theorem t420697_420700 : SumOk 7854163 127321 2802 1 576 80650 := join (v:=7854163) (i:=127321) (s:=2802) (a:=1) (n:=192) (m:=384) (z:=(-108115)) (w:=188765) t420697_420698 t420698_420700
private theorem t420700_420701 : SumOk 7854163 127321 2802 577 192 (-79057) := Fast.checkedFast (by decide +kernel)
private theorem t420701_420702 : SumOk 7854163 127321 2802 769 192 36661 := Fast.checkedFast (by decide +kernel)
private theorem t420700_420702 : SumOk 7854163 127321 2802 577 384 (-42396) := join (v:=7854163) (i:=127321) (s:=2802) (a:=577) (n:=192) (m:=192) (z:=(-79057)) (w:=36661) t420700_420701 t420701_420702
private theorem t420702_420703 : SumOk 7854163 127321 2802 961 192 (-52401) := Fast.checkedFast (by decide +kernel)
private theorem t420703_420704 : SumOk 7854163 127321 2802 1153 192 23060 := Fast.checkedFast (by decide +kernel)
private theorem t420702_420704 : SumOk 7854163 127321 2802 961 384 (-29341) := join (v:=7854163) (i:=127321) (s:=2802) (a:=961) (n:=192) (m:=192) (z:=(-52401)) (w:=23060) t420702_420703 t420703_420704
private theorem t420700_420704 : SumOk 7854163 127321 2802 577 768 (-71737) := join (v:=7854163) (i:=127321) (s:=2802) (a:=577) (n:=384) (m:=384) (z:=(-42396)) (w:=(-29341)) t420700_420702 t420702_420704
private theorem t420697_420704 : SumOk 7854163 127321 2802 1 1344 8913 := join (v:=7854163) (i:=127321) (s:=2802) (a:=1) (n:=576) (m:=768) (z:=80650) (w:=(-71737)) t420697_420700 t420700_420704
private theorem t420704_420705 : SumOk 7854163 127321 2802 1345 192 (-867) := Fast.checkedFast (by decide +kernel)
private theorem t420705_420706 : SumOk 7854163 127321 2802 1537 192 (-13845) := Fast.checkedFast (by decide +kernel)
private theorem t420704_420706 : SumOk 7854163 127321 2802 1345 384 (-14712) := join (v:=7854163) (i:=127321) (s:=2802) (a:=1345) (n:=192) (m:=192) (z:=(-867)) (w:=(-13845)) t420704_420705 t420705_420706
private theorem t420706_420707 : SumOk 7854163 127321 2802 1729 192 2522 := Fast.checkedFast (by decide +kernel)
private theorem t420707_420708 : SumOk 7854163 127321 2802 1921 192 5376 := Fast.checkedFast (by decide +kernel)
private theorem t420706_420708 : SumOk 7854163 127321 2802 1729 384 7898 := join (v:=7854163) (i:=127321) (s:=2802) (a:=1729) (n:=192) (m:=192) (z:=2522) (w:=5376) t420706_420707 t420707_420708
private theorem t420704_420708 : SumOk 7854163 127321 2802 1345 768 (-6814) := join (v:=7854163) (i:=127321) (s:=2802) (a:=1345) (n:=384) (m:=384) (z:=(-14712)) (w:=7898) t420704_420706 t420706_420708
private theorem t420708_420709 : SumOk 7854163 127321 2802 2113 192 (-58) := Fast.checkedFast (by decide +kernel)
private theorem t420709_420710 : SumOk 7854163 127321 2802 2305 192 1240 := Fast.checkedFast (by decide +kernel)
private theorem t420708_420710 : SumOk 7854163 127321 2802 2113 384 1182 := join (v:=7854163) (i:=127321) (s:=2802) (a:=2113) (n:=192) (m:=192) (z:=(-58)) (w:=1240) t420708_420709 t420709_420710
private theorem t420710_420711 : SumOk 7854163 127321 2802 2497 192 722 := Fast.checkedFast (by decide +kernel)
private theorem t420711_420712 : SumOk 7854163 127321 2802 2689 114 (-4002) := Fast.checkedFast (by decide +kernel)
private theorem t420710_420712 : SumOk 7854163 127321 2802 2497 306 (-3280) := join (v:=7854163) (i:=127321) (s:=2802) (a:=2497) (n:=192) (m:=114) (z:=722) (w:=(-4002)) t420710_420711 t420711_420712
private theorem t420708_420712 : SumOk 7854163 127321 2802 2113 690 (-2098) := join (v:=7854163) (i:=127321) (s:=2802) (a:=2113) (n:=384) (m:=306) (z:=1182) (w:=(-3280)) t420708_420710 t420710_420712
private theorem t420704_420712 : SumOk 7854163 127321 2802 1345 1458 (-8912) := join (v:=7854163) (i:=127321) (s:=2802) (a:=1345) (n:=768) (m:=690) (z:=(-6814)) (w:=(-2098)) t420704_420708 t420708_420712
private theorem t420697_420712 : SumOk 7854163 127321 2802 1 2802 1 := join (v:=7854163) (i:=127321) (s:=2802) (a:=1) (n:=1344) (m:=1458) (z:=8913) (w:=(-8912)) t420697_420704 t420704_420712
public theorem p15 : SumOk 7854163 127321 2802 1 2802 1 := t420697_420712
private theorem t420712_420713 : SumOk 7853547 127331 2802 1 192 (-108098) := Fast.checkedFast (by decide +kernel)
private theorem t420713_420714 : SumOk 7853547 127331 2802 193 192 114094 := Fast.checkedFast (by decide +kernel)
private theorem t420714_420715 : SumOk 7853547 127331 2802 385 192 74665 := Fast.checkedFast (by decide +kernel)
private theorem t420713_420715 : SumOk 7853547 127331 2802 193 384 188759 := join (v:=7853547) (i:=127331) (s:=2802) (a:=193) (n:=192) (m:=192) (z:=114094) (w:=74665) t420713_420714 t420714_420715
private theorem t420712_420715 : SumOk 7853547 127331 2802 1 576 80661 := join (v:=7853547) (i:=127331) (s:=2802) (a:=1) (n:=192) (m:=384) (z:=(-108098)) (w:=188759) t420712_420713 t420713_420715
private theorem t420715_420716 : SumOk 7853547 127331 2802 577 192 (-79059) := Fast.checkedFast (by decide +kernel)
private theorem t420716_420717 : SumOk 7853547 127331 2802 769 192 36641 := Fast.checkedFast (by decide +kernel)
private theorem t420715_420717 : SumOk 7853547 127331 2802 577 384 (-42418) := join (v:=7853547) (i:=127331) (s:=2802) (a:=577) (n:=192) (m:=192) (z:=(-79059)) (w:=36641) t420715_420716 t420716_420717
private theorem t420717_420718 : SumOk 7853547 127331 2802 961 192 (-52391) := Fast.checkedFast (by decide +kernel)
private theorem t420718_420719 : SumOk 7853547 127331 2802 1153 192 23036 := Fast.checkedFast (by decide +kernel)
private theorem t420717_420719 : SumOk 7853547 127331 2802 961 384 (-29355) := join (v:=7853547) (i:=127331) (s:=2802) (a:=961) (n:=192) (m:=192) (z:=(-52391)) (w:=23036) t420717_420718 t420718_420719
private theorem t420715_420719 : SumOk 7853547 127331 2802 577 768 (-71773) := join (v:=7853547) (i:=127331) (s:=2802) (a:=577) (n:=384) (m:=384) (z:=(-42418)) (w:=(-29355)) t420715_420717 t420717_420719
private theorem t420712_420719 : SumOk 7853547 127331 2802 1 1344 8888 := join (v:=7853547) (i:=127331) (s:=2802) (a:=1) (n:=576) (m:=768) (z:=80661) (w:=(-71773)) t420712_420715 t420715_420719
private theorem t420719_420720 : SumOk 7853547 127331 2802 1345 192 (-859) := Fast.checkedFast (by decide +kernel)
private theorem t420720_420721 : SumOk 7853547 127331 2802 1537 192 (-13854) := Fast.checkedFast (by decide +kernel)
private theorem t420719_420721 : SumOk 7853547 127331 2802 1345 384 (-14713) := join (v:=7853547) (i:=127331) (s:=2802) (a:=1345) (n:=192) (m:=192) (z:=(-859)) (w:=(-13854)) t420719_420720 t420720_420721
private theorem t420721_420722 : SumOk 7853547 127331 2802 1729 192 2525 := Fast.checkedFast (by decide +kernel)
private theorem t420722_420723 : SumOk 7853547 127331 2802 1921 192 5376 := Fast.checkedFast (by decide +kernel)
private theorem t420721_420723 : SumOk 7853547 127331 2802 1729 384 7901 := join (v:=7853547) (i:=127331) (s:=2802) (a:=1729) (n:=192) (m:=192) (z:=2525) (w:=5376) t420721_420722 t420722_420723
private theorem t420719_420723 : SumOk 7853547 127331 2802 1345 768 (-6812) := join (v:=7853547) (i:=127331) (s:=2802) (a:=1345) (n:=384) (m:=384) (z:=(-14713)) (w:=7901) t420719_420721 t420721_420723
private theorem t420723_420724 : SumOk 7853547 127331 2802 2113 192 (-44) := Fast.checkedFast (by decide +kernel)
private theorem t420724_420725 : SumOk 7853547 127331 2802 2305 192 1238 := Fast.checkedFast (by decide +kernel)
private theorem t420723_420725 : SumOk 7853547 127331 2802 2113 384 1194 := join (v:=7853547) (i:=127331) (s:=2802) (a:=2113) (n:=192) (m:=192) (z:=(-44)) (w:=1238) t420723_420724 t420724_420725
private theorem t420725_420726 : SumOk 7853547 127331 2802 2497 192 724 := Fast.checkedFast (by decide +kernel)
private theorem t420726_420727 : SumOk 7853547 127331 2802 2689 114 (-3993) := Fast.checkedFast (by decide +kernel)
private theorem t420725_420727 : SumOk 7853547 127331 2802 2497 306 (-3269) := join (v:=7853547) (i:=127331) (s:=2802) (a:=2497) (n:=192) (m:=114) (z:=724) (w:=(-3993)) t420725_420726 t420726_420727
private theorem t420723_420727 : SumOk 7853547 127331 2802 2113 690 (-2075) := join (v:=7853547) (i:=127331) (s:=2802) (a:=2113) (n:=384) (m:=306) (z:=1194) (w:=(-3269)) t420723_420725 t420725_420727
private theorem t420719_420727 : SumOk 7853547 127331 2802 1345 1458 (-8887) := join (v:=7853547) (i:=127331) (s:=2802) (a:=1345) (n:=768) (m:=690) (z:=(-6812)) (w:=(-2075)) t420719_420723 t420723_420727
private theorem t420712_420727 : SumOk 7853547 127331 2802 1 2802 1 := join (v:=7853547) (i:=127331) (s:=2802) (a:=1) (n:=1344) (m:=1458) (z:=8888) (w:=(-8887)) t420712_420719 t420719_420727
public theorem p16 : SumOk 7853547 127331 2802 1 2802 1 := t420712_420727
private theorem t420727_420728 : SumOk 7852806 127343 2802 1 192 (-108094) := Fast.checkedFast (by decide +kernel)
private theorem t420728_420729 : SumOk 7852806 127343 2802 193 192 114119 := Fast.checkedFast (by decide +kernel)
private theorem t420729_420730 : SumOk 7852806 127343 2802 385 192 74633 := Fast.checkedFast (by decide +kernel)
private theorem t420728_420730 : SumOk 7852806 127343 2802 193 384 188752 := join (v:=7852806) (i:=127343) (s:=2802) (a:=193) (n:=192) (m:=192) (z:=114119) (w:=74633) t420728_420729 t420729_420730
private theorem t420727_420730 : SumOk 7852806 127343 2802 1 576 80658 := join (v:=7852806) (i:=127343) (s:=2802) (a:=1) (n:=192) (m:=384) (z:=(-108094)) (w:=188752) t420727_420728 t420728_420730
private theorem t420730_420731 : SumOk 7852806 127343 2802 577 192 (-79058) := Fast.checkedFast (by decide +kernel)
private theorem t420731_420732 : SumOk 7852806 127343 2802 769 192 36629 := Fast.checkedFast (by decide +kernel)
private theorem t420730_420732 : SumOk 7852806 127343 2802 577 384 (-42429) := join (v:=7852806) (i:=127343) (s:=2802) (a:=577) (n:=192) (m:=192) (z:=(-79058)) (w:=36629) t420730_420731 t420731_420732
private theorem t420732_420733 : SumOk 7852806 127343 2802 961 192 (-52392) := Fast.checkedFast (by decide +kernel)
private theorem t420733_420734 : SumOk 7852806 127343 2802 1153 192 23036 := Fast.checkedFast (by decide +kernel)
private theorem t420732_420734 : SumOk 7852806 127343 2802 961 384 (-29356) := join (v:=7852806) (i:=127343) (s:=2802) (a:=961) (n:=192) (m:=192) (z:=(-52392)) (w:=23036) t420732_420733 t420733_420734
private theorem t420730_420734 : SumOk 7852806 127343 2802 577 768 (-71785) := join (v:=7852806) (i:=127343) (s:=2802) (a:=577) (n:=384) (m:=384) (z:=(-42429)) (w:=(-29356)) t420730_420732 t420732_420734
private theorem t420727_420734 : SumOk 7852806 127343 2802 1 1344 8873 := join (v:=7852806) (i:=127343) (s:=2802) (a:=1) (n:=576) (m:=768) (z:=80658) (w:=(-71785)) t420727_420730 t420730_420734
private theorem t420734_420735 : SumOk 7852806 127343 2802 1345 192 (-864) := Fast.checkedFast (by decide +kernel)
private theorem t420735_420736 : SumOk 7852806 127343 2802 1537 192 (-13846) := Fast.checkedFast (by decide +kernel)
private theorem t420734_420736 : SumOk 7852806 127343 2802 1345 384 (-14710) := join (v:=7852806) (i:=127343) (s:=2802) (a:=1345) (n:=192) (m:=192) (z:=(-864)) (w:=(-13846)) t420734_420735 t420735_420736
private theorem t420736_420737 : SumOk 7852806 127343 2802 1729 192 2528 := Fast.checkedFast (by decide +kernel)
private theorem t420737_420738 : SumOk 7852806 127343 2802 1921 192 5381 := Fast.checkedFast (by decide +kernel)
private theorem t420736_420738 : SumOk 7852806 127343 2802 1729 384 7909 := join (v:=7852806) (i:=127343) (s:=2802) (a:=1729) (n:=192) (m:=192) (z:=2528) (w:=5381) t420736_420737 t420737_420738
private theorem t420734_420738 : SumOk 7852806 127343 2802 1345 768 (-6801) := join (v:=7852806) (i:=127343) (s:=2802) (a:=1345) (n:=384) (m:=384) (z:=(-14710)) (w:=7909) t420734_420736 t420736_420738
private theorem t420738_420739 : SumOk 7852806 127343 2802 2113 192 (-47) := Fast.checkedFast (by decide +kernel)
private theorem t420739_420740 : SumOk 7852806 127343 2802 2305 192 1248 := Fast.checkedFast (by decide +kernel)
private theorem t420738_420740 : SumOk 7852806 127343 2802 2113 384 1201 := join (v:=7852806) (i:=127343) (s:=2802) (a:=2113) (n:=192) (m:=192) (z:=(-47)) (w:=1248) t420738_420739 t420739_420740
private theorem t420740_420741 : SumOk 7852806 127343 2802 2497 192 718 := Fast.checkedFast (by decide +kernel)
private theorem t420741_420742 : SumOk 7852806 127343 2802 2689 114 (-3990) := Fast.checkedFast (by decide +kernel)
private theorem t420740_420742 : SumOk 7852806 127343 2802 2497 306 (-3272) := join (v:=7852806) (i:=127343) (s:=2802) (a:=2497) (n:=192) (m:=114) (z:=718) (w:=(-3990)) t420740_420741 t420741_420742
private theorem t420738_420742 : SumOk 7852806 127343 2802 2113 690 (-2071) := join (v:=7852806) (i:=127343) (s:=2802) (a:=2113) (n:=384) (m:=306) (z:=1201) (w:=(-3272)) t420738_420740 t420740_420742
private theorem t420734_420742 : SumOk 7852806 127343 2802 1345 1458 (-8872) := join (v:=7852806) (i:=127343) (s:=2802) (a:=1345) (n:=768) (m:=690) (z:=(-6801)) (w:=(-2071)) t420734_420738 t420738_420742
private theorem t420727_420742 : SumOk 7852806 127343 2802 1 2802 1 := join (v:=7852806) (i:=127343) (s:=2802) (a:=1) (n:=1344) (m:=1458) (z:=8873) (w:=(-8872)) t420727_420734 t420734_420742
public theorem p17 : SumOk 7852806 127343 2802 1 2802 1 := t420727_420742
private theorem t420742_420743 : SumOk 7851573 127363 2802 1 192 (-108053) := Fast.checkedFast (by decide +kernel)
private theorem t420743_420744 : SumOk 7851573 127363 2802 193 192 114120 := Fast.checkedFast (by decide +kernel)
private theorem t420744_420745 : SumOk 7851573 127363 2802 385 192 74611 := Fast.checkedFast (by decide +kernel)
private theorem t420743_420745 : SumOk 7851573 127363 2802 193 384 188731 := join (v:=7851573) (i:=127363) (s:=2802) (a:=193) (n:=192) (m:=192) (z:=114120) (w:=74611) t420743_420744 t420744_420745
private theorem t420742_420745 : SumOk 7851573 127363 2802 1 576 80678 := join (v:=7851573) (i:=127363) (s:=2802) (a:=1) (n:=192) (m:=384) (z:=(-108053)) (w:=188731) t420742_420743 t420743_420745
private theorem t420745_420746 : SumOk 7851573 127363 2802 577 192 (-79056) := Fast.checkedFast (by decide +kernel)
private theorem t420746_420747 : SumOk 7851573 127363 2802 769 192 36627 := Fast.checkedFast (by decide +kernel)
private theorem t420745_420747 : SumOk 7851573 127363 2802 577 384 (-42429) := join (v:=7851573) (i:=127363) (s:=2802) (a:=577) (n:=192) (m:=192) (z:=(-79056)) (w:=36627) t420745_420746 t420746_420747
private theorem t420747_420748 : SumOk 7851573 127363 2802 961 192 (-52390) := Fast.checkedFast (by decide +kernel)
private theorem t420748_420749 : SumOk 7851573 127363 2802 1153 192 23022 := Fast.checkedFast (by decide +kernel)
private theorem t420747_420749 : SumOk 7851573 127363 2802 961 384 (-29368) := join (v:=7851573) (i:=127363) (s:=2802) (a:=961) (n:=192) (m:=192) (z:=(-52390)) (w:=23022) t420747_420748 t420748_420749
private theorem t420745_420749 : SumOk 7851573 127363 2802 577 768 (-71797) := join (v:=7851573) (i:=127363) (s:=2802) (a:=577) (n:=384) (m:=384) (z:=(-42429)) (w:=(-29368)) t420745_420747 t420747_420749
private theorem t420742_420749 : SumOk 7851573 127363 2802 1 1344 8881 := join (v:=7851573) (i:=127363) (s:=2802) (a:=1) (n:=576) (m:=768) (z:=80678) (w:=(-71797)) t420742_420745 t420745_420749
private theorem t420749_420750 : SumOk 7851573 127363 2802 1345 192 (-869) := Fast.checkedFast (by decide +kernel)
private theorem t420750_420751 : SumOk 7851573 127363 2802 1537 192 (-13840) := Fast.checkedFast (by decide +kernel)
private theorem t420749_420751 : SumOk 7851573 127363 2802 1345 384 (-14709) := join (v:=7851573) (i:=127363) (s:=2802) (a:=1345) (n:=192) (m:=192) (z:=(-869)) (w:=(-13840)) t420749_420750 t420750_420751
private theorem t420751_420752 : SumOk 7851573 127363 2802 1729 192 2522 := Fast.checkedFast (by decide +kernel)
private theorem t420752_420753 : SumOk 7851573 127363 2802 1921 192 5391 := Fast.checkedFast (by decide +kernel)
private theorem t420751_420753 : SumOk 7851573 127363 2802 1729 384 7913 := join (v:=7851573) (i:=127363) (s:=2802) (a:=1729) (n:=192) (m:=192) (z:=2522) (w:=5391) t420751_420752 t420752_420753
private theorem t420749_420753 : SumOk 7851573 127363 2802 1345 768 (-6796) := join (v:=7851573) (i:=127363) (s:=2802) (a:=1345) (n:=384) (m:=384) (z:=(-14709)) (w:=7913) t420749_420751 t420751_420753
private theorem t420753_420754 : SumOk 7851573 127363 2802 2113 192 (-39) := Fast.checkedFast (by decide +kernel)
private theorem t420754_420755 : SumOk 7851573 127363 2802 2305 192 1241 := Fast.checkedFast (by decide +kernel)
private theorem t420753_420755 : SumOk 7851573 127363 2802 2113 384 1202 := join (v:=7851573) (i:=127363) (s:=2802) (a:=2113) (n:=192) (m:=192) (z:=(-39)) (w:=1241) t420753_420754 t420754_420755
private theorem t420755_420756 : SumOk 7851573 127363 2802 2497 192 699 := Fast.checkedFast (by decide +kernel)
private theorem t420756_420757 : SumOk 7851573 127363 2802 2689 114 (-3985) := Fast.checkedFast (by decide +kernel)
private theorem t420755_420757 : SumOk 7851573 127363 2802 2497 306 (-3286) := join (v:=7851573) (i:=127363) (s:=2802) (a:=2497) (n:=192) (m:=114) (z:=699) (w:=(-3985)) t420755_420756 t420756_420757
private theorem t420753_420757 : SumOk 7851573 127363 2802 2113 690 (-2084) := join (v:=7851573) (i:=127363) (s:=2802) (a:=2113) (n:=384) (m:=306) (z:=1202) (w:=(-3286)) t420753_420755 t420755_420757
private theorem t420749_420757 : SumOk 7851573 127363 2802 1345 1458 (-8880) := join (v:=7851573) (i:=127363) (s:=2802) (a:=1345) (n:=768) (m:=690) (z:=(-6796)) (w:=(-2084)) t420749_420753 t420753_420757
private theorem t420742_420757 : SumOk 7851573 127363 2802 1 2802 1 := join (v:=7851573) (i:=127363) (s:=2802) (a:=1) (n:=1344) (m:=1458) (z:=8881) (w:=(-8880)) t420742_420749 t420749_420757
public theorem p18 : SumOk 7851573 127363 2802 1 2802 1 := t420742_420757
private theorem t420757_420758 : SumOk 7850957 127373 2801 1 192 (-108069) := Fast.checkedFast (by decide +kernel)
private theorem t420758_420759 : SumOk 7850957 127373 2801 193 192 114136 := Fast.checkedFast (by decide +kernel)
private theorem t420759_420760 : SumOk 7850957 127373 2801 385 192 74616 := Fast.checkedFast (by decide +kernel)
private theorem t420758_420760 : SumOk 7850957 127373 2801 193 384 188752 := join (v:=7850957) (i:=127373) (s:=2801) (a:=193) (n:=192) (m:=192) (z:=114136) (w:=74616) t420758_420759 t420759_420760
private theorem t420757_420760 : SumOk 7850957 127373 2801 1 576 80683 := join (v:=7850957) (i:=127373) (s:=2801) (a:=1) (n:=192) (m:=384) (z:=(-108069)) (w:=188752) t420757_420758 t420758_420760
private theorem t420760_420761 : SumOk 7850957 127373 2801 577 192 (-79059) := Fast.checkedFast (by decide +kernel)
private theorem t420761_420762 : SumOk 7850957 127373 2801 769 192 36643 := Fast.checkedFast (by decide +kernel)
private theorem t420760_420762 : SumOk 7850957 127373 2801 577 384 (-42416) := join (v:=7850957) (i:=127373) (s:=2801) (a:=577) (n:=192) (m:=192) (z:=(-79059)) (w:=36643) t420760_420761 t420761_420762
private theorem t420762_420763 : SumOk 7850957 127373 2801 961 192 (-52401) := Fast.checkedFast (by decide +kernel)
private theorem t420763_420764 : SumOk 7850957 127373 2801 1153 192 23038 := Fast.checkedFast (by decide +kernel)
private theorem t420762_420764 : SumOk 7850957 127373 2801 961 384 (-29363) := join (v:=7850957) (i:=127373) (s:=2801) (a:=961) (n:=192) (m:=192) (z:=(-52401)) (w:=23038) t420762_420763 t420763_420764
private theorem t420760_420764 : SumOk 7850957 127373 2801 577 768 (-71779) := join (v:=7850957) (i:=127373) (s:=2801) (a:=577) (n:=384) (m:=384) (z:=(-42416)) (w:=(-29363)) t420760_420762 t420762_420764
private theorem t420757_420764 : SumOk 7850957 127373 2801 1 1344 8904 := join (v:=7850957) (i:=127373) (s:=2801) (a:=1) (n:=576) (m:=768) (z:=80683) (w:=(-71779)) t420757_420760 t420760_420764
private theorem t420764_420765 : SumOk 7850957 127373 2801 1345 192 (-869) := Fast.checkedFast (by decide +kernel)
private theorem t420765_420766 : SumOk 7850957 127373 2801 1537 192 (-13849) := Fast.checkedFast (by decide +kernel)
private theorem t420764_420766 : SumOk 7850957 127373 2801 1345 384 (-14718) := join (v:=7850957) (i:=127373) (s:=2801) (a:=1345) (n:=192) (m:=192) (z:=(-869)) (w:=(-13849)) t420764_420765 t420765_420766
private theorem t420766_420767 : SumOk 7850957 127373 2801 1729 192 2509 := Fast.checkedFast (by decide +kernel)
private theorem t420767_420768 : SumOk 7850957 127373 2801 1921 192 5389 := Fast.checkedFast (by decide +kernel)
private theorem t420766_420768 : SumOk 7850957 127373 2801 1729 384 7898 := join (v:=7850957) (i:=127373) (s:=2801) (a:=1729) (n:=192) (m:=192) (z:=2509) (w:=5389) t420766_420767 t420767_420768
private theorem t420764_420768 : SumOk 7850957 127373 2801 1345 768 (-6820) := join (v:=7850957) (i:=127373) (s:=2801) (a:=1345) (n:=384) (m:=384) (z:=(-14718)) (w:=7898) t420764_420766 t420766_420768
private theorem t420768_420769 : SumOk 7850957 127373 2801 2113 192 (-39) := Fast.checkedFast (by decide +kernel)
private theorem t420769_420770 : SumOk 7850957 127373 2801 2305 192 1229 := Fast.checkedFast (by decide +kernel)
private theorem t420768_420770 : SumOk 7850957 127373 2801 2113 384 1190 := join (v:=7850957) (i:=127373) (s:=2801) (a:=2113) (n:=192) (m:=192) (z:=(-39)) (w:=1229) t420768_420769 t420769_420770
private theorem t420770_420771 : SumOk 7850957 127373 2801 2497 192 702 := Fast.checkedFast (by decide +kernel)
private theorem t420771_420772 : SumOk 7850957 127373 2801 2689 113 (-3975) := Fast.checkedFast (by decide +kernel)
private theorem t420770_420772 : SumOk 7850957 127373 2801 2497 305 (-3273) := join (v:=7850957) (i:=127373) (s:=2801) (a:=2497) (n:=192) (m:=113) (z:=702) (w:=(-3975)) t420770_420771 t420771_420772
private theorem t420768_420772 : SumOk 7850957 127373 2801 2113 689 (-2083) := join (v:=7850957) (i:=127373) (s:=2801) (a:=2113) (n:=384) (m:=305) (z:=1190) (w:=(-3273)) t420768_420770 t420770_420772
private theorem t420764_420772 : SumOk 7850957 127373 2801 1345 1457 (-8903) := join (v:=7850957) (i:=127373) (s:=2801) (a:=1345) (n:=768) (m:=689) (z:=(-6820)) (w:=(-2083)) t420764_420768 t420768_420772
private theorem t420757_420772 : SumOk 7850957 127373 2801 1 2801 1 := join (v:=7850957) (i:=127373) (s:=2801) (a:=1) (n:=1344) (m:=1457) (z:=8904) (w:=(-8903)) t420757_420764 t420764_420772
public theorem p19 : SumOk 7850957 127373 2801 1 2801 1 := t420757_420772
private theorem t420772_420773 : SumOk 7849355 127399 2801 1 192 (-108033) := Fast.checkedFast (by decide +kernel)
private theorem t420773_420774 : SumOk 7849355 127399 2801 193 192 114109 := Fast.checkedFast (by decide +kernel)
private theorem t420774_420775 : SumOk 7849355 127399 2801 385 192 74585 := Fast.checkedFast (by decide +kernel)
private theorem t420773_420775 : SumOk 7849355 127399 2801 193 384 188694 := join (v:=7849355) (i:=127399) (s:=2801) (a:=193) (n:=192) (m:=192) (z:=114109) (w:=74585) t420773_420774 t420774_420775
private theorem t420772_420775 : SumOk 7849355 127399 2801 1 576 80661 := join (v:=7849355) (i:=127399) (s:=2801) (a:=1) (n:=192) (m:=384) (z:=(-108033)) (w:=188694) t420772_420773 t420773_420775
private theorem t420775_420776 : SumOk 7849355 127399 2801 577 192 (-79066) := Fast.checkedFast (by decide +kernel)
private theorem t420776_420777 : SumOk 7849355 127399 2801 769 192 36626 := Fast.checkedFast (by decide +kernel)
private theorem t420775_420777 : SumOk 7849355 127399 2801 577 384 (-42440) := join (v:=7849355) (i:=127399) (s:=2801) (a:=577) (n:=192) (m:=192) (z:=(-79066)) (w:=36626) t420775_420776 t420776_420777
private theorem t420777_420778 : SumOk 7849355 127399 2801 961 192 (-52381) := Fast.checkedFast (by decide +kernel)
private theorem t420778_420779 : SumOk 7849355 127399 2801 1153 192 23047 := Fast.checkedFast (by decide +kernel)
private theorem t420777_420779 : SumOk 7849355 127399 2801 961 384 (-29334) := join (v:=7849355) (i:=127399) (s:=2801) (a:=961) (n:=192) (m:=192) (z:=(-52381)) (w:=23047) t420777_420778 t420778_420779
private theorem t420775_420779 : SumOk 7849355 127399 2801 577 768 (-71774) := join (v:=7849355) (i:=127399) (s:=2801) (a:=577) (n:=384) (m:=384) (z:=(-42440)) (w:=(-29334)) t420775_420777 t420777_420779
private theorem t420772_420779 : SumOk 7849355 127399 2801 1 1344 8887 := join (v:=7849355) (i:=127399) (s:=2801) (a:=1) (n:=576) (m:=768) (z:=80661) (w:=(-71774)) t420772_420775 t420775_420779
private theorem t420779_420780 : SumOk 7849355 127399 2801 1345 192 (-874) := Fast.checkedFast (by decide +kernel)
private theorem t420780_420781 : SumOk 7849355 127399 2801 1537 192 (-13836) := Fast.checkedFast (by decide +kernel)
private theorem t420779_420781 : SumOk 7849355 127399 2801 1345 384 (-14710) := join (v:=7849355) (i:=127399) (s:=2801) (a:=1345) (n:=192) (m:=192) (z:=(-874)) (w:=(-13836)) t420779_420780 t420780_420781
private theorem t420781_420782 : SumOk 7849355 127399 2801 1729 192 2510 := Fast.checkedFast (by decide +kernel)
private theorem t420782_420783 : SumOk 7849355 127399 2801 1921 192 5381 := Fast.checkedFast (by decide +kernel)
private theorem t420781_420783 : SumOk 7849355 127399 2801 1729 384 7891 := join (v:=7849355) (i:=127399) (s:=2801) (a:=1729) (n:=192) (m:=192) (z:=2510) (w:=5381) t420781_420782 t420782_420783
private theorem t420779_420783 : SumOk 7849355 127399 2801 1345 768 (-6819) := join (v:=7849355) (i:=127399) (s:=2801) (a:=1345) (n:=384) (m:=384) (z:=(-14710)) (w:=7891) t420779_420781 t420781_420783
private theorem t420783_420784 : SumOk 7849355 127399 2801 2113 192 (-22) := Fast.checkedFast (by decide +kernel)
private theorem t420784_420785 : SumOk 7849355 127399 2801 2305 192 1243 := Fast.checkedFast (by decide +kernel)
private theorem t420783_420785 : SumOk 7849355 127399 2801 2113 384 1221 := join (v:=7849355) (i:=127399) (s:=2801) (a:=2113) (n:=192) (m:=192) (z:=(-22)) (w:=1243) t420783_420784 t420784_420785
private theorem t420785_420786 : SumOk 7849355 127399 2801 2497 192 683 := Fast.checkedFast (by decide +kernel)
private theorem t420786_420787 : SumOk 7849355 127399 2801 2689 113 (-3971) := Fast.checkedFast (by decide +kernel)
private theorem t420785_420787 : SumOk 7849355 127399 2801 2497 305 (-3288) := join (v:=7849355) (i:=127399) (s:=2801) (a:=2497) (n:=192) (m:=113) (z:=683) (w:=(-3971)) t420785_420786 t420786_420787
private theorem t420783_420787 : SumOk 7849355 127399 2801 2113 689 (-2067) := join (v:=7849355) (i:=127399) (s:=2801) (a:=2113) (n:=384) (m:=305) (z:=1221) (w:=(-3288)) t420783_420785 t420785_420787
private theorem t420779_420787 : SumOk 7849355 127399 2801 1345 1457 (-8886) := join (v:=7849355) (i:=127399) (s:=2801) (a:=1345) (n:=768) (m:=689) (z:=(-6819)) (w:=(-2067)) t420779_420783 t420783_420787
private theorem t420772_420787 : SumOk 7849355 127399 2801 1 2801 1 := join (v:=7849355) (i:=127399) (s:=2801) (a:=1) (n:=1344) (m:=1457) (z:=8887) (w:=(-8886)) t420772_420779 t420779_420787
public theorem p20 : SumOk 7849355 127399 2801 1 2801 1 := t420772_420787
private theorem t420787_420788 : SumOk 7849108 127403 2801 1 192 (-108032) := Fast.checkedFast (by decide +kernel)
private theorem t420788_420789 : SumOk 7849108 127403 2801 193 192 114090 := Fast.checkedFast (by decide +kernel)
private theorem t420789_420790 : SumOk 7849108 127403 2801 385 192 74584 := Fast.checkedFast (by decide +kernel)
private theorem t420788_420790 : SumOk 7849108 127403 2801 193 384 188674 := join (v:=7849108) (i:=127403) (s:=2801) (a:=193) (n:=192) (m:=192) (z:=114090) (w:=74584) t420788_420789 t420789_420790
private theorem t420787_420790 : SumOk 7849108 127403 2801 1 576 80642 := join (v:=7849108) (i:=127403) (s:=2801) (a:=1) (n:=192) (m:=384) (z:=(-108032)) (w:=188674) t420787_420788 t420788_420790
private theorem t420790_420791 : SumOk 7849108 127403 2801 577 192 (-79061) := Fast.checkedFast (by decide +kernel)
private theorem t420791_420792 : SumOk 7849108 127403 2801 769 192 36636 := Fast.checkedFast (by decide +kernel)
private theorem t420790_420792 : SumOk 7849108 127403 2801 577 384 (-42425) := join (v:=7849108) (i:=127403) (s:=2801) (a:=577) (n:=192) (m:=192) (z:=(-79061)) (w:=36636) t420790_420791 t420791_420792
private theorem t420792_420793 : SumOk 7849108 127403 2801 961 192 (-52386) := Fast.checkedFast (by decide +kernel)
private theorem t420793_420794 : SumOk 7849108 127403 2801 1153 192 23041 := Fast.checkedFast (by decide +kernel)
private theorem t420792_420794 : SumOk 7849108 127403 2801 961 384 (-29345) := join (v:=7849108) (i:=127403) (s:=2801) (a:=961) (n:=192) (m:=192) (z:=(-52386)) (w:=23041) t420792_420793 t420793_420794
private theorem t420790_420794 : SumOk 7849108 127403 2801 577 768 (-71770) := join (v:=7849108) (i:=127403) (s:=2801) (a:=577) (n:=384) (m:=384) (z:=(-42425)) (w:=(-29345)) t420790_420792 t420792_420794
private theorem t420787_420794 : SumOk 7849108 127403 2801 1 1344 8872 := join (v:=7849108) (i:=127403) (s:=2801) (a:=1) (n:=576) (m:=768) (z:=80642) (w:=(-71770)) t420787_420790 t420790_420794
private theorem t420794_420795 : SumOk 7849108 127403 2801 1345 192 (-863) := Fast.checkedFast (by decide +kernel)
private theorem t420795_420796 : SumOk 7849108 127403 2801 1537 192 (-13837) := Fast.checkedFast (by decide +kernel)
private theorem t420794_420796 : SumOk 7849108 127403 2801 1345 384 (-14700) := join (v:=7849108) (i:=127403) (s:=2801) (a:=1345) (n:=192) (m:=192) (z:=(-863)) (w:=(-13837)) t420794_420795 t420795_420796
private theorem t420796_420797 : SumOk 7849108 127403 2801 1729 192 2512 := Fast.checkedFast (by decide +kernel)
private theorem t420797_420798 : SumOk 7849108 127403 2801 1921 192 5382 := Fast.checkedFast (by decide +kernel)
private theorem t420796_420798 : SumOk 7849108 127403 2801 1729 384 7894 := join (v:=7849108) (i:=127403) (s:=2801) (a:=1729) (n:=192) (m:=192) (z:=2512) (w:=5382) t420796_420797 t420797_420798
private theorem t420794_420798 : SumOk 7849108 127403 2801 1345 768 (-6806) := join (v:=7849108) (i:=127403) (s:=2801) (a:=1345) (n:=384) (m:=384) (z:=(-14700)) (w:=7894) t420794_420796 t420796_420798
private theorem t420798_420799 : SumOk 7849108 127403 2801 2113 192 (-21) := Fast.checkedFast (by decide +kernel)
private theorem t420799_420800 : SumOk 7849108 127403 2801 2305 192 1246 := Fast.checkedFast (by decide +kernel)
private theorem t420798_420800 : SumOk 7849108 127403 2801 2113 384 1225 := join (v:=7849108) (i:=127403) (s:=2801) (a:=2113) (n:=192) (m:=192) (z:=(-21)) (w:=1246) t420798_420799 t420799_420800
private theorem t420800_420801 : SumOk 7849108 127403 2801 2497 192 681 := Fast.checkedFast (by decide +kernel)
private theorem t420801_420802 : SumOk 7849108 127403 2801 2689 113 (-3971) := Fast.checkedFast (by decide +kernel)
private theorem t420800_420802 : SumOk 7849108 127403 2801 2497 305 (-3290) := join (v:=7849108) (i:=127403) (s:=2801) (a:=2497) (n:=192) (m:=113) (z:=681) (w:=(-3971)) t420800_420801 t420801_420802
private theorem t420798_420802 : SumOk 7849108 127403 2801 2113 689 (-2065) := join (v:=7849108) (i:=127403) (s:=2801) (a:=2113) (n:=384) (m:=305) (z:=1225) (w:=(-3290)) t420798_420800 t420800_420802
private theorem t420794_420802 : SumOk 7849108 127403 2801 1345 1457 (-8871) := join (v:=7849108) (i:=127403) (s:=2801) (a:=1345) (n:=768) (m:=689) (z:=(-6806)) (w:=(-2065)) t420794_420798 t420798_420802
private theorem t420787_420802 : SumOk 7849108 127403 2801 1 2801 1 := join (v:=7849108) (i:=127403) (s:=2801) (a:=1) (n:=1344) (m:=1457) (z:=8872) (w:=(-8871)) t420787_420794 t420794_420802
public theorem p21 : SumOk 7849108 127403 2801 1 2801 1 := t420787_420802
private theorem t420802_420803 : SumOk 7847876 127423 2801 1 192 (-108032) := Fast.checkedFast (by decide +kernel)
private theorem t420803_420804 : SumOk 7847876 127423 2801 193 192 114049 := Fast.checkedFast (by decide +kernel)
private theorem t420804_420805 : SumOk 7847876 127423 2801 385 192 74571 := Fast.checkedFast (by decide +kernel)
private theorem t420803_420805 : SumOk 7847876 127423 2801 193 384 188620 := join (v:=7847876) (i:=127423) (s:=2801) (a:=193) (n:=192) (m:=192) (z:=114049) (w:=74571) t420803_420804 t420804_420805
private theorem t420802_420805 : SumOk 7847876 127423 2801 1 576 80588 := join (v:=7847876) (i:=127423) (s:=2801) (a:=1) (n:=192) (m:=384) (z:=(-108032)) (w:=188620) t420802_420803 t420803_420805
private theorem t420805_420806 : SumOk 7847876 127423 2801 577 192 (-79039) := Fast.checkedFast (by decide +kernel)
private theorem t420806_420807 : SumOk 7847876 127423 2801 769 192 36642 := Fast.checkedFast (by decide +kernel)
private theorem t420805_420807 : SumOk 7847876 127423 2801 577 384 (-42397) := join (v:=7847876) (i:=127423) (s:=2801) (a:=577) (n:=192) (m:=192) (z:=(-79039)) (w:=36642) t420805_420806 t420806_420807
private theorem t420807_420808 : SumOk 7847876 127423 2801 961 192 (-52372) := Fast.checkedFast (by decide +kernel)
private theorem t420808_420809 : SumOk 7847876 127423 2801 1153 192 23047 := Fast.checkedFast (by decide +kernel)
private theorem t420807_420809 : SumOk 7847876 127423 2801 961 384 (-29325) := join (v:=7847876) (i:=127423) (s:=2801) (a:=961) (n:=192) (m:=192) (z:=(-52372)) (w:=23047) t420807_420808 t420808_420809
private theorem t420805_420809 : SumOk 7847876 127423 2801 577 768 (-71722) := join (v:=7847876) (i:=127423) (s:=2801) (a:=577) (n:=384) (m:=384) (z:=(-42397)) (w:=(-29325)) t420805_420807 t420807_420809
private theorem t420802_420809 : SumOk 7847876 127423 2801 1 1344 8866 := join (v:=7847876) (i:=127423) (s:=2801) (a:=1) (n:=576) (m:=768) (z:=80588) (w:=(-71722)) t420802_420805 t420805_420809
private theorem t420809_420810 : SumOk 7847876 127423 2801 1345 192 (-862) := Fast.checkedFast (by decide +kernel)
private theorem t420810_420811 : SumOk 7847876 127423 2801 1537 192 (-13837) := Fast.checkedFast (by decide +kernel)
private theorem t420809_420811 : SumOk 7847876 127423 2801 1345 384 (-14699) := join (v:=7847876) (i:=127423) (s:=2801) (a:=1345) (n:=192) (m:=192) (z:=(-862)) (w:=(-13837)) t420809_420810 t420810_420811
private theorem t420811_420812 : SumOk 7847876 127423 2801 1729 192 2514 := Fast.checkedFast (by decide +kernel)
private theorem t420812_420813 : SumOk 7847876 127423 2801 1921 192 5399 := Fast.checkedFast (by decide +kernel)
private theorem t420811_420813 : SumOk 7847876 127423 2801 1729 384 7913 := join (v:=7847876) (i:=127423) (s:=2801) (a:=1729) (n:=192) (m:=192) (z:=2514) (w:=5399) t420811_420812 t420812_420813
private theorem t420809_420813 : SumOk 7847876 127423 2801 1345 768 (-6786) := join (v:=7847876) (i:=127423) (s:=2801) (a:=1345) (n:=384) (m:=384) (z:=(-14699)) (w:=7913) t420809_420811 t420811_420813
private theorem t420813_420814 : SumOk 7847876 127423 2801 2113 192 (-22) := Fast.checkedFast (by decide +kernel)
private theorem t420814_420815 : SumOk 7847876 127423 2801 2305 192 1228 := Fast.checkedFast (by decide +kernel)
private theorem t420813_420815 : SumOk 7847876 127423 2801 2113 384 1206 := join (v:=7847876) (i:=127423) (s:=2801) (a:=2113) (n:=192) (m:=192) (z:=(-22)) (w:=1228) t420813_420814 t420814_420815
private theorem t420815_420816 : SumOk 7847876 127423 2801 2497 192 671 := Fast.checkedFast (by decide +kernel)
private theorem t420816_420817 : SumOk 7847876 127423 2801 2689 113 (-3956) := Fast.checkedFast (by decide +kernel)
private theorem t420815_420817 : SumOk 7847876 127423 2801 2497 305 (-3285) := join (v:=7847876) (i:=127423) (s:=2801) (a:=2497) (n:=192) (m:=113) (z:=671) (w:=(-3956)) t420815_420816 t420816_420817
private theorem t420813_420817 : SumOk 7847876 127423 2801 2113 689 (-2079) := join (v:=7847876) (i:=127423) (s:=2801) (a:=2113) (n:=384) (m:=305) (z:=1206) (w:=(-3285)) t420813_420815 t420815_420817
private theorem t420809_420817 : SumOk 7847876 127423 2801 1345 1457 (-8865) := join (v:=7847876) (i:=127423) (s:=2801) (a:=1345) (n:=768) (m:=689) (z:=(-6786)) (w:=(-2079)) t420809_420813 t420813_420817
private theorem t420802_420817 : SumOk 7847876 127423 2801 1 2801 1 := join (v:=7847876) (i:=127423) (s:=2801) (a:=1) (n:=1344) (m:=1457) (z:=8866) (w:=(-8865)) t420802_420809 t420809_420817
public theorem p22 : SumOk 7847876 127423 2801 1 2801 1 := t420802_420817
private theorem t420817_420818 : SumOk 7846398 127447 2801 1 192 (-107987) := Fast.checkedFast (by decide +kernel)
private theorem t420818_420819 : SumOk 7846398 127447 2801 193 192 114049 := Fast.checkedFast (by decide +kernel)
private theorem t420819_420820 : SumOk 7846398 127447 2801 385 192 74540 := Fast.checkedFast (by decide +kernel)
private theorem t420818_420820 : SumOk 7846398 127447 2801 193 384 188589 := join (v:=7846398) (i:=127447) (s:=2801) (a:=193) (n:=192) (m:=192) (z:=114049) (w:=74540) t420818_420819 t420819_420820
private theorem t420817_420820 : SumOk 7846398 127447 2801 1 576 80602 := join (v:=7846398) (i:=127447) (s:=2801) (a:=1) (n:=192) (m:=384) (z:=(-107987)) (w:=188589) t420817_420818 t420818_420820
private theorem t420820_420821 : SumOk 7846398 127447 2801 577 192 (-79010) := Fast.checkedFast (by decide +kernel)
private theorem t420821_420822 : SumOk 7846398 127447 2801 769 192 36655 := Fast.checkedFast (by decide +kernel)
private theorem t420820_420822 : SumOk 7846398 127447 2801 577 384 (-42355) := join (v:=7846398) (i:=127447) (s:=2801) (a:=577) (n:=192) (m:=192) (z:=(-79010)) (w:=36655) t420820_420821 t420821_420822
private theorem t420822_420823 : SumOk 7846398 127447 2801 961 192 (-52362) := Fast.checkedFast (by decide +kernel)
private theorem t420823_420824 : SumOk 7846398 127447 2801 1153 192 23019 := Fast.checkedFast (by decide +kernel)
private theorem t420822_420824 : SumOk 7846398 127447 2801 961 384 (-29343) := join (v:=7846398) (i:=127447) (s:=2801) (a:=961) (n:=192) (m:=192) (z:=(-52362)) (w:=23019) t420822_420823 t420823_420824
private theorem t420820_420824 : SumOk 7846398 127447 2801 577 768 (-71698) := join (v:=7846398) (i:=127447) (s:=2801) (a:=577) (n:=384) (m:=384) (z:=(-42355)) (w:=(-29343)) t420820_420822 t420822_420824
private theorem t420817_420824 : SumOk 7846398 127447 2801 1 1344 8904 := join (v:=7846398) (i:=127447) (s:=2801) (a:=1) (n:=576) (m:=768) (z:=80602) (w:=(-71698)) t420817_420820 t420820_420824
private theorem t420824_420825 : SumOk 7846398 127447 2801 1345 192 (-863) := Fast.checkedFast (by decide +kernel)
private theorem t420825_420826 : SumOk 7846398 127447 2801 1537 192 (-13832) := Fast.checkedFast (by decide +kernel)
private theorem t420824_420826 : SumOk 7846398 127447 2801 1345 384 (-14695) := join (v:=7846398) (i:=127447) (s:=2801) (a:=1345) (n:=192) (m:=192) (z:=(-863)) (w:=(-13832)) t420824_420825 t420825_420826
private theorem t420826_420827 : SumOk 7846398 127447 2801 1729 192 2487 := Fast.checkedFast (by decide +kernel)
private theorem t420827_420828 : SumOk 7846398 127447 2801 1921 192 5375 := Fast.checkedFast (by decide +kernel)
private theorem t420826_420828 : SumOk 7846398 127447 2801 1729 384 7862 := join (v:=7846398) (i:=127447) (s:=2801) (a:=1729) (n:=192) (m:=192) (z:=2487) (w:=5375) t420826_420827 t420827_420828
private theorem t420824_420828 : SumOk 7846398 127447 2801 1345 768 (-6833) := join (v:=7846398) (i:=127447) (s:=2801) (a:=1345) (n:=384) (m:=384) (z:=(-14695)) (w:=7862) t420824_420826 t420826_420828
private theorem t420828_420829 : SumOk 7846398 127447 2801 2113 192 0 := Fast.checkedFast (by decide +kernel)
private theorem t420829_420830 : SumOk 7846398 127447 2801 2305 192 1230 := Fast.checkedFast (by decide +kernel)
private theorem t420828_420830 : SumOk 7846398 127447 2801 2113 384 1230 := join (v:=7846398) (i:=127447) (s:=2801) (a:=2113) (n:=192) (m:=192) (z:=0) (w:=1230) t420828_420829 t420829_420830
private theorem t420830_420831 : SumOk 7846398 127447 2801 2497 192 655 := Fast.checkedFast (by decide +kernel)
private theorem t420831_420832 : SumOk 7846398 127447 2801 2689 113 (-3955) := Fast.checkedFast (by decide +kernel)
private theorem t420830_420832 : SumOk 7846398 127447 2801 2497 305 (-3300) := join (v:=7846398) (i:=127447) (s:=2801) (a:=2497) (n:=192) (m:=113) (z:=655) (w:=(-3955)) t420830_420831 t420831_420832
private theorem t420828_420832 : SumOk 7846398 127447 2801 2113 689 (-2070) := join (v:=7846398) (i:=127447) (s:=2801) (a:=2113) (n:=384) (m:=305) (z:=1230) (w:=(-3300)) t420828_420830 t420830_420832
private theorem t420824_420832 : SumOk 7846398 127447 2801 1345 1457 (-8903) := join (v:=7846398) (i:=127447) (s:=2801) (a:=1345) (n:=768) (m:=689) (z:=(-6833)) (w:=(-2070)) t420824_420828 t420828_420832
private theorem t420817_420832 : SumOk 7846398 127447 2801 1 2801 1 := join (v:=7846398) (i:=127447) (s:=2801) (a:=1) (n:=1344) (m:=1457) (z:=8904) (w:=(-8903)) t420817_420824 t420824_420832
public theorem p23 : SumOk 7846398 127447 2801 1 2801 1 := t420817_420832
private theorem t420832_420833 : SumOk 7846029 127453 2801 1 192 (-107999) := Fast.checkedFast (by decide +kernel)
private theorem t420833_420834 : SumOk 7846029 127453 2801 193 192 114054 := Fast.checkedFast (by decide +kernel)
private theorem t420834_420835 : SumOk 7846029 127453 2801 385 192 74527 := Fast.checkedFast (by decide +kernel)
private theorem t420833_420835 : SumOk 7846029 127453 2801 193 384 188581 := join (v:=7846029) (i:=127453) (s:=2801) (a:=193) (n:=192) (m:=192) (z:=114054) (w:=74527) t420833_420834 t420834_420835
private theorem t420832_420835 : SumOk 7846029 127453 2801 1 576 80582 := join (v:=7846029) (i:=127453) (s:=2801) (a:=1) (n:=192) (m:=384) (z:=(-107999)) (w:=188581) t420832_420833 t420833_420835
private theorem t420835_420836 : SumOk 7846029 127453 2801 577 192 (-79010) := Fast.checkedFast (by decide +kernel)
private theorem t420836_420837 : SumOk 7846029 127453 2801 769 192 36662 := Fast.checkedFast (by decide +kernel)
private theorem t420835_420837 : SumOk 7846029 127453 2801 577 384 (-42348) := join (v:=7846029) (i:=127453) (s:=2801) (a:=577) (n:=192) (m:=192) (z:=(-79010)) (w:=36662) t420835_420836 t420836_420837
private theorem t420837_420838 : SumOk 7846029 127453 2801 961 192 (-52357) := Fast.checkedFast (by decide +kernel)
private theorem t420838_420839 : SumOk 7846029 127453 2801 1153 192 23019 := Fast.checkedFast (by decide +kernel)
private theorem t420837_420839 : SumOk 7846029 127453 2801 961 384 (-29338) := join (v:=7846029) (i:=127453) (s:=2801) (a:=961) (n:=192) (m:=192) (z:=(-52357)) (w:=23019) t420837_420838 t420838_420839
private theorem t420835_420839 : SumOk 7846029 127453 2801 577 768 (-71686) := join (v:=7846029) (i:=127453) (s:=2801) (a:=577) (n:=384) (m:=384) (z:=(-42348)) (w:=(-29338)) t420835_420837 t420837_420839
private theorem t420832_420839 : SumOk 7846029 127453 2801 1 1344 8896 := join (v:=7846029) (i:=127453) (s:=2801) (a:=1) (n:=576) (m:=768) (z:=80582) (w:=(-71686)) t420832_420835 t420835_420839
private theorem t420839_420840 : SumOk 7846029 127453 2801 1345 192 (-864) := Fast.checkedFast (by decide +kernel)
private theorem t420840_420841 : SumOk 7846029 127453 2801 1537 192 (-13828) := Fast.checkedFast (by decide +kernel)
private theorem t420839_420841 : SumOk 7846029 127453 2801 1345 384 (-14692) := join (v:=7846029) (i:=127453) (s:=2801) (a:=1345) (n:=192) (m:=192) (z:=(-864)) (w:=(-13828)) t420839_420840 t420840_420841
private theorem t420841_420842 : SumOk 7846029 127453 2801 1729 192 2483 := Fast.checkedFast (by decide +kernel)
private theorem t420842_420843 : SumOk 7846029 127453 2801 1921 192 5374 := Fast.checkedFast (by decide +kernel)
private theorem t420841_420843 : SumOk 7846029 127453 2801 1729 384 7857 := join (v:=7846029) (i:=127453) (s:=2801) (a:=1729) (n:=192) (m:=192) (z:=2483) (w:=5374) t420841_420842 t420842_420843
private theorem t420839_420843 : SumOk 7846029 127453 2801 1345 768 (-6835) := join (v:=7846029) (i:=127453) (s:=2801) (a:=1345) (n:=384) (m:=384) (z:=(-14692)) (w:=7857) t420839_420841 t420841_420843
private theorem t420843_420844 : SumOk 7846029 127453 2801 2113 192 2 := Fast.checkedFast (by decide +kernel)
private theorem t420844_420845 : SumOk 7846029 127453 2801 2305 192 1231 := Fast.checkedFast (by decide +kernel)
private theorem t420843_420845 : SumOk 7846029 127453 2801 2113 384 1233 := join (v:=7846029) (i:=127453) (s:=2801) (a:=2113) (n:=192) (m:=192) (z:=2) (w:=1231) t420843_420844 t420844_420845
private theorem t420845_420846 : SumOk 7846029 127453 2801 2497 192 656 := Fast.checkedFast (by decide +kernel)
private theorem t420846_420847 : SumOk 7846029 127453 2801 2689 113 (-3949) := Fast.checkedFast (by decide +kernel)
private theorem t420845_420847 : SumOk 7846029 127453 2801 2497 305 (-3293) := join (v:=7846029) (i:=127453) (s:=2801) (a:=2497) (n:=192) (m:=113) (z:=656) (w:=(-3949)) t420845_420846 t420846_420847
private theorem t420843_420847 : SumOk 7846029 127453 2801 2113 689 (-2060) := join (v:=7846029) (i:=127453) (s:=2801) (a:=2113) (n:=384) (m:=305) (z:=1233) (w:=(-3293)) t420843_420845 t420845_420847
private theorem t420839_420847 : SumOk 7846029 127453 2801 1345 1457 (-8895) := join (v:=7846029) (i:=127453) (s:=2801) (a:=1345) (n:=768) (m:=689) (z:=(-6835)) (w:=(-2060)) t420839_420843 t420843_420847
private theorem t420832_420847 : SumOk 7846029 127453 2801 1 2801 1 := join (v:=7846029) (i:=127453) (s:=2801) (a:=1) (n:=1344) (m:=1457) (z:=8896) (w:=(-8895)) t420832_420839 t420839_420847
public theorem p24 : SumOk 7846029 127453 2801 1 2801 1 := t420832_420847
private theorem t420847_420848 : SumOk 7844306 127481 2800 1 192 (-108022) := Fast.checkedFast (by decide +kernel)
private theorem t420848_420849 : SumOk 7844306 127481 2800 193 192 114079 := Fast.checkedFast (by decide +kernel)
private theorem t420849_420850 : SumOk 7844306 127481 2800 385 192 74525 := Fast.checkedFast (by decide +kernel)
private theorem t420848_420850 : SumOk 7844306 127481 2800 193 384 188604 := join (v:=7844306) (i:=127481) (s:=2800) (a:=193) (n:=192) (m:=192) (z:=114079) (w:=74525) t420848_420849 t420849_420850
private theorem t420847_420850 : SumOk 7844306 127481 2800 1 576 80582 := join (v:=7844306) (i:=127481) (s:=2800) (a:=1) (n:=192) (m:=384) (z:=(-108022)) (w:=188604) t420847_420848 t420848_420850
private theorem t420850_420851 : SumOk 7844306 127481 2800 577 192 (-78991) := Fast.checkedFast (by decide +kernel)
private theorem t420851_420852 : SumOk 7844306 127481 2800 769 192 36628 := Fast.checkedFast (by decide +kernel)
private theorem t420850_420852 : SumOk 7844306 127481 2800 577 384 (-42363) := join (v:=7844306) (i:=127481) (s:=2800) (a:=577) (n:=192) (m:=192) (z:=(-78991)) (w:=36628) t420850_420851 t420851_420852
private theorem t420852_420853 : SumOk 7844306 127481 2800 961 192 (-52375) := Fast.checkedFast (by decide +kernel)
private theorem t420853_420854 : SumOk 7844306 127481 2800 1153 192 23027 := Fast.checkedFast (by decide +kernel)
private theorem t420852_420854 : SumOk 7844306 127481 2800 961 384 (-29348) := join (v:=7844306) (i:=127481) (s:=2800) (a:=961) (n:=192) (m:=192) (z:=(-52375)) (w:=23027) t420852_420853 t420853_420854
private theorem t420850_420854 : SumOk 7844306 127481 2800 577 768 (-71711) := join (v:=7844306) (i:=127481) (s:=2800) (a:=577) (n:=384) (m:=384) (z:=(-42363)) (w:=(-29348)) t420850_420852 t420852_420854
private theorem t420847_420854 : SumOk 7844306 127481 2800 1 1344 8871 := join (v:=7844306) (i:=127481) (s:=2800) (a:=1) (n:=576) (m:=768) (z:=80582) (w:=(-71711)) t420847_420850 t420850_420854
private theorem t420854_420855 : SumOk 7844306 127481 2800 1345 192 (-867) := Fast.checkedFast (by decide +kernel)
private theorem t420855_420856 : SumOk 7844306 127481 2800 1537 192 (-13825) := Fast.checkedFast (by decide +kernel)
private theorem t420854_420856 : SumOk 7844306 127481 2800 1345 384 (-14692) := join (v:=7844306) (i:=127481) (s:=2800) (a:=1345) (n:=192) (m:=192) (z:=(-867)) (w:=(-13825)) t420854_420855 t420855_420856
private theorem t420856_420857 : SumOk 7844306 127481 2800 1729 192 2495 := Fast.checkedFast (by decide +kernel)
private theorem t420857_420858 : SumOk 7844306 127481 2800 1921 192 5401 := Fast.checkedFast (by decide +kernel)
private theorem t420856_420858 : SumOk 7844306 127481 2800 1729 384 7896 := join (v:=7844306) (i:=127481) (s:=2800) (a:=1729) (n:=192) (m:=192) (z:=2495) (w:=5401) t420856_420857 t420857_420858
private theorem t420854_420858 : SumOk 7844306 127481 2800 1345 768 (-6796) := join (v:=7844306) (i:=127481) (s:=2800) (a:=1345) (n:=384) (m:=384) (z:=(-14692)) (w:=7896) t420854_420856 t420856_420858
private theorem t420858_420859 : SumOk 7844306 127481 2800 2113 192 5 := Fast.checkedFast (by decide +kernel)
private theorem t420859_420860 : SumOk 7844306 127481 2800 2305 192 1217 := Fast.checkedFast (by decide +kernel)
private theorem t420858_420860 : SumOk 7844306 127481 2800 2113 384 1222 := join (v:=7844306) (i:=127481) (s:=2800) (a:=2113) (n:=192) (m:=192) (z:=5) (w:=1217) t420858_420859 t420859_420860
private theorem t420860_420861 : SumOk 7844306 127481 2800 2497 192 636 := Fast.checkedFast (by decide +kernel)
private theorem t420861_420862 : SumOk 7844306 127481 2800 2689 112 (-3932) := Fast.checkedFast (by decide +kernel)
private theorem t420860_420862 : SumOk 7844306 127481 2800 2497 304 (-3296) := join (v:=7844306) (i:=127481) (s:=2800) (a:=2497) (n:=192) (m:=112) (z:=636) (w:=(-3932)) t420860_420861 t420861_420862
private theorem t420858_420862 : SumOk 7844306 127481 2800 2113 688 (-2074) := join (v:=7844306) (i:=127481) (s:=2800) (a:=2113) (n:=384) (m:=304) (z:=1222) (w:=(-3296)) t420858_420860 t420860_420862
private theorem t420854_420862 : SumOk 7844306 127481 2800 1345 1456 (-8870) := join (v:=7844306) (i:=127481) (s:=2800) (a:=1345) (n:=768) (m:=688) (z:=(-6796)) (w:=(-2074)) t420854_420858 t420858_420862
private theorem t420847_420862 : SumOk 7844306 127481 2800 1 2800 1 := join (v:=7844306) (i:=127481) (s:=2800) (a:=1) (n:=1344) (m:=1456) (z:=8871) (w:=(-8870)) t420847_420854 t420854_420862
public theorem p25 : SumOk 7844306 127481 2800 1 2800 1 := t420847_420862
private theorem t420862_420863 : SumOk 7843937 127487 2800 1 192 (-108000) := Fast.checkedFast (by decide +kernel)
private theorem t420863_420864 : SumOk 7843937 127487 2800 193 192 114036 := Fast.checkedFast (by decide +kernel)
private theorem t420862_420864 : SumOk 7843937 127487 2800 1 384 6036 := join (v:=7843937) (i:=127487) (s:=2800) (a:=1) (n:=192) (m:=192) (z:=(-108000)) (w:=114036) t420862_420863 t420863_420864
public theorem p26 : SumOk 7843937 127487 2800 1 384 6036 := t420862_420864
end ButheNumeric.SparseBlock1095
