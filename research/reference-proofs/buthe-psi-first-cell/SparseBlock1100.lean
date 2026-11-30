module
public import FastNumeric
namespace ButheNumeric.SparseBlock1100
private theorem t422400_422401 : SumOk 7775868 128603 2788 1537 192 (-13673) := Fast.checkedFast (by decide +kernel)
private theorem t422401_422402 : SumOk 7775868 128603 2788 1729 192 2304 := Fast.checkedFast (by decide +kernel)
private theorem t422402_422403 : SumOk 7775868 128603 2788 1921 192 5366 := Fast.checkedFast (by decide +kernel)
private theorem t422401_422403 : SumOk 7775868 128603 2788 1729 384 7670 := join (v:=7775868) (i:=128603) (s:=2788) (a:=1729) (n:=192) (m:=192) (z:=2304) (w:=5366) t422401_422402 t422402_422403
private theorem t422400_422403 : SumOk 7775868 128603 2788 1537 576 (-6003) := join (v:=7775868) (i:=128603) (s:=2788) (a:=1537) (n:=192) (m:=384) (z:=(-13673)) (w:=7670) t422400_422401 t422401_422403
private theorem t422403_422404 : SumOk 7775868 128603 2788 2113 192 454 := Fast.checkedFast (by decide +kernel)
private theorem t422404_422405 : SumOk 7775868 128603 2788 2305 192 1054 := Fast.checkedFast (by decide +kernel)
private theorem t422403_422405 : SumOk 7775868 128603 2788 2113 384 1508 := join (v:=7775868) (i:=128603) (s:=2788) (a:=2113) (n:=192) (m:=192) (z:=454) (w:=1054) t422403_422404 t422404_422405
private theorem t422405_422406 : SumOk 7775868 128603 2788 2497 192 79 := Fast.checkedFast (by decide +kernel)
private theorem t422406_422407 : SumOk 7775868 128603 2788 2689 100 (-3486) := Fast.checkedFast (by decide +kernel)
private theorem t422405_422407 : SumOk 7775868 128603 2788 2497 292 (-3407) := join (v:=7775868) (i:=128603) (s:=2788) (a:=2497) (n:=192) (m:=100) (z:=79) (w:=(-3486)) t422405_422406 t422406_422407
private theorem t422403_422407 : SumOk 7775868 128603 2788 2113 676 (-1899) := join (v:=7775868) (i:=128603) (s:=2788) (a:=2113) (n:=384) (m:=292) (z:=1508) (w:=(-3407)) t422403_422405 t422405_422407
private theorem t422400_422407 : SumOk 7775868 128603 2788 1537 1252 (-7902) := join (v:=7775868) (i:=128603) (s:=2788) (a:=1537) (n:=576) (m:=676) (z:=(-6003)) (w:=(-1899)) t422400_422403 t422403_422407
public theorem p0 : SumOk 7775868 128603 2788 1537 1252 (-7902) := t422400_422407
private theorem t422407_422408 : SumOk 7774780 128621 2788 1 192 (-106959) := Fast.checkedFast (by decide +kernel)
private theorem t422408_422409 : SumOk 7774780 128621 2788 193 192 113053 := Fast.checkedFast (by decide +kernel)
private theorem t422409_422410 : SumOk 7774780 128621 2788 385 192 73729 := Fast.checkedFast (by decide +kernel)
private theorem t422408_422410 : SumOk 7774780 128621 2788 193 384 186782 := join (v:=7774780) (i:=128621) (s:=2788) (a:=193) (n:=192) (m:=192) (z:=113053) (w:=73729) t422408_422409 t422409_422410
private theorem t422407_422410 : SumOk 7774780 128621 2788 1 576 79823 := join (v:=7774780) (i:=128621) (s:=2788) (a:=1) (n:=192) (m:=384) (z:=(-106959)) (w:=186782) t422407_422408 t422408_422410
private theorem t422410_422411 : SumOk 7774780 128621 2788 577 192 (-78350) := Fast.checkedFast (by decide +kernel)
private theorem t422411_422412 : SumOk 7774780 128621 2788 769 192 36493 := Fast.checkedFast (by decide +kernel)
private theorem t422410_422412 : SumOk 7774780 128621 2788 577 384 (-41857) := join (v:=7774780) (i:=128621) (s:=2788) (a:=577) (n:=192) (m:=192) (z:=(-78350)) (w:=36493) t422410_422411 t422411_422412
private theorem t422412_422413 : SumOk 7774780 128621 2788 961 192 (-52081) := Fast.checkedFast (by decide +kernel)
private theorem t422413_422414 : SumOk 7774780 128621 2788 1153 192 22967 := Fast.checkedFast (by decide +kernel)
private theorem t422412_422414 : SumOk 7774780 128621 2788 961 384 (-29114) := join (v:=7774780) (i:=128621) (s:=2788) (a:=961) (n:=192) (m:=192) (z:=(-52081)) (w:=22967) t422412_422413 t422413_422414
private theorem t422410_422414 : SumOk 7774780 128621 2788 577 768 (-70971) := join (v:=7774780) (i:=128621) (s:=2788) (a:=577) (n:=384) (m:=384) (z:=(-41857)) (w:=(-29114)) t422410_422412 t422412_422414
private theorem t422407_422414 : SumOk 7774780 128621 2788 1 1344 8852 := join (v:=7774780) (i:=128621) (s:=2788) (a:=1) (n:=576) (m:=768) (z:=79823) (w:=(-70971)) t422407_422410 t422410_422414
private theorem t422414_422415 : SumOk 7774780 128621 2788 1345 192 (-935) := Fast.checkedFast (by decide +kernel)
private theorem t422415_422416 : SumOk 7774780 128621 2788 1537 192 (-13678) := Fast.checkedFast (by decide +kernel)
private theorem t422414_422416 : SumOk 7774780 128621 2788 1345 384 (-14613) := join (v:=7774780) (i:=128621) (s:=2788) (a:=1345) (n:=192) (m:=192) (z:=(-935)) (w:=(-13678)) t422414_422415 t422415_422416
private theorem t422416_422417 : SumOk 7774780 128621 2788 1729 192 2281 := Fast.checkedFast (by decide +kernel)
private theorem t422417_422418 : SumOk 7774780 128621 2788 1921 192 5360 := Fast.checkedFast (by decide +kernel)
private theorem t422416_422418 : SumOk 7774780 128621 2788 1729 384 7641 := join (v:=7774780) (i:=128621) (s:=2788) (a:=1729) (n:=192) (m:=192) (z:=2281) (w:=5360) t422416_422417 t422417_422418
private theorem t422414_422418 : SumOk 7774780 128621 2788 1345 768 (-6972) := join (v:=7774780) (i:=128621) (s:=2788) (a:=1345) (n:=384) (m:=384) (z:=(-14613)) (w:=7641) t422414_422416 t422416_422418
private theorem t422418_422419 : SumOk 7774780 128621 2788 2113 192 475 := Fast.checkedFast (by decide +kernel)
private theorem t422419_422420 : SumOk 7774780 128621 2788 2305 192 1051 := Fast.checkedFast (by decide +kernel)
private theorem t422418_422420 : SumOk 7774780 128621 2788 2113 384 1526 := join (v:=7774780) (i:=128621) (s:=2788) (a:=2113) (n:=192) (m:=192) (z:=475) (w:=1051) t422418_422419 t422419_422420
private theorem t422420_422421 : SumOk 7774780 128621 2788 2497 192 70 := Fast.checkedFast (by decide +kernel)
private theorem t422421_422422 : SumOk 7774780 128621 2788 2689 100 (-3475) := Fast.checkedFast (by decide +kernel)
private theorem t422420_422422 : SumOk 7774780 128621 2788 2497 292 (-3405) := join (v:=7774780) (i:=128621) (s:=2788) (a:=2497) (n:=192) (m:=100) (z:=70) (w:=(-3475)) t422420_422421 t422421_422422
private theorem t422418_422422 : SumOk 7774780 128621 2788 2113 676 (-1879) := join (v:=7774780) (i:=128621) (s:=2788) (a:=2113) (n:=384) (m:=292) (z:=1526) (w:=(-3405)) t422418_422420 t422420_422422
private theorem t422414_422422 : SumOk 7774780 128621 2788 1345 1444 (-8851) := join (v:=7774780) (i:=128621) (s:=2788) (a:=1345) (n:=768) (m:=676) (z:=(-6972)) (w:=(-1879)) t422414_422418 t422418_422422
private theorem t422407_422422 : SumOk 7774780 128621 2788 1 2788 1 := join (v:=7774780) (i:=128621) (s:=2788) (a:=1) (n:=1344) (m:=1444) (z:=8852) (w:=(-8851)) t422407_422414 t422414_422422
public theorem p1 : SumOk 7774780 128621 2788 1 2788 1 := t422407_422422
private theorem t422422_422423 : SumOk 7774296 128629 2788 1 192 (-106935) := Fast.checkedFast (by decide +kernel)
private theorem t422423_422424 : SumOk 7774296 128629 2788 193 192 113011 := Fast.checkedFast (by decide +kernel)
private theorem t422424_422425 : SumOk 7774296 128629 2788 385 192 73717 := Fast.checkedFast (by decide +kernel)
private theorem t422423_422425 : SumOk 7774296 128629 2788 193 384 186728 := join (v:=7774296) (i:=128629) (s:=2788) (a:=193) (n:=192) (m:=192) (z:=113011) (w:=73717) t422423_422424 t422424_422425
private theorem t422422_422425 : SumOk 7774296 128629 2788 1 576 79793 := join (v:=7774296) (i:=128629) (s:=2788) (a:=1) (n:=192) (m:=384) (z:=(-106935)) (w:=186728) t422422_422423 t422423_422425
private theorem t422425_422426 : SumOk 7774296 128629 2788 577 192 (-78339) := Fast.checkedFast (by decide +kernel)
private theorem t422426_422427 : SumOk 7774296 128629 2788 769 192 36490 := Fast.checkedFast (by decide +kernel)
private theorem t422425_422427 : SumOk 7774296 128629 2788 577 384 (-41849) := join (v:=7774296) (i:=128629) (s:=2788) (a:=577) (n:=192) (m:=192) (z:=(-78339)) (w:=36490) t422425_422426 t422426_422427
private theorem t422427_422428 : SumOk 7774296 128629 2788 961 192 (-52056) := Fast.checkedFast (by decide +kernel)
private theorem t422428_422429 : SumOk 7774296 128629 2788 1153 192 22957 := Fast.checkedFast (by decide +kernel)
private theorem t422427_422429 : SumOk 7774296 128629 2788 961 384 (-29099) := join (v:=7774296) (i:=128629) (s:=2788) (a:=961) (n:=192) (m:=192) (z:=(-52056)) (w:=22957) t422427_422428 t422428_422429
private theorem t422425_422429 : SumOk 7774296 128629 2788 577 768 (-70948) := join (v:=7774296) (i:=128629) (s:=2788) (a:=577) (n:=384) (m:=384) (z:=(-41849)) (w:=(-29099)) t422425_422427 t422427_422429
private theorem t422422_422429 : SumOk 7774296 128629 2788 1 1344 8845 := join (v:=7774296) (i:=128629) (s:=2788) (a:=1) (n:=576) (m:=768) (z:=79793) (w:=(-70948)) t422422_422425 t422425_422429
private theorem t422429_422430 : SumOk 7774296 128629 2788 1345 192 (-943) := Fast.checkedFast (by decide +kernel)
private theorem t422430_422431 : SumOk 7774296 128629 2788 1537 192 (-13671) := Fast.checkedFast (by decide +kernel)
private theorem t422429_422431 : SumOk 7774296 128629 2788 1345 384 (-14614) := join (v:=7774296) (i:=128629) (s:=2788) (a:=1345) (n:=192) (m:=192) (z:=(-943)) (w:=(-13671)) t422429_422430 t422430_422431
private theorem t422431_422432 : SumOk 7774296 128629 2788 1729 192 2287 := Fast.checkedFast (by decide +kernel)
private theorem t422432_422433 : SumOk 7774296 128629 2788 1921 192 5353 := Fast.checkedFast (by decide +kernel)
private theorem t422431_422433 : SumOk 7774296 128629 2788 1729 384 7640 := join (v:=7774296) (i:=128629) (s:=2788) (a:=1729) (n:=192) (m:=192) (z:=2287) (w:=5353) t422431_422432 t422432_422433
private theorem t422429_422433 : SumOk 7774296 128629 2788 1345 768 (-6974) := join (v:=7774296) (i:=128629) (s:=2788) (a:=1345) (n:=384) (m:=384) (z:=(-14614)) (w:=7640) t422429_422431 t422431_422433
private theorem t422433_422434 : SumOk 7774296 128629 2788 2113 192 475 := Fast.checkedFast (by decide +kernel)
private theorem t422434_422435 : SumOk 7774296 128629 2788 2305 192 1054 := Fast.checkedFast (by decide +kernel)
private theorem t422433_422435 : SumOk 7774296 128629 2788 2113 384 1529 := join (v:=7774296) (i:=128629) (s:=2788) (a:=2113) (n:=192) (m:=192) (z:=475) (w:=1054) t422433_422434 t422434_422435
private theorem t422435_422436 : SumOk 7774296 128629 2788 2497 192 69 := Fast.checkedFast (by decide +kernel)
private theorem t422436_422437 : SumOk 7774296 128629 2788 2689 100 (-3468) := Fast.checkedFast (by decide +kernel)
private theorem t422435_422437 : SumOk 7774296 128629 2788 2497 292 (-3399) := join (v:=7774296) (i:=128629) (s:=2788) (a:=2497) (n:=192) (m:=100) (z:=69) (w:=(-3468)) t422435_422436 t422436_422437
private theorem t422433_422437 : SumOk 7774296 128629 2788 2113 676 (-1870) := join (v:=7774296) (i:=128629) (s:=2788) (a:=2113) (n:=384) (m:=292) (z:=1529) (w:=(-3399)) t422433_422435 t422435_422437
private theorem t422429_422437 : SumOk 7774296 128629 2788 1345 1444 (-8844) := join (v:=7774296) (i:=128629) (s:=2788) (a:=1345) (n:=768) (m:=676) (z:=(-6974)) (w:=(-1870)) t422429_422433 t422433_422437
private theorem t422422_422437 : SumOk 7774296 128629 2788 1 2788 1 := join (v:=7774296) (i:=128629) (s:=2788) (a:=1) (n:=1344) (m:=1444) (z:=8845) (w:=(-8844)) t422422_422429 t422429_422437
public theorem p2 : SumOk 7774296 128629 2788 1 2788 1 := t422422_422437
private theorem t422437_422438 : SumOk 7772604 128657 2787 1 192 (-106891) := Fast.checkedFast (by decide +kernel)
private theorem t422438_422439 : SumOk 7772604 128657 2787 193 192 112971 := Fast.checkedFast (by decide +kernel)
private theorem t422439_422440 : SumOk 7772604 128657 2787 385 192 73705 := Fast.checkedFast (by decide +kernel)
private theorem t422438_422440 : SumOk 7772604 128657 2787 193 384 186676 := join (v:=7772604) (i:=128657) (s:=2787) (a:=193) (n:=192) (m:=192) (z:=112971) (w:=73705) t422438_422439 t422439_422440
private theorem t422437_422440 : SumOk 7772604 128657 2787 1 576 79785 := join (v:=7772604) (i:=128657) (s:=2787) (a:=1) (n:=192) (m:=384) (z:=(-106891)) (w:=186676) t422437_422438 t422438_422440
private theorem t422440_422441 : SumOk 7772604 128657 2787 577 192 (-78320) := Fast.checkedFast (by decide +kernel)
private theorem t422441_422442 : SumOk 7772604 128657 2787 769 192 36491 := Fast.checkedFast (by decide +kernel)
private theorem t422440_422442 : SumOk 7772604 128657 2787 577 384 (-41829) := join (v:=7772604) (i:=128657) (s:=2787) (a:=577) (n:=192) (m:=192) (z:=(-78320)) (w:=36491) t422440_422441 t422441_422442
private theorem t422442_422443 : SumOk 7772604 128657 2787 961 192 (-52058) := Fast.checkedFast (by decide +kernel)
private theorem t422443_422444 : SumOk 7772604 128657 2787 1153 192 22964 := Fast.checkedFast (by decide +kernel)
private theorem t422442_422444 : SumOk 7772604 128657 2787 961 384 (-29094) := join (v:=7772604) (i:=128657) (s:=2787) (a:=961) (n:=192) (m:=192) (z:=(-52058)) (w:=22964) t422442_422443 t422443_422444
private theorem t422440_422444 : SumOk 7772604 128657 2787 577 768 (-70923) := join (v:=7772604) (i:=128657) (s:=2787) (a:=577) (n:=384) (m:=384) (z:=(-41829)) (w:=(-29094)) t422440_422442 t422442_422444
private theorem t422437_422444 : SumOk 7772604 128657 2787 1 1344 8862 := join (v:=7772604) (i:=128657) (s:=2787) (a:=1) (n:=576) (m:=768) (z:=79785) (w:=(-70923)) t422437_422440 t422440_422444
private theorem t422444_422445 : SumOk 7772604 128657 2787 1345 192 (-950) := Fast.checkedFast (by decide +kernel)
private theorem t422445_422446 : SumOk 7772604 128657 2787 1537 192 (-13669) := Fast.checkedFast (by decide +kernel)
private theorem t422444_422446 : SumOk 7772604 128657 2787 1345 384 (-14619) := join (v:=7772604) (i:=128657) (s:=2787) (a:=1345) (n:=192) (m:=192) (z:=(-950)) (w:=(-13669)) t422444_422445 t422445_422446
private theorem t422446_422447 : SumOk 7772604 128657 2787 1729 192 2278 := Fast.checkedFast (by decide +kernel)
private theorem t422447_422448 : SumOk 7772604 128657 2787 1921 192 5361 := Fast.checkedFast (by decide +kernel)
private theorem t422446_422448 : SumOk 7772604 128657 2787 1729 384 7639 := join (v:=7772604) (i:=128657) (s:=2787) (a:=1729) (n:=192) (m:=192) (z:=2278) (w:=5361) t422446_422447 t422447_422448
private theorem t422444_422448 : SumOk 7772604 128657 2787 1345 768 (-6980) := join (v:=7772604) (i:=128657) (s:=2787) (a:=1345) (n:=384) (m:=384) (z:=(-14619)) (w:=7639) t422444_422446 t422446_422448
private theorem t422448_422449 : SumOk 7772604 128657 2787 2113 192 478 := Fast.checkedFast (by decide +kernel)
private theorem t422449_422450 : SumOk 7772604 128657 2787 2305 192 1043 := Fast.checkedFast (by decide +kernel)
private theorem t422448_422450 : SumOk 7772604 128657 2787 2113 384 1521 := join (v:=7772604) (i:=128657) (s:=2787) (a:=2113) (n:=192) (m:=192) (z:=478) (w:=1043) t422448_422449 t422449_422450
private theorem t422450_422451 : SumOk 7772604 128657 2787 2497 192 52 := Fast.checkedFast (by decide +kernel)
private theorem t422451_422452 : SumOk 7772604 128657 2787 2689 99 (-3454) := Fast.checkedFast (by decide +kernel)
private theorem t422450_422452 : SumOk 7772604 128657 2787 2497 291 (-3402) := join (v:=7772604) (i:=128657) (s:=2787) (a:=2497) (n:=192) (m:=99) (z:=52) (w:=(-3454)) t422450_422451 t422451_422452
private theorem t422448_422452 : SumOk 7772604 128657 2787 2113 675 (-1881) := join (v:=7772604) (i:=128657) (s:=2787) (a:=2113) (n:=384) (m:=291) (z:=1521) (w:=(-3402)) t422448_422450 t422450_422452
private theorem t422444_422452 : SumOk 7772604 128657 2787 1345 1443 (-8861) := join (v:=7772604) (i:=128657) (s:=2787) (a:=1345) (n:=768) (m:=675) (z:=(-6980)) (w:=(-1881)) t422444_422448 t422448_422452
private theorem t422437_422452 : SumOk 7772604 128657 2787 1 2787 1 := join (v:=7772604) (i:=128657) (s:=2787) (a:=1) (n:=1344) (m:=1443) (z:=8862) (w:=(-8861)) t422437_422444 t422444_422452
public theorem p3 : SumOk 7772604 128657 2787 1 2787 1 := t422437_422452
private theorem t422452_422453 : SumOk 7772483 128659 2787 1 192 (-106890) := Fast.checkedFast (by decide +kernel)
private theorem t422453_422454 : SumOk 7772483 128659 2787 193 192 112971 := Fast.checkedFast (by decide +kernel)
private theorem t422454_422455 : SumOk 7772483 128659 2787 385 192 73701 := Fast.checkedFast (by decide +kernel)
private theorem t422453_422455 : SumOk 7772483 128659 2787 193 384 186672 := join (v:=7772483) (i:=128659) (s:=2787) (a:=193) (n:=192) (m:=192) (z:=112971) (w:=73701) t422453_422454 t422454_422455
private theorem t422452_422455 : SumOk 7772483 128659 2787 1 576 79782 := join (v:=7772483) (i:=128659) (s:=2787) (a:=1) (n:=192) (m:=384) (z:=(-106890)) (w:=186672) t422452_422453 t422453_422455
private theorem t422455_422456 : SumOk 7772483 128659 2787 577 192 (-78322) := Fast.checkedFast (by decide +kernel)
private theorem t422456_422457 : SumOk 7772483 128659 2787 769 192 36481 := Fast.checkedFast (by decide +kernel)
private theorem t422455_422457 : SumOk 7772483 128659 2787 577 384 (-41841) := join (v:=7772483) (i:=128659) (s:=2787) (a:=577) (n:=192) (m:=192) (z:=(-78322)) (w:=36481) t422455_422456 t422456_422457
private theorem t422457_422458 : SumOk 7772483 128659 2787 961 192 (-52056) := Fast.checkedFast (by decide +kernel)
private theorem t422458_422459 : SumOk 7772483 128659 2787 1153 192 22959 := Fast.checkedFast (by decide +kernel)
private theorem t422457_422459 : SumOk 7772483 128659 2787 961 384 (-29097) := join (v:=7772483) (i:=128659) (s:=2787) (a:=961) (n:=192) (m:=192) (z:=(-52056)) (w:=22959) t422457_422458 t422458_422459
private theorem t422455_422459 : SumOk 7772483 128659 2787 577 768 (-70938) := join (v:=7772483) (i:=128659) (s:=2787) (a:=577) (n:=384) (m:=384) (z:=(-41841)) (w:=(-29097)) t422455_422457 t422457_422459
private theorem t422452_422459 : SumOk 7772483 128659 2787 1 1344 8844 := join (v:=7772483) (i:=128659) (s:=2787) (a:=1) (n:=576) (m:=768) (z:=79782) (w:=(-70938)) t422452_422455 t422455_422459
private theorem t422459_422460 : SumOk 7772483 128659 2787 1345 192 (-948) := Fast.checkedFast (by decide +kernel)
private theorem t422460_422461 : SumOk 7772483 128659 2787 1537 192 (-13658) := Fast.checkedFast (by decide +kernel)
private theorem t422459_422461 : SumOk 7772483 128659 2787 1345 384 (-14606) := join (v:=7772483) (i:=128659) (s:=2787) (a:=1345) (n:=192) (m:=192) (z:=(-948)) (w:=(-13658)) t422459_422460 t422460_422461
private theorem t422461_422462 : SumOk 7772483 128659 2787 1729 192 2282 := Fast.checkedFast (by decide +kernel)
private theorem t422462_422463 : SumOk 7772483 128659 2787 1921 192 5366 := Fast.checkedFast (by decide +kernel)
private theorem t422461_422463 : SumOk 7772483 128659 2787 1729 384 7648 := join (v:=7772483) (i:=128659) (s:=2787) (a:=1729) (n:=192) (m:=192) (z:=2282) (w:=5366) t422461_422462 t422462_422463
private theorem t422459_422463 : SumOk 7772483 128659 2787 1345 768 (-6958) := join (v:=7772483) (i:=128659) (s:=2787) (a:=1345) (n:=384) (m:=384) (z:=(-14606)) (w:=7648) t422459_422461 t422461_422463
private theorem t422463_422464 : SumOk 7772483 128659 2787 2113 192 476 := Fast.checkedFast (by decide +kernel)
private theorem t422464_422465 : SumOk 7772483 128659 2787 2305 192 1044 := Fast.checkedFast (by decide +kernel)
private theorem t422463_422465 : SumOk 7772483 128659 2787 2113 384 1520 := join (v:=7772483) (i:=128659) (s:=2787) (a:=2113) (n:=192) (m:=192) (z:=476) (w:=1044) t422463_422464 t422464_422465
private theorem t422465_422466 : SumOk 7772483 128659 2787 2497 192 50 := Fast.checkedFast (by decide +kernel)
private theorem t422466_422467 : SumOk 7772483 128659 2787 2689 99 (-3455) := Fast.checkedFast (by decide +kernel)
private theorem t422465_422467 : SumOk 7772483 128659 2787 2497 291 (-3405) := join (v:=7772483) (i:=128659) (s:=2787) (a:=2497) (n:=192) (m:=99) (z:=50) (w:=(-3455)) t422465_422466 t422466_422467
private theorem t422463_422467 : SumOk 7772483 128659 2787 2113 675 (-1885) := join (v:=7772483) (i:=128659) (s:=2787) (a:=2113) (n:=384) (m:=291) (z:=1520) (w:=(-3405)) t422463_422465 t422465_422467
private theorem t422459_422467 : SumOk 7772483 128659 2787 1345 1443 (-8843) := join (v:=7772483) (i:=128659) (s:=2787) (a:=1345) (n:=768) (m:=675) (z:=(-6958)) (w:=(-1885)) t422459_422463 t422463_422467
private theorem t422452_422467 : SumOk 7772483 128659 2787 1 2787 1 := join (v:=7772483) (i:=128659) (s:=2787) (a:=1) (n:=1344) (m:=1443) (z:=8844) (w:=(-8843)) t422452_422459 t422459_422467
public theorem p4 : SumOk 7772483 128659 2787 1 2787 1 := t422452_422467
private theorem t422467_422468 : SumOk 7772242 128663 2787 1 192 (-106883) := Fast.checkedFast (by decide +kernel)
private theorem t422468_422469 : SumOk 7772242 128663 2787 193 192 112963 := Fast.checkedFast (by decide +kernel)
private theorem t422469_422470 : SumOk 7772242 128663 2787 385 192 73692 := Fast.checkedFast (by decide +kernel)
private theorem t422468_422470 : SumOk 7772242 128663 2787 193 384 186655 := join (v:=7772242) (i:=128663) (s:=2787) (a:=193) (n:=192) (m:=192) (z:=112963) (w:=73692) t422468_422469 t422469_422470
private theorem t422467_422470 : SumOk 7772242 128663 2787 1 576 79772 := join (v:=7772242) (i:=128663) (s:=2787) (a:=1) (n:=192) (m:=384) (z:=(-106883)) (w:=186655) t422467_422468 t422468_422470
private theorem t422470_422471 : SumOk 7772242 128663 2787 577 192 (-78324) := Fast.checkedFast (by decide +kernel)
private theorem t422471_422472 : SumOk 7772242 128663 2787 769 192 36478 := Fast.checkedFast (by decide +kernel)
private theorem t422470_422472 : SumOk 7772242 128663 2787 577 384 (-41846) := join (v:=7772242) (i:=128663) (s:=2787) (a:=577) (n:=192) (m:=192) (z:=(-78324)) (w:=36478) t422470_422471 t422471_422472
private theorem t422472_422473 : SumOk 7772242 128663 2787 961 192 (-52055) := Fast.checkedFast (by decide +kernel)
private theorem t422473_422474 : SumOk 7772242 128663 2787 1153 192 22965 := Fast.checkedFast (by decide +kernel)
private theorem t422472_422474 : SumOk 7772242 128663 2787 961 384 (-29090) := join (v:=7772242) (i:=128663) (s:=2787) (a:=961) (n:=192) (m:=192) (z:=(-52055)) (w:=22965) t422472_422473 t422473_422474
private theorem t422470_422474 : SumOk 7772242 128663 2787 577 768 (-70936) := join (v:=7772242) (i:=128663) (s:=2787) (a:=577) (n:=384) (m:=384) (z:=(-41846)) (w:=(-29090)) t422470_422472 t422472_422474
private theorem t422467_422474 : SumOk 7772242 128663 2787 1 1344 8836 := join (v:=7772242) (i:=128663) (s:=2787) (a:=1) (n:=576) (m:=768) (z:=79772) (w:=(-70936)) t422467_422470 t422470_422474
private theorem t422474_422475 : SumOk 7772242 128663 2787 1345 192 (-948) := Fast.checkedFast (by decide +kernel)
private theorem t422475_422476 : SumOk 7772242 128663 2787 1537 192 (-13649) := Fast.checkedFast (by decide +kernel)
private theorem t422474_422476 : SumOk 7772242 128663 2787 1345 384 (-14597) := join (v:=7772242) (i:=128663) (s:=2787) (a:=1345) (n:=192) (m:=192) (z:=(-948)) (w:=(-13649)) t422474_422475 t422475_422476
private theorem t422476_422477 : SumOk 7772242 128663 2787 1729 192 2283 := Fast.checkedFast (by decide +kernel)
private theorem t422477_422478 : SumOk 7772242 128663 2787 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t422476_422478 : SumOk 7772242 128663 2787 1729 384 7650 := join (v:=7772242) (i:=128663) (s:=2787) (a:=1729) (n:=192) (m:=192) (z:=2283) (w:=5367) t422476_422477 t422477_422478
private theorem t422474_422478 : SumOk 7772242 128663 2787 1345 768 (-6947) := join (v:=7772242) (i:=128663) (s:=2787) (a:=1345) (n:=384) (m:=384) (z:=(-14597)) (w:=7650) t422474_422476 t422476_422478
private theorem t422478_422479 : SumOk 7772242 128663 2787 2113 192 475 := Fast.checkedFast (by decide +kernel)
private theorem t422479_422480 : SumOk 7772242 128663 2787 2305 192 1043 := Fast.checkedFast (by decide +kernel)
private theorem t422478_422480 : SumOk 7772242 128663 2787 2113 384 1518 := join (v:=7772242) (i:=128663) (s:=2787) (a:=2113) (n:=192) (m:=192) (z:=475) (w:=1043) t422478_422479 t422479_422480
private theorem t422480_422481 : SumOk 7772242 128663 2787 2497 192 47 := Fast.checkedFast (by decide +kernel)
private theorem t422481_422482 : SumOk 7772242 128663 2787 2689 99 (-3453) := Fast.checkedFast (by decide +kernel)
private theorem t422480_422482 : SumOk 7772242 128663 2787 2497 291 (-3406) := join (v:=7772242) (i:=128663) (s:=2787) (a:=2497) (n:=192) (m:=99) (z:=47) (w:=(-3453)) t422480_422481 t422481_422482
private theorem t422478_422482 : SumOk 7772242 128663 2787 2113 675 (-1888) := join (v:=7772242) (i:=128663) (s:=2787) (a:=2113) (n:=384) (m:=291) (z:=1518) (w:=(-3406)) t422478_422480 t422480_422482
private theorem t422474_422482 : SumOk 7772242 128663 2787 1345 1443 (-8835) := join (v:=7772242) (i:=128663) (s:=2787) (a:=1345) (n:=768) (m:=675) (z:=(-6947)) (w:=(-1888)) t422474_422478 t422478_422482
private theorem t422467_422482 : SumOk 7772242 128663 2787 1 2787 1 := join (v:=7772242) (i:=128663) (s:=2787) (a:=1) (n:=1344) (m:=1443) (z:=8836) (w:=(-8835)) t422467_422474 t422474_422482
public theorem p5 : SumOk 7772242 128663 2787 1 2787 1 := t422467_422482
private theorem t422482_422483 : SumOk 7771879 128669 2787 1 192 (-106876) := Fast.checkedFast (by decide +kernel)
private theorem t422483_422484 : SumOk 7771879 128669 2787 193 192 112965 := Fast.checkedFast (by decide +kernel)
private theorem t422484_422485 : SumOk 7771879 128669 2787 385 192 73696 := Fast.checkedFast (by decide +kernel)
private theorem t422483_422485 : SumOk 7771879 128669 2787 193 384 186661 := join (v:=7771879) (i:=128669) (s:=2787) (a:=193) (n:=192) (m:=192) (z:=112965) (w:=73696) t422483_422484 t422484_422485
private theorem t422482_422485 : SumOk 7771879 128669 2787 1 576 79785 := join (v:=7771879) (i:=128669) (s:=2787) (a:=1) (n:=192) (m:=384) (z:=(-106876)) (w:=186661) t422482_422483 t422483_422485
private theorem t422485_422486 : SumOk 7771879 128669 2787 577 192 (-78322) := Fast.checkedFast (by decide +kernel)
private theorem t422486_422487 : SumOk 7771879 128669 2787 769 192 36485 := Fast.checkedFast (by decide +kernel)
private theorem t422485_422487 : SumOk 7771879 128669 2787 577 384 (-41837) := join (v:=7771879) (i:=128669) (s:=2787) (a:=577) (n:=192) (m:=192) (z:=(-78322)) (w:=36485) t422485_422486 t422486_422487
private theorem t422487_422488 : SumOk 7771879 128669 2787 961 192 (-52065) := Fast.checkedFast (by decide +kernel)
private theorem t422488_422489 : SumOk 7771879 128669 2787 1153 192 22958 := Fast.checkedFast (by decide +kernel)
private theorem t422487_422489 : SumOk 7771879 128669 2787 961 384 (-29107) := join (v:=7771879) (i:=128669) (s:=2787) (a:=961) (n:=192) (m:=192) (z:=(-52065)) (w:=22958) t422487_422488 t422488_422489
private theorem t422485_422489 : SumOk 7771879 128669 2787 577 768 (-70944) := join (v:=7771879) (i:=128669) (s:=2787) (a:=577) (n:=384) (m:=384) (z:=(-41837)) (w:=(-29107)) t422485_422487 t422487_422489
private theorem t422482_422489 : SumOk 7771879 128669 2787 1 1344 8841 := join (v:=7771879) (i:=128669) (s:=2787) (a:=1) (n:=576) (m:=768) (z:=79785) (w:=(-70944)) t422482_422485 t422485_422489
private theorem t422489_422490 : SumOk 7771879 128669 2787 1345 192 (-943) := Fast.checkedFast (by decide +kernel)
private theorem t422490_422491 : SumOk 7771879 128669 2787 1537 192 (-13663) := Fast.checkedFast (by decide +kernel)
private theorem t422489_422491 : SumOk 7771879 128669 2787 1345 384 (-14606) := join (v:=7771879) (i:=128669) (s:=2787) (a:=1345) (n:=192) (m:=192) (z:=(-943)) (w:=(-13663)) t422489_422490 t422490_422491
private theorem t422491_422492 : SumOk 7771879 128669 2787 1729 192 2278 := Fast.checkedFast (by decide +kernel)
private theorem t422492_422493 : SumOk 7771879 128669 2787 1921 192 5372 := Fast.checkedFast (by decide +kernel)
private theorem t422491_422493 : SumOk 7771879 128669 2787 1729 384 7650 := join (v:=7771879) (i:=128669) (s:=2787) (a:=1729) (n:=192) (m:=192) (z:=2278) (w:=5372) t422491_422492 t422492_422493
private theorem t422489_422493 : SumOk 7771879 128669 2787 1345 768 (-6956) := join (v:=7771879) (i:=128669) (s:=2787) (a:=1345) (n:=384) (m:=384) (z:=(-14606)) (w:=7650) t422489_422491 t422491_422493
private theorem t422493_422494 : SumOk 7771879 128669 2787 2113 192 476 := Fast.checkedFast (by decide +kernel)
private theorem t422494_422495 : SumOk 7771879 128669 2787 2305 192 1053 := Fast.checkedFast (by decide +kernel)
private theorem t422493_422495 : SumOk 7771879 128669 2787 2113 384 1529 := join (v:=7771879) (i:=128669) (s:=2787) (a:=2113) (n:=192) (m:=192) (z:=476) (w:=1053) t422493_422494 t422494_422495
private theorem t422495_422496 : SumOk 7771879 128669 2787 2497 192 43 := Fast.checkedFast (by decide +kernel)
private theorem t422496_422497 : SumOk 7771879 128669 2787 2689 99 (-3456) := Fast.checkedFast (by decide +kernel)
private theorem t422495_422497 : SumOk 7771879 128669 2787 2497 291 (-3413) := join (v:=7771879) (i:=128669) (s:=2787) (a:=2497) (n:=192) (m:=99) (z:=43) (w:=(-3456)) t422495_422496 t422496_422497
private theorem t422493_422497 : SumOk 7771879 128669 2787 2113 675 (-1884) := join (v:=7771879) (i:=128669) (s:=2787) (a:=2113) (n:=384) (m:=291) (z:=1529) (w:=(-3413)) t422493_422495 t422495_422497
private theorem t422489_422497 : SumOk 7771879 128669 2787 1345 1443 (-8840) := join (v:=7771879) (i:=128669) (s:=2787) (a:=1345) (n:=768) (m:=675) (z:=(-6956)) (w:=(-1884)) t422489_422493 t422493_422497
private theorem t422482_422497 : SumOk 7771879 128669 2787 1 2787 1 := join (v:=7771879) (i:=128669) (s:=2787) (a:=1) (n:=1344) (m:=1443) (z:=8841) (w:=(-8840)) t422482_422489 t422489_422497
public theorem p6 : SumOk 7771879 128669 2787 1 2787 1 := t422482_422497
private theorem t422497_422498 : SumOk 7771396 128677 2787 1 192 (-106830) := Fast.checkedFast (by decide +kernel)
private theorem t422498_422499 : SumOk 7771396 128677 2787 193 192 112913 := Fast.checkedFast (by decide +kernel)
private theorem t422499_422500 : SumOk 7771396 128677 2787 385 192 73697 := Fast.checkedFast (by decide +kernel)
private theorem t422498_422500 : SumOk 7771396 128677 2787 193 384 186610 := join (v:=7771396) (i:=128677) (s:=2787) (a:=193) (n:=192) (m:=192) (z:=112913) (w:=73697) t422498_422499 t422499_422500
private theorem t422497_422500 : SumOk 7771396 128677 2787 1 576 79780 := join (v:=7771396) (i:=128677) (s:=2787) (a:=1) (n:=192) (m:=384) (z:=(-106830)) (w:=186610) t422497_422498 t422498_422500
private theorem t422500_422501 : SumOk 7771396 128677 2787 577 192 (-78317) := Fast.checkedFast (by decide +kernel)
private theorem t422501_422502 : SumOk 7771396 128677 2787 769 192 36467 := Fast.checkedFast (by decide +kernel)
private theorem t422500_422502 : SumOk 7771396 128677 2787 577 384 (-41850) := join (v:=7771396) (i:=128677) (s:=2787) (a:=577) (n:=192) (m:=192) (z:=(-78317)) (w:=36467) t422500_422501 t422501_422502
private theorem t422502_422503 : SumOk 7771396 128677 2787 961 192 (-52053) := Fast.checkedFast (by decide +kernel)
private theorem t422503_422504 : SumOk 7771396 128677 2787 1153 192 22960 := Fast.checkedFast (by decide +kernel)
private theorem t422502_422504 : SumOk 7771396 128677 2787 961 384 (-29093) := join (v:=7771396) (i:=128677) (s:=2787) (a:=961) (n:=192) (m:=192) (z:=(-52053)) (w:=22960) t422502_422503 t422503_422504
private theorem t422500_422504 : SumOk 7771396 128677 2787 577 768 (-70943) := join (v:=7771396) (i:=128677) (s:=2787) (a:=577) (n:=384) (m:=384) (z:=(-41850)) (w:=(-29093)) t422500_422502 t422502_422504
private theorem t422497_422504 : SumOk 7771396 128677 2787 1 1344 8837 := join (v:=7771396) (i:=128677) (s:=2787) (a:=1) (n:=576) (m:=768) (z:=79780) (w:=(-70943)) t422497_422500 t422500_422504
private theorem t422504_422505 : SumOk 7771396 128677 2787 1345 192 (-951) := Fast.checkedFast (by decide +kernel)
private theorem t422505_422506 : SumOk 7771396 128677 2787 1537 192 (-13665) := Fast.checkedFast (by decide +kernel)
private theorem t422504_422506 : SumOk 7771396 128677 2787 1345 384 (-14616) := join (v:=7771396) (i:=128677) (s:=2787) (a:=1345) (n:=192) (m:=192) (z:=(-951)) (w:=(-13665)) t422504_422505 t422505_422506
private theorem t422506_422507 : SumOk 7771396 128677 2787 1729 192 2287 := Fast.checkedFast (by decide +kernel)
private theorem t422507_422508 : SumOk 7771396 128677 2787 1921 192 5365 := Fast.checkedFast (by decide +kernel)
private theorem t422506_422508 : SumOk 7771396 128677 2787 1729 384 7652 := join (v:=7771396) (i:=128677) (s:=2787) (a:=1729) (n:=192) (m:=192) (z:=2287) (w:=5365) t422506_422507 t422507_422508
private theorem t422504_422508 : SumOk 7771396 128677 2787 1345 768 (-6964) := join (v:=7771396) (i:=128677) (s:=2787) (a:=1345) (n:=384) (m:=384) (z:=(-14616)) (w:=7652) t422504_422506 t422506_422508
private theorem t422508_422509 : SumOk 7771396 128677 2787 2113 192 489 := Fast.checkedFast (by decide +kernel)
private theorem t422509_422510 : SumOk 7771396 128677 2787 2305 192 1048 := Fast.checkedFast (by decide +kernel)
private theorem t422508_422510 : SumOk 7771396 128677 2787 2113 384 1537 := join (v:=7771396) (i:=128677) (s:=2787) (a:=2113) (n:=192) (m:=192) (z:=489) (w:=1048) t422508_422509 t422509_422510
private theorem t422510_422511 : SumOk 7771396 128677 2787 2497 192 42 := Fast.checkedFast (by decide +kernel)
private theorem t422511_422512 : SumOk 7771396 128677 2787 2689 99 (-3451) := Fast.checkedFast (by decide +kernel)
private theorem t422510_422512 : SumOk 7771396 128677 2787 2497 291 (-3409) := join (v:=7771396) (i:=128677) (s:=2787) (a:=2497) (n:=192) (m:=99) (z:=42) (w:=(-3451)) t422510_422511 t422511_422512
private theorem t422508_422512 : SumOk 7771396 128677 2787 2113 675 (-1872) := join (v:=7771396) (i:=128677) (s:=2787) (a:=2113) (n:=384) (m:=291) (z:=1537) (w:=(-3409)) t422508_422510 t422510_422512
private theorem t422504_422512 : SumOk 7771396 128677 2787 1345 1443 (-8836) := join (v:=7771396) (i:=128677) (s:=2787) (a:=1345) (n:=768) (m:=675) (z:=(-6964)) (w:=(-1872)) t422504_422508 t422508_422512
private theorem t422497_422512 : SumOk 7771396 128677 2787 1 2787 1 := join (v:=7771396) (i:=128677) (s:=2787) (a:=1) (n:=1344) (m:=1443) (z:=8837) (w:=(-8836)) t422497_422504 t422504_422512
public theorem p7 : SumOk 7771396 128677 2787 1 2787 1 := t422497_422512
private theorem t422512_422513 : SumOk 7771034 128683 2787 1 192 (-106832) := Fast.checkedFast (by decide +kernel)
private theorem t422513_422514 : SumOk 7771034 128683 2787 193 192 112922 := Fast.checkedFast (by decide +kernel)
private theorem t422514_422515 : SumOk 7771034 128683 2787 385 192 73699 := Fast.checkedFast (by decide +kernel)
private theorem t422513_422515 : SumOk 7771034 128683 2787 193 384 186621 := join (v:=7771034) (i:=128683) (s:=2787) (a:=193) (n:=192) (m:=192) (z:=112922) (w:=73699) t422513_422514 t422514_422515
private theorem t422512_422515 : SumOk 7771034 128683 2787 1 576 79789 := join (v:=7771034) (i:=128683) (s:=2787) (a:=1) (n:=192) (m:=384) (z:=(-106832)) (w:=186621) t422512_422513 t422513_422515
private theorem t422515_422516 : SumOk 7771034 128683 2787 577 192 (-78326) := Fast.checkedFast (by decide +kernel)
private theorem t422516_422517 : SumOk 7771034 128683 2787 769 192 36472 := Fast.checkedFast (by decide +kernel)
private theorem t422515_422517 : SumOk 7771034 128683 2787 577 384 (-41854) := join (v:=7771034) (i:=128683) (s:=2787) (a:=577) (n:=192) (m:=192) (z:=(-78326)) (w:=36472) t422515_422516 t422516_422517
private theorem t422517_422518 : SumOk 7771034 128683 2787 961 192 (-52056) := Fast.checkedFast (by decide +kernel)
private theorem t422518_422519 : SumOk 7771034 128683 2787 1153 192 22967 := Fast.checkedFast (by decide +kernel)
private theorem t422517_422519 : SumOk 7771034 128683 2787 961 384 (-29089) := join (v:=7771034) (i:=128683) (s:=2787) (a:=961) (n:=192) (m:=192) (z:=(-52056)) (w:=22967) t422517_422518 t422518_422519
private theorem t422515_422519 : SumOk 7771034 128683 2787 577 768 (-70943) := join (v:=7771034) (i:=128683) (s:=2787) (a:=577) (n:=384) (m:=384) (z:=(-41854)) (w:=(-29089)) t422515_422517 t422517_422519
private theorem t422512_422519 : SumOk 7771034 128683 2787 1 1344 8846 := join (v:=7771034) (i:=128683) (s:=2787) (a:=1) (n:=576) (m:=768) (z:=79789) (w:=(-70943)) t422512_422515 t422515_422519
private theorem t422519_422520 : SumOk 7771034 128683 2787 1345 192 (-957) := Fast.checkedFast (by decide +kernel)
private theorem t422520_422521 : SumOk 7771034 128683 2787 1537 192 (-13664) := Fast.checkedFast (by decide +kernel)
private theorem t422519_422521 : SumOk 7771034 128683 2787 1345 384 (-14621) := join (v:=7771034) (i:=128683) (s:=2787) (a:=1345) (n:=192) (m:=192) (z:=(-957)) (w:=(-13664)) t422519_422520 t422520_422521
private theorem t422521_422522 : SumOk 7771034 128683 2787 1729 192 2279 := Fast.checkedFast (by decide +kernel)
private theorem t422522_422523 : SumOk 7771034 128683 2787 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t422521_422523 : SumOk 7771034 128683 2787 1729 384 7646 := join (v:=7771034) (i:=128683) (s:=2787) (a:=1729) (n:=192) (m:=192) (z:=2279) (w:=5367) t422521_422522 t422522_422523
private theorem t422519_422523 : SumOk 7771034 128683 2787 1345 768 (-6975) := join (v:=7771034) (i:=128683) (s:=2787) (a:=1345) (n:=384) (m:=384) (z:=(-14621)) (w:=7646) t422519_422521 t422521_422523
private theorem t422523_422524 : SumOk 7771034 128683 2787 2113 192 493 := Fast.checkedFast (by decide +kernel)
private theorem t422524_422525 : SumOk 7771034 128683 2787 2305 192 1048 := Fast.checkedFast (by decide +kernel)
private theorem t422523_422525 : SumOk 7771034 128683 2787 2113 384 1541 := join (v:=7771034) (i:=128683) (s:=2787) (a:=2113) (n:=192) (m:=192) (z:=493) (w:=1048) t422523_422524 t422524_422525
private theorem t422525_422526 : SumOk 7771034 128683 2787 2497 192 40 := Fast.checkedFast (by decide +kernel)
private theorem t422526_422527 : SumOk 7771034 128683 2787 2689 99 (-3451) := Fast.checkedFast (by decide +kernel)
private theorem t422525_422527 : SumOk 7771034 128683 2787 2497 291 (-3411) := join (v:=7771034) (i:=128683) (s:=2787) (a:=2497) (n:=192) (m:=99) (z:=40) (w:=(-3451)) t422525_422526 t422526_422527
private theorem t422523_422527 : SumOk 7771034 128683 2787 2113 675 (-1870) := join (v:=7771034) (i:=128683) (s:=2787) (a:=2113) (n:=384) (m:=291) (z:=1541) (w:=(-3411)) t422523_422525 t422525_422527
private theorem t422519_422527 : SumOk 7771034 128683 2787 1345 1443 (-8845) := join (v:=7771034) (i:=128683) (s:=2787) (a:=1345) (n:=768) (m:=675) (z:=(-6975)) (w:=(-1870)) t422519_422523 t422523_422527
private theorem t422512_422527 : SumOk 7771034 128683 2787 1 2787 1 := join (v:=7771034) (i:=128683) (s:=2787) (a:=1) (n:=1344) (m:=1443) (z:=8846) (w:=(-8845)) t422512_422519 t422519_422527
public theorem p8 : SumOk 7771034 128683 2787 1 2787 1 := t422512_422527
private theorem t422527_422528 : SumOk 7770430 128693 2787 1 192 (-106812) := Fast.checkedFast (by decide +kernel)
private theorem t422528_422529 : SumOk 7770430 128693 2787 193 192 112907 := Fast.checkedFast (by decide +kernel)
private theorem t422529_422530 : SumOk 7770430 128693 2787 385 192 73689 := Fast.checkedFast (by decide +kernel)
private theorem t422528_422530 : SumOk 7770430 128693 2787 193 384 186596 := join (v:=7770430) (i:=128693) (s:=2787) (a:=193) (n:=192) (m:=192) (z:=112907) (w:=73689) t422528_422529 t422529_422530
private theorem t422527_422530 : SumOk 7770430 128693 2787 1 576 79784 := join (v:=7770430) (i:=128693) (s:=2787) (a:=1) (n:=192) (m:=384) (z:=(-106812)) (w:=186596) t422527_422528 t422528_422530
private theorem t422530_422531 : SumOk 7770430 128693 2787 577 192 (-78308) := Fast.checkedFast (by decide +kernel)
private theorem t422531_422532 : SumOk 7770430 128693 2787 769 192 36475 := Fast.checkedFast (by decide +kernel)
private theorem t422530_422532 : SumOk 7770430 128693 2787 577 384 (-41833) := join (v:=7770430) (i:=128693) (s:=2787) (a:=577) (n:=192) (m:=192) (z:=(-78308)) (w:=36475) t422530_422531 t422531_422532
private theorem t422532_422533 : SumOk 7770430 128693 2787 961 192 (-52045) := Fast.checkedFast (by decide +kernel)
private theorem t422533_422534 : SumOk 7770430 128693 2787 1153 192 22963 := Fast.checkedFast (by decide +kernel)
private theorem t422532_422534 : SumOk 7770430 128693 2787 961 384 (-29082) := join (v:=7770430) (i:=128693) (s:=2787) (a:=961) (n:=192) (m:=192) (z:=(-52045)) (w:=22963) t422532_422533 t422533_422534
private theorem t422530_422534 : SumOk 7770430 128693 2787 577 768 (-70915) := join (v:=7770430) (i:=128693) (s:=2787) (a:=577) (n:=384) (m:=384) (z:=(-41833)) (w:=(-29082)) t422530_422532 t422532_422534
private theorem t422527_422534 : SumOk 7770430 128693 2787 1 1344 8869 := join (v:=7770430) (i:=128693) (s:=2787) (a:=1) (n:=576) (m:=768) (z:=79784) (w:=(-70915)) t422527_422530 t422530_422534
private theorem t422534_422535 : SumOk 7770430 128693 2787 1345 192 (-945) := Fast.checkedFast (by decide +kernel)
private theorem t422535_422536 : SumOk 7770430 128693 2787 1537 192 (-13660) := Fast.checkedFast (by decide +kernel)
private theorem t422534_422536 : SumOk 7770430 128693 2787 1345 384 (-14605) := join (v:=7770430) (i:=128693) (s:=2787) (a:=1345) (n:=192) (m:=192) (z:=(-945)) (w:=(-13660)) t422534_422535 t422535_422536
private theorem t422536_422537 : SumOk 7770430 128693 2787 1729 192 2272 := Fast.checkedFast (by decide +kernel)
private theorem t422537_422538 : SumOk 7770430 128693 2787 1921 192 5352 := Fast.checkedFast (by decide +kernel)
private theorem t422536_422538 : SumOk 7770430 128693 2787 1729 384 7624 := join (v:=7770430) (i:=128693) (s:=2787) (a:=1729) (n:=192) (m:=192) (z:=2272) (w:=5352) t422536_422537 t422537_422538
private theorem t422534_422538 : SumOk 7770430 128693 2787 1345 768 (-6981) := join (v:=7770430) (i:=128693) (s:=2787) (a:=1345) (n:=384) (m:=384) (z:=(-14605)) (w:=7624) t422534_422536 t422536_422538
private theorem t422538_422539 : SumOk 7770430 128693 2787 2113 192 496 := Fast.checkedFast (by decide +kernel)
private theorem t422539_422540 : SumOk 7770430 128693 2787 2305 192 1034 := Fast.checkedFast (by decide +kernel)
private theorem t422538_422540 : SumOk 7770430 128693 2787 2113 384 1530 := join (v:=7770430) (i:=128693) (s:=2787) (a:=2113) (n:=192) (m:=192) (z:=496) (w:=1034) t422538_422539 t422539_422540
private theorem t422540_422541 : SumOk 7770430 128693 2787 2497 192 29 := Fast.checkedFast (by decide +kernel)
private theorem t422541_422542 : SumOk 7770430 128693 2787 2689 99 (-3446) := Fast.checkedFast (by decide +kernel)
private theorem t422540_422542 : SumOk 7770430 128693 2787 2497 291 (-3417) := join (v:=7770430) (i:=128693) (s:=2787) (a:=2497) (n:=192) (m:=99) (z:=29) (w:=(-3446)) t422540_422541 t422541_422542
private theorem t422538_422542 : SumOk 7770430 128693 2787 2113 675 (-1887) := join (v:=7770430) (i:=128693) (s:=2787) (a:=2113) (n:=384) (m:=291) (z:=1530) (w:=(-3417)) t422538_422540 t422540_422542
private theorem t422534_422542 : SumOk 7770430 128693 2787 1345 1443 (-8868) := join (v:=7770430) (i:=128693) (s:=2787) (a:=1345) (n:=768) (m:=675) (z:=(-6981)) (w:=(-1887)) t422534_422538 t422538_422542
private theorem t422527_422542 : SumOk 7770430 128693 2787 1 2787 1 := join (v:=7770430) (i:=128693) (s:=2787) (a:=1) (n:=1344) (m:=1443) (z:=8869) (w:=(-8868)) t422527_422534 t422534_422542
public theorem p9 : SumOk 7770430 128693 2787 1 2787 1 := t422527_422542
private theorem t422542_422543 : SumOk 7768981 128717 2787 1 192 (-106817) := Fast.checkedFast (by decide +kernel)
private theorem t422543_422544 : SumOk 7768981 128717 2787 193 192 112926 := Fast.checkedFast (by decide +kernel)
private theorem t422544_422545 : SumOk 7768981 128717 2787 385 192 73663 := Fast.checkedFast (by decide +kernel)
private theorem t422543_422545 : SumOk 7768981 128717 2787 193 384 186589 := join (v:=7768981) (i:=128717) (s:=2787) (a:=193) (n:=192) (m:=192) (z:=112926) (w:=73663) t422543_422544 t422544_422545
private theorem t422542_422545 : SumOk 7768981 128717 2787 1 576 79772 := join (v:=7768981) (i:=128717) (s:=2787) (a:=1) (n:=192) (m:=384) (z:=(-106817)) (w:=186589) t422542_422543 t422543_422545
private theorem t422545_422546 : SumOk 7768981 128717 2787 577 192 (-78299) := Fast.checkedFast (by decide +kernel)
private theorem t422546_422547 : SumOk 7768981 128717 2787 769 192 36451 := Fast.checkedFast (by decide +kernel)
private theorem t422545_422547 : SumOk 7768981 128717 2787 577 384 (-41848) := join (v:=7768981) (i:=128717) (s:=2787) (a:=577) (n:=192) (m:=192) (z:=(-78299)) (w:=36451) t422545_422546 t422546_422547
private theorem t422547_422548 : SumOk 7768981 128717 2787 961 192 (-52042) := Fast.checkedFast (by decide +kernel)
private theorem t422548_422549 : SumOk 7768981 128717 2787 1153 192 22962 := Fast.checkedFast (by decide +kernel)
private theorem t422547_422549 : SumOk 7768981 128717 2787 961 384 (-29080) := join (v:=7768981) (i:=128717) (s:=2787) (a:=961) (n:=192) (m:=192) (z:=(-52042)) (w:=22962) t422547_422548 t422548_422549
private theorem t422545_422549 : SumOk 7768981 128717 2787 577 768 (-70928) := join (v:=7768981) (i:=128717) (s:=2787) (a:=577) (n:=384) (m:=384) (z:=(-41848)) (w:=(-29080)) t422545_422547 t422547_422549
private theorem t422542_422549 : SumOk 7768981 128717 2787 1 1344 8844 := join (v:=7768981) (i:=128717) (s:=2787) (a:=1) (n:=576) (m:=768) (z:=79772) (w:=(-70928)) t422542_422545 t422545_422549
private theorem t422549_422550 : SumOk 7768981 128717 2787 1345 192 (-947) := Fast.checkedFast (by decide +kernel)
private theorem t422550_422551 : SumOk 7768981 128717 2787 1537 192 (-13649) := Fast.checkedFast (by decide +kernel)
private theorem t422549_422551 : SumOk 7768981 128717 2787 1345 384 (-14596) := join (v:=7768981) (i:=128717) (s:=2787) (a:=1345) (n:=192) (m:=192) (z:=(-947)) (w:=(-13649)) t422549_422550 t422550_422551
private theorem t422551_422552 : SumOk 7768981 128717 2787 1729 192 2271 := Fast.checkedFast (by decide +kernel)
private theorem t422552_422553 : SumOk 7768981 128717 2787 1921 192 5361 := Fast.checkedFast (by decide +kernel)
private theorem t422551_422553 : SumOk 7768981 128717 2787 1729 384 7632 := join (v:=7768981) (i:=128717) (s:=2787) (a:=1729) (n:=192) (m:=192) (z:=2271) (w:=5361) t422551_422552 t422552_422553
private theorem t422549_422553 : SumOk 7768981 128717 2787 1345 768 (-6964) := join (v:=7768981) (i:=128717) (s:=2787) (a:=1345) (n:=384) (m:=384) (z:=(-14596)) (w:=7632) t422549_422551 t422551_422553
private theorem t422553_422554 : SumOk 7768981 128717 2787 2113 192 494 := Fast.checkedFast (by decide +kernel)
private theorem t422554_422555 : SumOk 7768981 128717 2787 2305 192 1044 := Fast.checkedFast (by decide +kernel)
private theorem t422553_422555 : SumOk 7768981 128717 2787 2113 384 1538 := join (v:=7768981) (i:=128717) (s:=2787) (a:=2113) (n:=192) (m:=192) (z:=494) (w:=1044) t422553_422554 t422554_422555
private theorem t422555_422556 : SumOk 7768981 128717 2787 2497 192 15 := Fast.checkedFast (by decide +kernel)
private theorem t422556_422557 : SumOk 7768981 128717 2787 2689 99 (-3432) := Fast.checkedFast (by decide +kernel)
private theorem t422555_422557 : SumOk 7768981 128717 2787 2497 291 (-3417) := join (v:=7768981) (i:=128717) (s:=2787) (a:=2497) (n:=192) (m:=99) (z:=15) (w:=(-3432)) t422555_422556 t422556_422557
private theorem t422553_422557 : SumOk 7768981 128717 2787 2113 675 (-1879) := join (v:=7768981) (i:=128717) (s:=2787) (a:=2113) (n:=384) (m:=291) (z:=1538) (w:=(-3417)) t422553_422555 t422555_422557
private theorem t422549_422557 : SumOk 7768981 128717 2787 1345 1443 (-8843) := join (v:=7768981) (i:=128717) (s:=2787) (a:=1345) (n:=768) (m:=675) (z:=(-6964)) (w:=(-1879)) t422549_422553 t422553_422557
private theorem t422542_422557 : SumOk 7768981 128717 2787 1 2787 1 := join (v:=7768981) (i:=128717) (s:=2787) (a:=1) (n:=1344) (m:=1443) (z:=8844) (w:=(-8843)) t422542_422549 t422549_422557
public theorem p10 : SumOk 7768981 128717 2787 1 2787 1 := t422542_422557
private theorem t422557_422558 : SumOk 7767171 128747 2786 1 192 (-106850) := Fast.checkedFast (by decide +kernel)
private theorem t422558_422559 : SumOk 7767171 128747 2786 193 192 112942 := Fast.checkedFast (by decide +kernel)
private theorem t422559_422560 : SumOk 7767171 128747 2786 385 192 73631 := Fast.checkedFast (by decide +kernel)
private theorem t422558_422560 : SumOk 7767171 128747 2786 193 384 186573 := join (v:=7767171) (i:=128747) (s:=2786) (a:=193) (n:=192) (m:=192) (z:=112942) (w:=73631) t422558_422559 t422559_422560
private theorem t422557_422560 : SumOk 7767171 128747 2786 1 576 79723 := join (v:=7767171) (i:=128747) (s:=2786) (a:=1) (n:=192) (m:=384) (z:=(-106850)) (w:=186573) t422557_422558 t422558_422560
private theorem t422560_422561 : SumOk 7767171 128747 2786 577 192 (-78288) := Fast.checkedFast (by decide +kernel)
private theorem t422561_422562 : SumOk 7767171 128747 2786 769 192 36475 := Fast.checkedFast (by decide +kernel)
private theorem t422560_422562 : SumOk 7767171 128747 2786 577 384 (-41813) := join (v:=7767171) (i:=128747) (s:=2786) (a:=577) (n:=192) (m:=192) (z:=(-78288)) (w:=36475) t422560_422561 t422561_422562
private theorem t422562_422563 : SumOk 7767171 128747 2786 961 192 (-52045) := Fast.checkedFast (by decide +kernel)
private theorem t422563_422564 : SumOk 7767171 128747 2786 1153 192 22972 := Fast.checkedFast (by decide +kernel)
private theorem t422562_422564 : SumOk 7767171 128747 2786 961 384 (-29073) := join (v:=7767171) (i:=128747) (s:=2786) (a:=961) (n:=192) (m:=192) (z:=(-52045)) (w:=22972) t422562_422563 t422563_422564
private theorem t422560_422564 : SumOk 7767171 128747 2786 577 768 (-70886) := join (v:=7767171) (i:=128747) (s:=2786) (a:=577) (n:=384) (m:=384) (z:=(-41813)) (w:=(-29073)) t422560_422562 t422562_422564
private theorem t422557_422564 : SumOk 7767171 128747 2786 1 1344 8837 := join (v:=7767171) (i:=128747) (s:=2786) (a:=1) (n:=576) (m:=768) (z:=79723) (w:=(-70886)) t422557_422560 t422560_422564
private theorem t422564_422565 : SumOk 7767171 128747 2786 1345 192 (-956) := Fast.checkedFast (by decide +kernel)
private theorem t422565_422566 : SumOk 7767171 128747 2786 1537 192 (-13649) := Fast.checkedFast (by decide +kernel)
private theorem t422564_422566 : SumOk 7767171 128747 2786 1345 384 (-14605) := join (v:=7767171) (i:=128747) (s:=2786) (a:=1345) (n:=192) (m:=192) (z:=(-956)) (w:=(-13649)) t422564_422565 t422565_422566
private theorem t422566_422567 : SumOk 7767171 128747 2786 1729 192 2277 := Fast.checkedFast (by decide +kernel)
private theorem t422567_422568 : SumOk 7767171 128747 2786 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t422566_422568 : SumOk 7767171 128747 2786 1729 384 7644 := join (v:=7767171) (i:=128747) (s:=2786) (a:=1729) (n:=192) (m:=192) (z:=2277) (w:=5367) t422566_422567 t422567_422568
private theorem t422564_422568 : SumOk 7767171 128747 2786 1345 768 (-6961) := join (v:=7767171) (i:=128747) (s:=2786) (a:=1345) (n:=384) (m:=384) (z:=(-14605)) (w:=7644) t422564_422566 t422566_422568
private theorem t422568_422569 : SumOk 7767171 128747 2786 2113 192 511 := Fast.checkedFast (by decide +kernel)
private theorem t422569_422570 : SumOk 7767171 128747 2786 2305 192 1031 := Fast.checkedFast (by decide +kernel)
private theorem t422568_422570 : SumOk 7767171 128747 2786 2113 384 1542 := join (v:=7767171) (i:=128747) (s:=2786) (a:=2113) (n:=192) (m:=192) (z:=511) (w:=1031) t422568_422569 t422569_422570
private theorem t422570_422571 : SumOk 7767171 128747 2786 2497 192 3 := Fast.checkedFast (by decide +kernel)
private theorem t422571_422572 : SumOk 7767171 128747 2786 2689 98 (-3420) := Fast.checkedFast (by decide +kernel)
private theorem t422570_422572 : SumOk 7767171 128747 2786 2497 290 (-3417) := join (v:=7767171) (i:=128747) (s:=2786) (a:=2497) (n:=192) (m:=98) (z:=3) (w:=(-3420)) t422570_422571 t422571_422572
private theorem t422568_422572 : SumOk 7767171 128747 2786 2113 674 (-1875) := join (v:=7767171) (i:=128747) (s:=2786) (a:=2113) (n:=384) (m:=290) (z:=1542) (w:=(-3417)) t422568_422570 t422570_422572
private theorem t422564_422572 : SumOk 7767171 128747 2786 1345 1442 (-8836) := join (v:=7767171) (i:=128747) (s:=2786) (a:=1345) (n:=768) (m:=674) (z:=(-6961)) (w:=(-1875)) t422564_422568 t422568_422572
private theorem t422557_422572 : SumOk 7767171 128747 2786 1 2786 1 := join (v:=7767171) (i:=128747) (s:=2786) (a:=1) (n:=1344) (m:=1442) (z:=8837) (w:=(-8836)) t422557_422564 t422564_422572
public theorem p11 : SumOk 7767171 128747 2786 1 2786 1 := t422557_422572
private theorem t422572_422573 : SumOk 7767050 128749 2786 1 192 (-106858) := Fast.checkedFast (by decide +kernel)
private theorem t422573_422574 : SumOk 7767050 128749 2786 193 192 112932 := Fast.checkedFast (by decide +kernel)
private theorem t422574_422575 : SumOk 7767050 128749 2786 385 192 73628 := Fast.checkedFast (by decide +kernel)
private theorem t422573_422575 : SumOk 7767050 128749 2786 193 384 186560 := join (v:=7767050) (i:=128749) (s:=2786) (a:=193) (n:=192) (m:=192) (z:=112932) (w:=73628) t422573_422574 t422574_422575
private theorem t422572_422575 : SumOk 7767050 128749 2786 1 576 79702 := join (v:=7767050) (i:=128749) (s:=2786) (a:=1) (n:=192) (m:=384) (z:=(-106858)) (w:=186560) t422572_422573 t422573_422575
private theorem t422575_422576 : SumOk 7767050 128749 2786 577 192 (-78276) := Fast.checkedFast (by decide +kernel)
private theorem t422576_422577 : SumOk 7767050 128749 2786 769 192 36484 := Fast.checkedFast (by decide +kernel)
private theorem t422575_422577 : SumOk 7767050 128749 2786 577 384 (-41792) := join (v:=7767050) (i:=128749) (s:=2786) (a:=577) (n:=192) (m:=192) (z:=(-78276)) (w:=36484) t422575_422576 t422576_422577
private theorem t422577_422578 : SumOk 7767050 128749 2786 961 192 (-52046) := Fast.checkedFast (by decide +kernel)
private theorem t422578_422579 : SumOk 7767050 128749 2786 1153 192 22969 := Fast.checkedFast (by decide +kernel)
private theorem t422577_422579 : SumOk 7767050 128749 2786 961 384 (-29077) := join (v:=7767050) (i:=128749) (s:=2786) (a:=961) (n:=192) (m:=192) (z:=(-52046)) (w:=22969) t422577_422578 t422578_422579
private theorem t422575_422579 : SumOk 7767050 128749 2786 577 768 (-70869) := join (v:=7767050) (i:=128749) (s:=2786) (a:=577) (n:=384) (m:=384) (z:=(-41792)) (w:=(-29077)) t422575_422577 t422577_422579
private theorem t422572_422579 : SumOk 7767050 128749 2786 1 1344 8833 := join (v:=7767050) (i:=128749) (s:=2786) (a:=1) (n:=576) (m:=768) (z:=79702) (w:=(-70869)) t422572_422575 t422575_422579
private theorem t422579_422580 : SumOk 7767050 128749 2786 1345 192 (-957) := Fast.checkedFast (by decide +kernel)
private theorem t422580_422581 : SumOk 7767050 128749 2786 1537 192 (-13648) := Fast.checkedFast (by decide +kernel)
private theorem t422579_422581 : SumOk 7767050 128749 2786 1345 384 (-14605) := join (v:=7767050) (i:=128749) (s:=2786) (a:=1345) (n:=192) (m:=192) (z:=(-957)) (w:=(-13648)) t422579_422580 t422580_422581
private theorem t422581_422582 : SumOk 7767050 128749 2786 1729 192 2276 := Fast.checkedFast (by decide +kernel)
private theorem t422582_422583 : SumOk 7767050 128749 2786 1921 192 5369 := Fast.checkedFast (by decide +kernel)
private theorem t422581_422583 : SumOk 7767050 128749 2786 1729 384 7645 := join (v:=7767050) (i:=128749) (s:=2786) (a:=1729) (n:=192) (m:=192) (z:=2276) (w:=5369) t422581_422582 t422582_422583
private theorem t422579_422583 : SumOk 7767050 128749 2786 1345 768 (-6960) := join (v:=7767050) (i:=128749) (s:=2786) (a:=1345) (n:=384) (m:=384) (z:=(-14605)) (w:=7645) t422579_422581 t422581_422583
private theorem t422583_422584 : SumOk 7767050 128749 2786 2113 192 512 := Fast.checkedFast (by decide +kernel)
private theorem t422584_422585 : SumOk 7767050 128749 2786 2305 192 1032 := Fast.checkedFast (by decide +kernel)
private theorem t422583_422585 : SumOk 7767050 128749 2786 2113 384 1544 := join (v:=7767050) (i:=128749) (s:=2786) (a:=2113) (n:=192) (m:=192) (z:=512) (w:=1032) t422583_422584 t422584_422585
private theorem t422585_422586 : SumOk 7767050 128749 2786 2497 192 1 := Fast.checkedFast (by decide +kernel)
private theorem t422586_422587 : SumOk 7767050 128749 2786 2689 98 (-3417) := Fast.checkedFast (by decide +kernel)
private theorem t422585_422587 : SumOk 7767050 128749 2786 2497 290 (-3416) := join (v:=7767050) (i:=128749) (s:=2786) (a:=2497) (n:=192) (m:=98) (z:=1) (w:=(-3417)) t422585_422586 t422586_422587
private theorem t422583_422587 : SumOk 7767050 128749 2786 2113 674 (-1872) := join (v:=7767050) (i:=128749) (s:=2786) (a:=2113) (n:=384) (m:=290) (z:=1544) (w:=(-3416)) t422583_422585 t422585_422587
private theorem t422579_422587 : SumOk 7767050 128749 2786 1345 1442 (-8832) := join (v:=7767050) (i:=128749) (s:=2786) (a:=1345) (n:=768) (m:=674) (z:=(-6960)) (w:=(-1872)) t422579_422583 t422583_422587
private theorem t422572_422587 : SumOk 7767050 128749 2786 1 2786 1 := join (v:=7767050) (i:=128749) (s:=2786) (a:=1) (n:=1344) (m:=1442) (z:=8833) (w:=(-8832)) t422572_422579 t422579_422587
public theorem p12 : SumOk 7767050 128749 2786 1 2786 1 := t422572_422587
private theorem t422587_422588 : SumOk 7766326 128761 2786 1 192 (-106842) := Fast.checkedFast (by decide +kernel)
private theorem t422588_422589 : SumOk 7766326 128761 2786 193 192 112916 := Fast.checkedFast (by decide +kernel)
private theorem t422589_422590 : SumOk 7766326 128761 2786 385 192 73617 := Fast.checkedFast (by decide +kernel)
private theorem t422588_422590 : SumOk 7766326 128761 2786 193 384 186533 := join (v:=7766326) (i:=128761) (s:=2786) (a:=193) (n:=192) (m:=192) (z:=112916) (w:=73617) t422588_422589 t422589_422590
private theorem t422587_422590 : SumOk 7766326 128761 2786 1 576 79691 := join (v:=7766326) (i:=128761) (s:=2786) (a:=1) (n:=192) (m:=384) (z:=(-106842)) (w:=186533) t422587_422588 t422588_422590
private theorem t422590_422591 : SumOk 7766326 128761 2786 577 192 (-78244) := Fast.checkedFast (by decide +kernel)
private theorem t422591_422592 : SumOk 7766326 128761 2786 769 192 36478 := Fast.checkedFast (by decide +kernel)
private theorem t422590_422592 : SumOk 7766326 128761 2786 577 384 (-41766) := join (v:=7766326) (i:=128761) (s:=2786) (a:=577) (n:=192) (m:=192) (z:=(-78244)) (w:=36478) t422590_422591 t422591_422592
private theorem t422592_422593 : SumOk 7766326 128761 2786 961 192 (-52030) := Fast.checkedFast (by decide +kernel)
private theorem t422593_422594 : SumOk 7766326 128761 2786 1153 192 22971 := Fast.checkedFast (by decide +kernel)
private theorem t422592_422594 : SumOk 7766326 128761 2786 961 384 (-29059) := join (v:=7766326) (i:=128761) (s:=2786) (a:=961) (n:=192) (m:=192) (z:=(-52030)) (w:=22971) t422592_422593 t422593_422594
private theorem t422590_422594 : SumOk 7766326 128761 2786 577 768 (-70825) := join (v:=7766326) (i:=128761) (s:=2786) (a:=577) (n:=384) (m:=384) (z:=(-41766)) (w:=(-29059)) t422590_422592 t422592_422594
private theorem t422587_422594 : SumOk 7766326 128761 2786 1 1344 8866 := join (v:=7766326) (i:=128761) (s:=2786) (a:=1) (n:=576) (m:=768) (z:=79691) (w:=(-70825)) t422587_422590 t422590_422594
private theorem t422594_422595 : SumOk 7766326 128761 2786 1345 192 (-959) := Fast.checkedFast (by decide +kernel)
private theorem t422595_422596 : SumOk 7766326 128761 2786 1537 192 (-13649) := Fast.checkedFast (by decide +kernel)
private theorem t422594_422596 : SumOk 7766326 128761 2786 1345 384 (-14608) := join (v:=7766326) (i:=128761) (s:=2786) (a:=1345) (n:=192) (m:=192) (z:=(-959)) (w:=(-13649)) t422594_422595 t422595_422596
private theorem t422596_422597 : SumOk 7766326 128761 2786 1729 192 2265 := Fast.checkedFast (by decide +kernel)
private theorem t422597_422598 : SumOk 7766326 128761 2786 1921 192 5351 := Fast.checkedFast (by decide +kernel)
private theorem t422596_422598 : SumOk 7766326 128761 2786 1729 384 7616 := join (v:=7766326) (i:=128761) (s:=2786) (a:=1729) (n:=192) (m:=192) (z:=2265) (w:=5351) t422596_422597 t422597_422598
private theorem t422594_422598 : SumOk 7766326 128761 2786 1345 768 (-6992) := join (v:=7766326) (i:=128761) (s:=2786) (a:=1345) (n:=384) (m:=384) (z:=(-14608)) (w:=7616) t422594_422596 t422596_422598
private theorem t422598_422599 : SumOk 7766326 128761 2786 2113 192 524 := Fast.checkedFast (by decide +kernel)
private theorem t422599_422600 : SumOk 7766326 128761 2786 2305 192 1028 := Fast.checkedFast (by decide +kernel)
private theorem t422598_422600 : SumOk 7766326 128761 2786 2113 384 1552 := join (v:=7766326) (i:=128761) (s:=2786) (a:=2113) (n:=192) (m:=192) (z:=524) (w:=1028) t422598_422599 t422599_422600
private theorem t422600_422601 : SumOk 7766326 128761 2786 2497 192 (-13) := Fast.checkedFast (by decide +kernel)
private theorem t422601_422602 : SumOk 7766326 128761 2786 2689 98 (-3412) := Fast.checkedFast (by decide +kernel)
private theorem t422600_422602 : SumOk 7766326 128761 2786 2497 290 (-3425) := join (v:=7766326) (i:=128761) (s:=2786) (a:=2497) (n:=192) (m:=98) (z:=(-13)) (w:=(-3412)) t422600_422601 t422601_422602
private theorem t422598_422602 : SumOk 7766326 128761 2786 2113 674 (-1873) := join (v:=7766326) (i:=128761) (s:=2786) (a:=2113) (n:=384) (m:=290) (z:=1552) (w:=(-3425)) t422598_422600 t422600_422602
private theorem t422594_422602 : SumOk 7766326 128761 2786 1345 1442 (-8865) := join (v:=7766326) (i:=128761) (s:=2786) (a:=1345) (n:=768) (m:=674) (z:=(-6992)) (w:=(-1873)) t422594_422598 t422598_422602
private theorem t422587_422602 : SumOk 7766326 128761 2786 1 2786 1 := join (v:=7766326) (i:=128761) (s:=2786) (a:=1) (n:=1344) (m:=1442) (z:=8866) (w:=(-8865)) t422587_422594 t422594_422602
public theorem p13 : SumOk 7766326 128761 2786 1 2786 1 := t422587_422602
private theorem t422602_422603 : SumOk 7765964 128767 2786 1 192 (-106841) := Fast.checkedFast (by decide +kernel)
private theorem t422603_422604 : SumOk 7765964 128767 2786 193 192 112913 := Fast.checkedFast (by decide +kernel)
private theorem t422604_422605 : SumOk 7765964 128767 2786 385 192 73626 := Fast.checkedFast (by decide +kernel)
private theorem t422603_422605 : SumOk 7765964 128767 2786 193 384 186539 := join (v:=7765964) (i:=128767) (s:=2786) (a:=193) (n:=192) (m:=192) (z:=112913) (w:=73626) t422603_422604 t422604_422605
private theorem t422602_422605 : SumOk 7765964 128767 2786 1 576 79698 := join (v:=7765964) (i:=128767) (s:=2786) (a:=1) (n:=192) (m:=384) (z:=(-106841)) (w:=186539) t422602_422603 t422603_422605
private theorem t422605_422606 : SumOk 7765964 128767 2786 577 192 (-78223) := Fast.checkedFast (by decide +kernel)
private theorem t422606_422607 : SumOk 7765964 128767 2786 769 192 36476 := Fast.checkedFast (by decide +kernel)
private theorem t422605_422607 : SumOk 7765964 128767 2786 577 384 (-41747) := join (v:=7765964) (i:=128767) (s:=2786) (a:=577) (n:=192) (m:=192) (z:=(-78223)) (w:=36476) t422605_422606 t422606_422607
private theorem t422607_422608 : SumOk 7765964 128767 2786 961 192 (-52036) := Fast.checkedFast (by decide +kernel)
private theorem t422608_422609 : SumOk 7765964 128767 2786 1153 192 22965 := Fast.checkedFast (by decide +kernel)
private theorem t422607_422609 : SumOk 7765964 128767 2786 961 384 (-29071) := join (v:=7765964) (i:=128767) (s:=2786) (a:=961) (n:=192) (m:=192) (z:=(-52036)) (w:=22965) t422607_422608 t422608_422609
private theorem t422605_422609 : SumOk 7765964 128767 2786 577 768 (-70818) := join (v:=7765964) (i:=128767) (s:=2786) (a:=577) (n:=384) (m:=384) (z:=(-41747)) (w:=(-29071)) t422605_422607 t422607_422609
private theorem t422602_422609 : SumOk 7765964 128767 2786 1 1344 8880 := join (v:=7765964) (i:=128767) (s:=2786) (a:=1) (n:=576) (m:=768) (z:=79698) (w:=(-70818)) t422602_422605 t422605_422609
private theorem t422609_422610 : SumOk 7765964 128767 2786 1345 192 (-961) := Fast.checkedFast (by decide +kernel)
private theorem t422610_422611 : SumOk 7765964 128767 2786 1537 192 (-13651) := Fast.checkedFast (by decide +kernel)
private theorem t422609_422611 : SumOk 7765964 128767 2786 1345 384 (-14612) := join (v:=7765964) (i:=128767) (s:=2786) (a:=1345) (n:=192) (m:=192) (z:=(-961)) (w:=(-13651)) t422609_422610 t422610_422611
private theorem t422611_422612 : SumOk 7765964 128767 2786 1729 192 2264 := Fast.checkedFast (by decide +kernel)
private theorem t422612_422613 : SumOk 7765964 128767 2786 1921 192 5349 := Fast.checkedFast (by decide +kernel)
private theorem t422611_422613 : SumOk 7765964 128767 2786 1729 384 7613 := join (v:=7765964) (i:=128767) (s:=2786) (a:=1729) (n:=192) (m:=192) (z:=2264) (w:=5349) t422611_422612 t422612_422613
private theorem t422609_422613 : SumOk 7765964 128767 2786 1345 768 (-6999) := join (v:=7765964) (i:=128767) (s:=2786) (a:=1345) (n:=384) (m:=384) (z:=(-14612)) (w:=7613) t422609_422611 t422611_422613
private theorem t422613_422614 : SumOk 7765964 128767 2786 2113 192 515 := Fast.checkedFast (by decide +kernel)
private theorem t422614_422615 : SumOk 7765964 128767 2786 2305 192 1026 := Fast.checkedFast (by decide +kernel)
private theorem t422613_422615 : SumOk 7765964 128767 2786 2113 384 1541 := join (v:=7765964) (i:=128767) (s:=2786) (a:=2113) (n:=192) (m:=192) (z:=515) (w:=1026) t422613_422614 t422614_422615
private theorem t422615_422616 : SumOk 7765964 128767 2786 2497 192 (-10) := Fast.checkedFast (by decide +kernel)
private theorem t422616_422617 : SumOk 7765964 128767 2786 2689 98 (-3411) := Fast.checkedFast (by decide +kernel)
private theorem t422615_422617 : SumOk 7765964 128767 2786 2497 290 (-3421) := join (v:=7765964) (i:=128767) (s:=2786) (a:=2497) (n:=192) (m:=98) (z:=(-10)) (w:=(-3411)) t422615_422616 t422616_422617
private theorem t422613_422617 : SumOk 7765964 128767 2786 2113 674 (-1880) := join (v:=7765964) (i:=128767) (s:=2786) (a:=2113) (n:=384) (m:=290) (z:=1541) (w:=(-3421)) t422613_422615 t422615_422617
private theorem t422609_422617 : SumOk 7765964 128767 2786 1345 1442 (-8879) := join (v:=7765964) (i:=128767) (s:=2786) (a:=1345) (n:=768) (m:=674) (z:=(-6999)) (w:=(-1880)) t422609_422613 t422613_422617
private theorem t422602_422617 : SumOk 7765964 128767 2786 1 2786 1 := join (v:=7765964) (i:=128767) (s:=2786) (a:=1) (n:=1344) (m:=1442) (z:=8880) (w:=(-8879)) t422602_422609 t422609_422617
public theorem p14 : SumOk 7765964 128767 2786 1 2786 1 := t422602_422617
private theorem t422617_422618 : SumOk 7763191 128813 2786 1 192 (-106744) := Fast.checkedFast (by decide +kernel)
private theorem t422618_422619 : SumOk 7763191 128813 2786 193 192 112860 := Fast.checkedFast (by decide +kernel)
private theorem t422619_422620 : SumOk 7763191 128813 2786 385 192 73562 := Fast.checkedFast (by decide +kernel)
private theorem t422618_422620 : SumOk 7763191 128813 2786 193 384 186422 := join (v:=7763191) (i:=128813) (s:=2786) (a:=193) (n:=192) (m:=192) (z:=112860) (w:=73562) t422618_422619 t422619_422620
private theorem t422617_422620 : SumOk 7763191 128813 2786 1 576 79678 := join (v:=7763191) (i:=128813) (s:=2786) (a:=1) (n:=192) (m:=384) (z:=(-106744)) (w:=186422) t422617_422618 t422618_422620
private theorem t422620_422621 : SumOk 7763191 128813 2786 577 192 (-78230) := Fast.checkedFast (by decide +kernel)
private theorem t422621_422622 : SumOk 7763191 128813 2786 769 192 36452 := Fast.checkedFast (by decide +kernel)
private theorem t422620_422622 : SumOk 7763191 128813 2786 577 384 (-41778) := join (v:=7763191) (i:=128813) (s:=2786) (a:=577) (n:=192) (m:=192) (z:=(-78230)) (w:=36452) t422620_422621 t422621_422622
private theorem t422622_422623 : SumOk 7763191 128813 2786 961 192 (-52026) := Fast.checkedFast (by decide +kernel)
private theorem t422623_422624 : SumOk 7763191 128813 2786 1153 192 22965 := Fast.checkedFast (by decide +kernel)
private theorem t422622_422624 : SumOk 7763191 128813 2786 961 384 (-29061) := join (v:=7763191) (i:=128813) (s:=2786) (a:=961) (n:=192) (m:=192) (z:=(-52026)) (w:=22965) t422622_422623 t422623_422624
private theorem t422620_422624 : SumOk 7763191 128813 2786 577 768 (-70839) := join (v:=7763191) (i:=128813) (s:=2786) (a:=577) (n:=384) (m:=384) (z:=(-41778)) (w:=(-29061)) t422620_422622 t422622_422624
private theorem t422617_422624 : SumOk 7763191 128813 2786 1 1344 8839 := join (v:=7763191) (i:=128813) (s:=2786) (a:=1) (n:=576) (m:=768) (z:=79678) (w:=(-70839)) t422617_422620 t422620_422624
private theorem t422624_422625 : SumOk 7763191 128813 2786 1345 192 (-954) := Fast.checkedFast (by decide +kernel)
private theorem t422625_422626 : SumOk 7763191 128813 2786 1537 192 (-13637) := Fast.checkedFast (by decide +kernel)
private theorem t422624_422626 : SumOk 7763191 128813 2786 1345 384 (-14591) := join (v:=7763191) (i:=128813) (s:=2786) (a:=1345) (n:=192) (m:=192) (z:=(-954)) (w:=(-13637)) t422624_422625 t422625_422626
private theorem t422626_422627 : SumOk 7763191 128813 2786 1729 192 2254 := Fast.checkedFast (by decide +kernel)
private theorem t422627_422628 : SumOk 7763191 128813 2786 1921 192 5364 := Fast.checkedFast (by decide +kernel)
private theorem t422626_422628 : SumOk 7763191 128813 2786 1729 384 7618 := join (v:=7763191) (i:=128813) (s:=2786) (a:=1729) (n:=192) (m:=192) (z:=2254) (w:=5364) t422626_422627 t422627_422628
private theorem t422624_422628 : SumOk 7763191 128813 2786 1345 768 (-6973) := join (v:=7763191) (i:=128813) (s:=2786) (a:=1345) (n:=384) (m:=384) (z:=(-14591)) (w:=7618) t422624_422626 t422626_422628
private theorem t422628_422629 : SumOk 7763191 128813 2786 2113 192 547 := Fast.checkedFast (by decide +kernel)
private theorem t422629_422630 : SumOk 7763191 128813 2786 2305 192 1020 := Fast.checkedFast (by decide +kernel)
private theorem t422628_422630 : SumOk 7763191 128813 2786 2113 384 1567 := join (v:=7763191) (i:=128813) (s:=2786) (a:=2113) (n:=192) (m:=192) (z:=547) (w:=1020) t422628_422629 t422629_422630
private theorem t422630_422631 : SumOk 7763191 128813 2786 2497 192 (-40) := Fast.checkedFast (by decide +kernel)
private theorem t422631_422632 : SumOk 7763191 128813 2786 2689 98 (-3392) := Fast.checkedFast (by decide +kernel)
private theorem t422630_422632 : SumOk 7763191 128813 2786 2497 290 (-3432) := join (v:=7763191) (i:=128813) (s:=2786) (a:=2497) (n:=192) (m:=98) (z:=(-40)) (w:=(-3392)) t422630_422631 t422631_422632
private theorem t422628_422632 : SumOk 7763191 128813 2786 2113 674 (-1865) := join (v:=7763191) (i:=128813) (s:=2786) (a:=2113) (n:=384) (m:=290) (z:=1567) (w:=(-3432)) t422628_422630 t422630_422632
private theorem t422624_422632 : SumOk 7763191 128813 2786 1345 1442 (-8838) := join (v:=7763191) (i:=128813) (s:=2786) (a:=1345) (n:=768) (m:=674) (z:=(-6973)) (w:=(-1865)) t422624_422628 t422628_422632
private theorem t422617_422632 : SumOk 7763191 128813 2786 1 2786 1 := join (v:=7763191) (i:=128813) (s:=2786) (a:=1) (n:=1344) (m:=1442) (z:=8839) (w:=(-8838)) t422617_422624 t422624_422632
public theorem p15 : SumOk 7763191 128813 2786 1 2786 1 := t422617_422632
private theorem t422632_422633 : SumOk 7762830 128819 2786 1 192 (-106758) := Fast.checkedFast (by decide +kernel)
private theorem t422633_422634 : SumOk 7762830 128819 2786 193 192 112862 := Fast.checkedFast (by decide +kernel)
private theorem t422634_422635 : SumOk 7762830 128819 2786 385 192 73543 := Fast.checkedFast (by decide +kernel)
private theorem t422633_422635 : SumOk 7762830 128819 2786 193 384 186405 := join (v:=7762830) (i:=128819) (s:=2786) (a:=193) (n:=192) (m:=192) (z:=112862) (w:=73543) t422633_422634 t422634_422635
private theorem t422632_422635 : SumOk 7762830 128819 2786 1 576 79647 := join (v:=7762830) (i:=128819) (s:=2786) (a:=1) (n:=192) (m:=384) (z:=(-106758)) (w:=186405) t422632_422633 t422633_422635
private theorem t422635_422636 : SumOk 7762830 128819 2786 577 192 (-78206) := Fast.checkedFast (by decide +kernel)
private theorem t422636_422637 : SumOk 7762830 128819 2786 769 192 36454 := Fast.checkedFast (by decide +kernel)
private theorem t422635_422637 : SumOk 7762830 128819 2786 577 384 (-41752) := join (v:=7762830) (i:=128819) (s:=2786) (a:=577) (n:=192) (m:=192) (z:=(-78206)) (w:=36454) t422635_422636 t422636_422637
private theorem t422637_422638 : SumOk 7762830 128819 2786 961 192 (-52018) := Fast.checkedFast (by decide +kernel)
private theorem t422638_422639 : SumOk 7762830 128819 2786 1153 192 22968 := Fast.checkedFast (by decide +kernel)
private theorem t422637_422639 : SumOk 7762830 128819 2786 961 384 (-29050) := join (v:=7762830) (i:=128819) (s:=2786) (a:=961) (n:=192) (m:=192) (z:=(-52018)) (w:=22968) t422637_422638 t422638_422639
private theorem t422635_422639 : SumOk 7762830 128819 2786 577 768 (-70802) := join (v:=7762830) (i:=128819) (s:=2786) (a:=577) (n:=384) (m:=384) (z:=(-41752)) (w:=(-29050)) t422635_422637 t422637_422639
private theorem t422632_422639 : SumOk 7762830 128819 2786 1 1344 8845 := join (v:=7762830) (i:=128819) (s:=2786) (a:=1) (n:=576) (m:=768) (z:=79647) (w:=(-70802)) t422632_422635 t422635_422639
private theorem t422639_422640 : SumOk 7762830 128819 2786 1345 192 (-958) := Fast.checkedFast (by decide +kernel)
private theorem t422640_422641 : SumOk 7762830 128819 2786 1537 192 (-13623) := Fast.checkedFast (by decide +kernel)
private theorem t422639_422641 : SumOk 7762830 128819 2786 1345 384 (-14581) := join (v:=7762830) (i:=128819) (s:=2786) (a:=1345) (n:=192) (m:=192) (z:=(-958)) (w:=(-13623)) t422639_422640 t422640_422641
private theorem t422641_422642 : SumOk 7762830 128819 2786 1729 192 2255 := Fast.checkedFast (by decide +kernel)
private theorem t422642_422643 : SumOk 7762830 128819 2786 1921 192 5354 := Fast.checkedFast (by decide +kernel)
private theorem t422641_422643 : SumOk 7762830 128819 2786 1729 384 7609 := join (v:=7762830) (i:=128819) (s:=2786) (a:=1729) (n:=192) (m:=192) (z:=2255) (w:=5354) t422641_422642 t422642_422643
private theorem t422639_422643 : SumOk 7762830 128819 2786 1345 768 (-6972) := join (v:=7762830) (i:=128819) (s:=2786) (a:=1345) (n:=384) (m:=384) (z:=(-14581)) (w:=7609) t422639_422641 t422641_422643
private theorem t422643_422644 : SumOk 7762830 128819 2786 2113 192 546 := Fast.checkedFast (by decide +kernel)
private theorem t422644_422645 : SumOk 7762830 128819 2786 2305 192 1019 := Fast.checkedFast (by decide +kernel)
private theorem t422643_422645 : SumOk 7762830 128819 2786 2113 384 1565 := join (v:=7762830) (i:=128819) (s:=2786) (a:=2113) (n:=192) (m:=192) (z:=546) (w:=1019) t422643_422644 t422644_422645
private theorem t422645_422646 : SumOk 7762830 128819 2786 2497 192 (-44) := Fast.checkedFast (by decide +kernel)
private theorem t422646_422647 : SumOk 7762830 128819 2786 2689 98 (-3393) := Fast.checkedFast (by decide +kernel)
private theorem t422645_422647 : SumOk 7762830 128819 2786 2497 290 (-3437) := join (v:=7762830) (i:=128819) (s:=2786) (a:=2497) (n:=192) (m:=98) (z:=(-44)) (w:=(-3393)) t422645_422646 t422646_422647
private theorem t422643_422647 : SumOk 7762830 128819 2786 2113 674 (-1872) := join (v:=7762830) (i:=128819) (s:=2786) (a:=2113) (n:=384) (m:=290) (z:=1565) (w:=(-3437)) t422643_422645 t422645_422647
private theorem t422639_422647 : SumOk 7762830 128819 2786 1345 1442 (-8844) := join (v:=7762830) (i:=128819) (s:=2786) (a:=1345) (n:=768) (m:=674) (z:=(-6972)) (w:=(-1872)) t422639_422643 t422643_422647
private theorem t422632_422647 : SumOk 7762830 128819 2786 1 2786 1 := join (v:=7762830) (i:=128819) (s:=2786) (a:=1) (n:=1344) (m:=1442) (z:=8845) (w:=(-8844)) t422632_422639 t422639_422647
public theorem p16 : SumOk 7762830 128819 2786 1 2786 1 := t422632_422647
private theorem t422647_422648 : SumOk 7762106 128831 2786 1 192 (-106749) := Fast.checkedFast (by decide +kernel)
private theorem t422648_422649 : SumOk 7762106 128831 2786 193 192 112871 := Fast.checkedFast (by decide +kernel)
private theorem t422649_422650 : SumOk 7762106 128831 2786 385 192 73556 := Fast.checkedFast (by decide +kernel)
private theorem t422648_422650 : SumOk 7762106 128831 2786 193 384 186427 := join (v:=7762106) (i:=128831) (s:=2786) (a:=193) (n:=192) (m:=192) (z:=112871) (w:=73556) t422648_422649 t422649_422650
private theorem t422647_422650 : SumOk 7762106 128831 2786 1 576 79678 := join (v:=7762106) (i:=128831) (s:=2786) (a:=1) (n:=192) (m:=384) (z:=(-106749)) (w:=186427) t422647_422648 t422648_422650
private theorem t422650_422651 : SumOk 7762106 128831 2786 577 192 (-78212) := Fast.checkedFast (by decide +kernel)
private theorem t422651_422652 : SumOk 7762106 128831 2786 769 192 36439 := Fast.checkedFast (by decide +kernel)
private theorem t422650_422652 : SumOk 7762106 128831 2786 577 384 (-41773) := join (v:=7762106) (i:=128831) (s:=2786) (a:=577) (n:=192) (m:=192) (z:=(-78212)) (w:=36439) t422650_422651 t422651_422652
private theorem t422652_422653 : SumOk 7762106 128831 2786 961 192 (-52005) := Fast.checkedFast (by decide +kernel)
private theorem t422653_422654 : SumOk 7762106 128831 2786 1153 192 22954 := Fast.checkedFast (by decide +kernel)
private theorem t422652_422654 : SumOk 7762106 128831 2786 961 384 (-29051) := join (v:=7762106) (i:=128831) (s:=2786) (a:=961) (n:=192) (m:=192) (z:=(-52005)) (w:=22954) t422652_422653 t422653_422654
private theorem t422650_422654 : SumOk 7762106 128831 2786 577 768 (-70824) := join (v:=7762106) (i:=128831) (s:=2786) (a:=577) (n:=384) (m:=384) (z:=(-41773)) (w:=(-29051)) t422650_422652 t422652_422654
private theorem t422647_422654 : SumOk 7762106 128831 2786 1 1344 8854 := join (v:=7762106) (i:=128831) (s:=2786) (a:=1) (n:=576) (m:=768) (z:=79678) (w:=(-70824)) t422647_422650 t422650_422654
private theorem t422654_422655 : SumOk 7762106 128831 2786 1345 192 (-973) := Fast.checkedFast (by decide +kernel)
private theorem t422655_422656 : SumOk 7762106 128831 2786 1537 192 (-13625) := Fast.checkedFast (by decide +kernel)
private theorem t422654_422656 : SumOk 7762106 128831 2786 1345 384 (-14598) := join (v:=7762106) (i:=128831) (s:=2786) (a:=1345) (n:=192) (m:=192) (z:=(-973)) (w:=(-13625)) t422654_422655 t422655_422656
private theorem t422656_422657 : SumOk 7762106 128831 2786 1729 192 2253 := Fast.checkedFast (by decide +kernel)
private theorem t422657_422658 : SumOk 7762106 128831 2786 1921 192 5349 := Fast.checkedFast (by decide +kernel)
private theorem t422656_422658 : SumOk 7762106 128831 2786 1729 384 7602 := join (v:=7762106) (i:=128831) (s:=2786) (a:=1729) (n:=192) (m:=192) (z:=2253) (w:=5349) t422656_422657 t422657_422658
private theorem t422654_422658 : SumOk 7762106 128831 2786 1345 768 (-6996) := join (v:=7762106) (i:=128831) (s:=2786) (a:=1345) (n:=384) (m:=384) (z:=(-14598)) (w:=7602) t422654_422656 t422656_422658
private theorem t422658_422659 : SumOk 7762106 128831 2786 2113 192 539 := Fast.checkedFast (by decide +kernel)
private theorem t422659_422660 : SumOk 7762106 128831 2786 2305 192 1027 := Fast.checkedFast (by decide +kernel)
private theorem t422658_422660 : SumOk 7762106 128831 2786 2113 384 1566 := join (v:=7762106) (i:=128831) (s:=2786) (a:=2113) (n:=192) (m:=192) (z:=539) (w:=1027) t422658_422659 t422659_422660
private theorem t422660_422661 : SumOk 7762106 128831 2786 2497 192 (-40) := Fast.checkedFast (by decide +kernel)
private theorem t422661_422662 : SumOk 7762106 128831 2786 2689 98 (-3383) := Fast.checkedFast (by decide +kernel)
private theorem t422660_422662 : SumOk 7762106 128831 2786 2497 290 (-3423) := join (v:=7762106) (i:=128831) (s:=2786) (a:=2497) (n:=192) (m:=98) (z:=(-40)) (w:=(-3383)) t422660_422661 t422661_422662
private theorem t422658_422662 : SumOk 7762106 128831 2786 2113 674 (-1857) := join (v:=7762106) (i:=128831) (s:=2786) (a:=2113) (n:=384) (m:=290) (z:=1566) (w:=(-3423)) t422658_422660 t422660_422662
private theorem t422654_422662 : SumOk 7762106 128831 2786 1345 1442 (-8853) := join (v:=7762106) (i:=128831) (s:=2786) (a:=1345) (n:=768) (m:=674) (z:=(-6996)) (w:=(-1857)) t422654_422658 t422658_422662
private theorem t422647_422662 : SumOk 7762106 128831 2786 1 2786 1 := join (v:=7762106) (i:=128831) (s:=2786) (a:=1) (n:=1344) (m:=1442) (z:=8854) (w:=(-8853)) t422647_422654 t422654_422662
public theorem p17 : SumOk 7762106 128831 2786 1 2786 1 := t422647_422662
private theorem t422662_422663 : SumOk 7761986 128833 2786 1 192 (-106748) := Fast.checkedFast (by decide +kernel)
private theorem t422663_422664 : SumOk 7761986 128833 2786 193 192 112861 := Fast.checkedFast (by decide +kernel)
private theorem t422664_422665 : SumOk 7761986 128833 2786 385 192 73556 := Fast.checkedFast (by decide +kernel)
private theorem t422663_422665 : SumOk 7761986 128833 2786 193 384 186417 := join (v:=7761986) (i:=128833) (s:=2786) (a:=193) (n:=192) (m:=192) (z:=112861) (w:=73556) t422663_422664 t422664_422665
private theorem t422662_422665 : SumOk 7761986 128833 2786 1 576 79669 := join (v:=7761986) (i:=128833) (s:=2786) (a:=1) (n:=192) (m:=384) (z:=(-106748)) (w:=186417) t422662_422663 t422663_422665
private theorem t422665_422666 : SumOk 7761986 128833 2786 577 192 (-78218) := Fast.checkedFast (by decide +kernel)
private theorem t422666_422667 : SumOk 7761986 128833 2786 769 192 36434 := Fast.checkedFast (by decide +kernel)
private theorem t422665_422667 : SumOk 7761986 128833 2786 577 384 (-41784) := join (v:=7761986) (i:=128833) (s:=2786) (a:=577) (n:=192) (m:=192) (z:=(-78218)) (w:=36434) t422665_422666 t422666_422667
private theorem t422667_422668 : SumOk 7761986 128833 2786 961 192 (-52004) := Fast.checkedFast (by decide +kernel)
private theorem t422668_422669 : SumOk 7761986 128833 2786 1153 192 22958 := Fast.checkedFast (by decide +kernel)
private theorem t422667_422669 : SumOk 7761986 128833 2786 961 384 (-29046) := join (v:=7761986) (i:=128833) (s:=2786) (a:=961) (n:=192) (m:=192) (z:=(-52004)) (w:=22958) t422667_422668 t422668_422669
private theorem t422665_422669 : SumOk 7761986 128833 2786 577 768 (-70830) := join (v:=7761986) (i:=128833) (s:=2786) (a:=577) (n:=384) (m:=384) (z:=(-41784)) (w:=(-29046)) t422665_422667 t422667_422669
private theorem t422662_422669 : SumOk 7761986 128833 2786 1 1344 8839 := join (v:=7761986) (i:=128833) (s:=2786) (a:=1) (n:=576) (m:=768) (z:=79669) (w:=(-70830)) t422662_422665 t422665_422669
private theorem t422669_422670 : SumOk 7761986 128833 2786 1345 192 (-975) := Fast.checkedFast (by decide +kernel)
private theorem t422670_422671 : SumOk 7761986 128833 2786 1537 192 (-13622) := Fast.checkedFast (by decide +kernel)
private theorem t422669_422671 : SumOk 7761986 128833 2786 1345 384 (-14597) := join (v:=7761986) (i:=128833) (s:=2786) (a:=1345) (n:=192) (m:=192) (z:=(-975)) (w:=(-13622)) t422669_422670 t422670_422671
private theorem t422671_422672 : SumOk 7761986 128833 2786 1729 192 2254 := Fast.checkedFast (by decide +kernel)
private theorem t422672_422673 : SumOk 7761986 128833 2786 1921 192 5355 := Fast.checkedFast (by decide +kernel)
private theorem t422671_422673 : SumOk 7761986 128833 2786 1729 384 7609 := join (v:=7761986) (i:=128833) (s:=2786) (a:=1729) (n:=192) (m:=192) (z:=2254) (w:=5355) t422671_422672 t422672_422673
private theorem t422669_422673 : SumOk 7761986 128833 2786 1345 768 (-6988) := join (v:=7761986) (i:=128833) (s:=2786) (a:=1345) (n:=384) (m:=384) (z:=(-14597)) (w:=7609) t422669_422671 t422671_422673
private theorem t422673_422674 : SumOk 7761986 128833 2786 2113 192 540 := Fast.checkedFast (by decide +kernel)
private theorem t422674_422675 : SumOk 7761986 128833 2786 2305 192 1032 := Fast.checkedFast (by decide +kernel)
private theorem t422673_422675 : SumOk 7761986 128833 2786 2113 384 1572 := join (v:=7761986) (i:=128833) (s:=2786) (a:=2113) (n:=192) (m:=192) (z:=540) (w:=1032) t422673_422674 t422674_422675
private theorem t422675_422676 : SumOk 7761986 128833 2786 2497 192 (-41) := Fast.checkedFast (by decide +kernel)
private theorem t422676_422677 : SumOk 7761986 128833 2786 2689 98 (-3381) := Fast.checkedFast (by decide +kernel)
private theorem t422675_422677 : SumOk 7761986 128833 2786 2497 290 (-3422) := join (v:=7761986) (i:=128833) (s:=2786) (a:=2497) (n:=192) (m:=98) (z:=(-41)) (w:=(-3381)) t422675_422676 t422676_422677
private theorem t422673_422677 : SumOk 7761986 128833 2786 2113 674 (-1850) := join (v:=7761986) (i:=128833) (s:=2786) (a:=2113) (n:=384) (m:=290) (z:=1572) (w:=(-3422)) t422673_422675 t422675_422677
private theorem t422669_422677 : SumOk 7761986 128833 2786 1345 1442 (-8838) := join (v:=7761986) (i:=128833) (s:=2786) (a:=1345) (n:=768) (m:=674) (z:=(-6988)) (w:=(-1850)) t422669_422673 t422673_422677
private theorem t422662_422677 : SumOk 7761986 128833 2786 1 2786 1 := join (v:=7761986) (i:=128833) (s:=2786) (a:=1) (n:=1344) (m:=1442) (z:=8839) (w:=(-8838)) t422662_422669 t422669_422677
public theorem p18 : SumOk 7761986 128833 2786 1 2786 1 := t422662_422677
private theorem t422677_422678 : SumOk 7761745 128837 2785 1 192 (-106754) := Fast.checkedFast (by decide +kernel)
private theorem t422678_422679 : SumOk 7761745 128837 2785 193 192 112876 := Fast.checkedFast (by decide +kernel)
private theorem t422679_422680 : SumOk 7761745 128837 2785 385 192 73561 := Fast.checkedFast (by decide +kernel)
private theorem t422678_422680 : SumOk 7761745 128837 2785 193 384 186437 := join (v:=7761745) (i:=128837) (s:=2785) (a:=193) (n:=192) (m:=192) (z:=112876) (w:=73561) t422678_422679 t422679_422680
private theorem t422677_422680 : SumOk 7761745 128837 2785 1 576 79683 := join (v:=7761745) (i:=128837) (s:=2785) (a:=1) (n:=192) (m:=384) (z:=(-106754)) (w:=186437) t422677_422678 t422678_422680
private theorem t422680_422681 : SumOk 7761745 128837 2785 577 192 (-78240) := Fast.checkedFast (by decide +kernel)
private theorem t422681_422682 : SumOk 7761745 128837 2785 769 192 36451 := Fast.checkedFast (by decide +kernel)
private theorem t422680_422682 : SumOk 7761745 128837 2785 577 384 (-41789) := join (v:=7761745) (i:=128837) (s:=2785) (a:=577) (n:=192) (m:=192) (z:=(-78240)) (w:=36451) t422680_422681 t422681_422682
private theorem t422682_422683 : SumOk 7761745 128837 2785 961 192 (-52014) := Fast.checkedFast (by decide +kernel)
private theorem t422683_422684 : SumOk 7761745 128837 2785 1153 192 22969 := Fast.checkedFast (by decide +kernel)
private theorem t422682_422684 : SumOk 7761745 128837 2785 961 384 (-29045) := join (v:=7761745) (i:=128837) (s:=2785) (a:=961) (n:=192) (m:=192) (z:=(-52014)) (w:=22969) t422682_422683 t422683_422684
private theorem t422680_422684 : SumOk 7761745 128837 2785 577 768 (-70834) := join (v:=7761745) (i:=128837) (s:=2785) (a:=577) (n:=384) (m:=384) (z:=(-41789)) (w:=(-29045)) t422680_422682 t422682_422684
private theorem t422677_422684 : SumOk 7761745 128837 2785 1 1344 8849 := join (v:=7761745) (i:=128837) (s:=2785) (a:=1) (n:=576) (m:=768) (z:=79683) (w:=(-70834)) t422677_422680 t422680_422684
private theorem t422684_422685 : SumOk 7761745 128837 2785 1345 192 (-965) := Fast.checkedFast (by decide +kernel)
private theorem t422685_422686 : SumOk 7761745 128837 2785 1537 192 (-13636) := Fast.checkedFast (by decide +kernel)
private theorem t422684_422686 : SumOk 7761745 128837 2785 1345 384 (-14601) := join (v:=7761745) (i:=128837) (s:=2785) (a:=1345) (n:=192) (m:=192) (z:=(-965)) (w:=(-13636)) t422684_422685 t422685_422686
private theorem t422686_422687 : SumOk 7761745 128837 2785 1729 192 2256 := Fast.checkedFast (by decide +kernel)
private theorem t422687_422688 : SumOk 7761745 128837 2785 1921 192 5360 := Fast.checkedFast (by decide +kernel)
private theorem t422686_422688 : SumOk 7761745 128837 2785 1729 384 7616 := join (v:=7761745) (i:=128837) (s:=2785) (a:=1729) (n:=192) (m:=192) (z:=2256) (w:=5360) t422686_422687 t422687_422688
private theorem t422684_422688 : SumOk 7761745 128837 2785 1345 768 (-6985) := join (v:=7761745) (i:=128837) (s:=2785) (a:=1345) (n:=384) (m:=384) (z:=(-14601)) (w:=7616) t422684_422686 t422686_422688
private theorem t422688_422689 : SumOk 7761745 128837 2785 2113 192 537 := Fast.checkedFast (by decide +kernel)
private theorem t422689_422690 : SumOk 7761745 128837 2785 2305 192 1029 := Fast.checkedFast (by decide +kernel)
private theorem t422688_422690 : SumOk 7761745 128837 2785 2113 384 1566 := join (v:=7761745) (i:=128837) (s:=2785) (a:=2113) (n:=192) (m:=192) (z:=537) (w:=1029) t422688_422689 t422689_422690
private theorem t422690_422691 : SumOk 7761745 128837 2785 2497 192 (-47) := Fast.checkedFast (by decide +kernel)
private theorem t422691_422692 : SumOk 7761745 128837 2785 2689 97 (-3382) := Fast.checkedFast (by decide +kernel)
private theorem t422690_422692 : SumOk 7761745 128837 2785 2497 289 (-3429) := join (v:=7761745) (i:=128837) (s:=2785) (a:=2497) (n:=192) (m:=97) (z:=(-47)) (w:=(-3382)) t422690_422691 t422691_422692
private theorem t422688_422692 : SumOk 7761745 128837 2785 2113 673 (-1863) := join (v:=7761745) (i:=128837) (s:=2785) (a:=2113) (n:=384) (m:=289) (z:=1566) (w:=(-3429)) t422688_422690 t422690_422692
private theorem t422684_422692 : SumOk 7761745 128837 2785 1345 1441 (-8848) := join (v:=7761745) (i:=128837) (s:=2785) (a:=1345) (n:=768) (m:=673) (z:=(-6985)) (w:=(-1863)) t422684_422688 t422688_422692
private theorem t422677_422692 : SumOk 7761745 128837 2785 1 2785 1 := join (v:=7761745) (i:=128837) (s:=2785) (a:=1) (n:=1344) (m:=1441) (z:=8849) (w:=(-8848)) t422677_422684 t422684_422692
public theorem p19 : SumOk 7761745 128837 2785 1 2785 1 := t422677_422692
private theorem t422692_422693 : SumOk 7760540 128857 2785 1 192 (-106736) := Fast.checkedFast (by decide +kernel)
private theorem t422693_422694 : SumOk 7760540 128857 2785 193 192 112854 := Fast.checkedFast (by decide +kernel)
private theorem t422694_422695 : SumOk 7760540 128857 2785 385 192 73551 := Fast.checkedFast (by decide +kernel)
private theorem t422693_422695 : SumOk 7760540 128857 2785 193 384 186405 := join (v:=7760540) (i:=128857) (s:=2785) (a:=193) (n:=192) (m:=192) (z:=112854) (w:=73551) t422693_422694 t422694_422695
private theorem t422692_422695 : SumOk 7760540 128857 2785 1 576 79669 := join (v:=7760540) (i:=128857) (s:=2785) (a:=1) (n:=192) (m:=384) (z:=(-106736)) (w:=186405) t422692_422693 t422693_422695
private theorem t422695_422696 : SumOk 7760540 128857 2785 577 192 (-78211) := Fast.checkedFast (by decide +kernel)
private theorem t422696_422697 : SumOk 7760540 128857 2785 769 192 36443 := Fast.checkedFast (by decide +kernel)
private theorem t422695_422697 : SumOk 7760540 128857 2785 577 384 (-41768) := join (v:=7760540) (i:=128857) (s:=2785) (a:=577) (n:=192) (m:=192) (z:=(-78211)) (w:=36443) t422695_422696 t422696_422697
private theorem t422697_422698 : SumOk 7760540 128857 2785 961 192 (-51998) := Fast.checkedFast (by decide +kernel)
private theorem t422698_422699 : SumOk 7760540 128857 2785 1153 192 22966 := Fast.checkedFast (by decide +kernel)
private theorem t422697_422699 : SumOk 7760540 128857 2785 961 384 (-29032) := join (v:=7760540) (i:=128857) (s:=2785) (a:=961) (n:=192) (m:=192) (z:=(-51998)) (w:=22966) t422697_422698 t422698_422699
private theorem t422695_422699 : SumOk 7760540 128857 2785 577 768 (-70800) := join (v:=7760540) (i:=128857) (s:=2785) (a:=577) (n:=384) (m:=384) (z:=(-41768)) (w:=(-29032)) t422695_422697 t422697_422699
private theorem t422692_422699 : SumOk 7760540 128857 2785 1 1344 8869 := join (v:=7760540) (i:=128857) (s:=2785) (a:=1) (n:=576) (m:=768) (z:=79669) (w:=(-70800)) t422692_422695 t422695_422699
private theorem t422699_422700 : SumOk 7760540 128857 2785 1345 192 (-974) := Fast.checkedFast (by decide +kernel)
private theorem t422700_422701 : SumOk 7760540 128857 2785 1537 192 (-13635) := Fast.checkedFast (by decide +kernel)
private theorem t422699_422701 : SumOk 7760540 128857 2785 1345 384 (-14609) := join (v:=7760540) (i:=128857) (s:=2785) (a:=1345) (n:=192) (m:=192) (z:=(-974)) (w:=(-13635)) t422699_422700 t422700_422701
private theorem t422701_422702 : SumOk 7760540 128857 2785 1729 192 2251 := Fast.checkedFast (by decide +kernel)
private theorem t422702_422703 : SumOk 7760540 128857 2785 1921 192 5362 := Fast.checkedFast (by decide +kernel)
private theorem t422701_422703 : SumOk 7760540 128857 2785 1729 384 7613 := join (v:=7760540) (i:=128857) (s:=2785) (a:=1729) (n:=192) (m:=192) (z:=2251) (w:=5362) t422701_422702 t422702_422703
private theorem t422699_422703 : SumOk 7760540 128857 2785 1345 768 (-6996) := join (v:=7760540) (i:=128857) (s:=2785) (a:=1345) (n:=384) (m:=384) (z:=(-14609)) (w:=7613) t422699_422701 t422701_422703
private theorem t422703_422704 : SumOk 7760540 128857 2785 2113 192 555 := Fast.checkedFast (by decide +kernel)
private theorem t422704_422705 : SumOk 7760540 128857 2785 2305 192 1009 := Fast.checkedFast (by decide +kernel)
private theorem t422703_422705 : SumOk 7760540 128857 2785 2113 384 1564 := join (v:=7760540) (i:=128857) (s:=2785) (a:=2113) (n:=192) (m:=192) (z:=555) (w:=1009) t422703_422704 t422704_422705
private theorem t422705_422706 : SumOk 7760540 128857 2785 2497 192 (-64) := Fast.checkedFast (by decide +kernel)
private theorem t422706_422707 : SumOk 7760540 128857 2785 2689 97 (-3372) := Fast.checkedFast (by decide +kernel)
private theorem t422705_422707 : SumOk 7760540 128857 2785 2497 289 (-3436) := join (v:=7760540) (i:=128857) (s:=2785) (a:=2497) (n:=192) (m:=97) (z:=(-64)) (w:=(-3372)) t422705_422706 t422706_422707
private theorem t422703_422707 : SumOk 7760540 128857 2785 2113 673 (-1872) := join (v:=7760540) (i:=128857) (s:=2785) (a:=2113) (n:=384) (m:=289) (z:=1564) (w:=(-3436)) t422703_422705 t422705_422707
private theorem t422699_422707 : SumOk 7760540 128857 2785 1345 1441 (-8868) := join (v:=7760540) (i:=128857) (s:=2785) (a:=1345) (n:=768) (m:=673) (z:=(-6996)) (w:=(-1872)) t422699_422703 t422703_422707
private theorem t422692_422707 : SumOk 7760540 128857 2785 1 2785 1 := join (v:=7760540) (i:=128857) (s:=2785) (a:=1) (n:=1344) (m:=1441) (z:=8869) (w:=(-8868)) t422692_422699 t422699_422707
public theorem p20 : SumOk 7760540 128857 2785 1 2785 1 := t422692_422707
private theorem t422707_422708 : SumOk 7760299 128861 2785 1 192 (-106736) := Fast.checkedFast (by decide +kernel)
private theorem t422708_422709 : SumOk 7760299 128861 2785 193 192 112837 := Fast.checkedFast (by decide +kernel)
private theorem t422709_422710 : SumOk 7760299 128861 2785 385 192 73560 := Fast.checkedFast (by decide +kernel)
private theorem t422708_422710 : SumOk 7760299 128861 2785 193 384 186397 := join (v:=7760299) (i:=128861) (s:=2785) (a:=193) (n:=192) (m:=192) (z:=112837) (w:=73560) t422708_422709 t422709_422710
private theorem t422707_422710 : SumOk 7760299 128861 2785 1 576 79661 := join (v:=7760299) (i:=128861) (s:=2785) (a:=1) (n:=192) (m:=384) (z:=(-106736)) (w:=186397) t422707_422708 t422708_422710
private theorem t422710_422711 : SumOk 7760299 128861 2785 577 192 (-78224) := Fast.checkedFast (by decide +kernel)
private theorem t422711_422712 : SumOk 7760299 128861 2785 769 192 36438 := Fast.checkedFast (by decide +kernel)
private theorem t422710_422712 : SumOk 7760299 128861 2785 577 384 (-41786) := join (v:=7760299) (i:=128861) (s:=2785) (a:=577) (n:=192) (m:=192) (z:=(-78224)) (w:=36438) t422710_422711 t422711_422712
private theorem t422712_422713 : SumOk 7760299 128861 2785 961 192 (-51999) := Fast.checkedFast (by decide +kernel)
private theorem t422713_422714 : SumOk 7760299 128861 2785 1153 192 22971 := Fast.checkedFast (by decide +kernel)
private theorem t422712_422714 : SumOk 7760299 128861 2785 961 384 (-29028) := join (v:=7760299) (i:=128861) (s:=2785) (a:=961) (n:=192) (m:=192) (z:=(-51999)) (w:=22971) t422712_422713 t422713_422714
private theorem t422710_422714 : SumOk 7760299 128861 2785 577 768 (-70814) := join (v:=7760299) (i:=128861) (s:=2785) (a:=577) (n:=384) (m:=384) (z:=(-41786)) (w:=(-29028)) t422710_422712 t422712_422714
private theorem t422707_422714 : SumOk 7760299 128861 2785 1 1344 8847 := join (v:=7760299) (i:=128861) (s:=2785) (a:=1) (n:=576) (m:=768) (z:=79661) (w:=(-70814)) t422707_422710 t422710_422714
private theorem t422714_422715 : SumOk 7760299 128861 2785 1345 192 (-963) := Fast.checkedFast (by decide +kernel)
private theorem t422715_422716 : SumOk 7760299 128861 2785 1537 192 (-13634) := Fast.checkedFast (by decide +kernel)
private theorem t422714_422716 : SumOk 7760299 128861 2785 1345 384 (-14597) := join (v:=7760299) (i:=128861) (s:=2785) (a:=1345) (n:=192) (m:=192) (z:=(-963)) (w:=(-13634)) t422714_422715 t422715_422716
private theorem t422716_422717 : SumOk 7760299 128861 2785 1729 192 2247 := Fast.checkedFast (by decide +kernel)
private theorem t422717_422718 : SumOk 7760299 128861 2785 1921 192 5369 := Fast.checkedFast (by decide +kernel)
private theorem t422716_422718 : SumOk 7760299 128861 2785 1729 384 7616 := join (v:=7760299) (i:=128861) (s:=2785) (a:=1729) (n:=192) (m:=192) (z:=2247) (w:=5369) t422716_422717 t422717_422718
private theorem t422714_422718 : SumOk 7760299 128861 2785 1345 768 (-6981) := join (v:=7760299) (i:=128861) (s:=2785) (a:=1345) (n:=384) (m:=384) (z:=(-14597)) (w:=7616) t422714_422716 t422716_422718
private theorem t422718_422719 : SumOk 7760299 128861 2785 2113 192 557 := Fast.checkedFast (by decide +kernel)
private theorem t422719_422720 : SumOk 7760299 128861 2785 2305 192 1015 := Fast.checkedFast (by decide +kernel)
private theorem t422718_422720 : SumOk 7760299 128861 2785 2113 384 1572 := join (v:=7760299) (i:=128861) (s:=2785) (a:=2113) (n:=192) (m:=192) (z:=557) (w:=1015) t422718_422719 t422719_422720
private theorem t422720_422721 : SumOk 7760299 128861 2785 2497 192 (-66) := Fast.checkedFast (by decide +kernel)
private theorem t422721_422722 : SumOk 7760299 128861 2785 2689 97 (-3371) := Fast.checkedFast (by decide +kernel)
private theorem t422720_422722 : SumOk 7760299 128861 2785 2497 289 (-3437) := join (v:=7760299) (i:=128861) (s:=2785) (a:=2497) (n:=192) (m:=97) (z:=(-66)) (w:=(-3371)) t422720_422721 t422721_422722
private theorem t422718_422722 : SumOk 7760299 128861 2785 2113 673 (-1865) := join (v:=7760299) (i:=128861) (s:=2785) (a:=2113) (n:=384) (m:=289) (z:=1572) (w:=(-3437)) t422718_422720 t422720_422722
private theorem t422714_422722 : SumOk 7760299 128861 2785 1345 1441 (-8846) := join (v:=7760299) (i:=128861) (s:=2785) (a:=1345) (n:=768) (m:=673) (z:=(-6981)) (w:=(-1865)) t422714_422718 t422718_422722
private theorem t422707_422722 : SumOk 7760299 128861 2785 1 2785 1 := join (v:=7760299) (i:=128861) (s:=2785) (a:=1) (n:=1344) (m:=1441) (z:=8847) (w:=(-8846)) t422707_422714 t422714_422722
public theorem p21 : SumOk 7760299 128861 2785 1 2785 1 := t422707_422722
private theorem t422722_422723 : SumOk 7759577 128873 2785 1 192 (-106704) := Fast.checkedFast (by decide +kernel)
private theorem t422723_422724 : SumOk 7759577 128873 2785 193 192 112838 := Fast.checkedFast (by decide +kernel)
private theorem t422724_422725 : SumOk 7759577 128873 2785 385 192 73550 := Fast.checkedFast (by decide +kernel)
private theorem t422723_422725 : SumOk 7759577 128873 2785 193 384 186388 := join (v:=7759577) (i:=128873) (s:=2785) (a:=193) (n:=192) (m:=192) (z:=112838) (w:=73550) t422723_422724 t422724_422725
private theorem t422722_422725 : SumOk 7759577 128873 2785 1 576 79684 := join (v:=7759577) (i:=128873) (s:=2785) (a:=1) (n:=192) (m:=384) (z:=(-106704)) (w:=186388) t422722_422723 t422723_422725
private theorem t422725_422726 : SumOk 7759577 128873 2785 577 192 (-78228) := Fast.checkedFast (by decide +kernel)
private theorem t422726_422727 : SumOk 7759577 128873 2785 769 192 36436 := Fast.checkedFast (by decide +kernel)
private theorem t422725_422727 : SumOk 7759577 128873 2785 577 384 (-41792) := join (v:=7759577) (i:=128873) (s:=2785) (a:=577) (n:=192) (m:=192) (z:=(-78228)) (w:=36436) t422725_422726 t422726_422727
private theorem t422727_422728 : SumOk 7759577 128873 2785 961 192 (-52009) := Fast.checkedFast (by decide +kernel)
private theorem t422728_422729 : SumOk 7759577 128873 2785 1153 192 22966 := Fast.checkedFast (by decide +kernel)
private theorem t422727_422729 : SumOk 7759577 128873 2785 961 384 (-29043) := join (v:=7759577) (i:=128873) (s:=2785) (a:=961) (n:=192) (m:=192) (z:=(-52009)) (w:=22966) t422727_422728 t422728_422729
private theorem t422725_422729 : SumOk 7759577 128873 2785 577 768 (-70835) := join (v:=7759577) (i:=128873) (s:=2785) (a:=577) (n:=384) (m:=384) (z:=(-41792)) (w:=(-29043)) t422725_422727 t422727_422729
private theorem t422722_422729 : SumOk 7759577 128873 2785 1 1344 8849 := join (v:=7759577) (i:=128873) (s:=2785) (a:=1) (n:=576) (m:=768) (z:=79684) (w:=(-70835)) t422722_422725 t422725_422729
private theorem t422729_422730 : SumOk 7759577 128873 2785 1345 192 (-977) := Fast.checkedFast (by decide +kernel)
private theorem t422730_422731 : SumOk 7759577 128873 2785 1537 192 (-13629) := Fast.checkedFast (by decide +kernel)
private theorem t422729_422731 : SumOk 7759577 128873 2785 1345 384 (-14606) := join (v:=7759577) (i:=128873) (s:=2785) (a:=1345) (n:=192) (m:=192) (z:=(-977)) (w:=(-13629)) t422729_422730 t422730_422731
private theorem t422731_422732 : SumOk 7759577 128873 2785 1729 192 2246 := Fast.checkedFast (by decide +kernel)
private theorem t422732_422733 : SumOk 7759577 128873 2785 1921 192 5365 := Fast.checkedFast (by decide +kernel)
private theorem t422731_422733 : SumOk 7759577 128873 2785 1729 384 7611 := join (v:=7759577) (i:=128873) (s:=2785) (a:=1729) (n:=192) (m:=192) (z:=2246) (w:=5365) t422731_422732 t422732_422733
private theorem t422729_422733 : SumOk 7759577 128873 2785 1345 768 (-6995) := join (v:=7759577) (i:=128873) (s:=2785) (a:=1345) (n:=384) (m:=384) (z:=(-14606)) (w:=7611) t422729_422731 t422731_422733
private theorem t422733_422734 : SumOk 7759577 128873 2785 2113 192 560 := Fast.checkedFast (by decide +kernel)
private theorem t422734_422735 : SumOk 7759577 128873 2785 2305 192 1019 := Fast.checkedFast (by decide +kernel)
private theorem t422733_422735 : SumOk 7759577 128873 2785 2113 384 1579 := join (v:=7759577) (i:=128873) (s:=2785) (a:=2113) (n:=192) (m:=192) (z:=560) (w:=1019) t422733_422734 t422734_422735
private theorem t422735_422736 : SumOk 7759577 128873 2785 2497 192 (-64) := Fast.checkedFast (by decide +kernel)
private theorem t422736_422737 : SumOk 7759577 128873 2785 2689 97 (-3368) := Fast.checkedFast (by decide +kernel)
private theorem t422735_422737 : SumOk 7759577 128873 2785 2497 289 (-3432) := join (v:=7759577) (i:=128873) (s:=2785) (a:=2497) (n:=192) (m:=97) (z:=(-64)) (w:=(-3368)) t422735_422736 t422736_422737
private theorem t422733_422737 : SumOk 7759577 128873 2785 2113 673 (-1853) := join (v:=7759577) (i:=128873) (s:=2785) (a:=2113) (n:=384) (m:=289) (z:=1579) (w:=(-3432)) t422733_422735 t422735_422737
private theorem t422729_422737 : SumOk 7759577 128873 2785 1345 1441 (-8848) := join (v:=7759577) (i:=128873) (s:=2785) (a:=1345) (n:=768) (m:=673) (z:=(-6995)) (w:=(-1853)) t422729_422733 t422733_422737
private theorem t422722_422737 : SumOk 7759577 128873 2785 1 2785 1 := join (v:=7759577) (i:=128873) (s:=2785) (a:=1) (n:=1344) (m:=1441) (z:=8849) (w:=(-8848)) t422722_422729 t422729_422737
public theorem p22 : SumOk 7759577 128873 2785 1 2785 1 := t422722_422737
private theorem t422737_422738 : SumOk 7759216 128879 2785 1 192 (-106723) := Fast.checkedFast (by decide +kernel)
private theorem t422738_422739 : SumOk 7759216 128879 2785 193 192 112833 := Fast.checkedFast (by decide +kernel)
private theorem t422739_422740 : SumOk 7759216 128879 2785 385 192 73565 := Fast.checkedFast (by decide +kernel)
private theorem t422738_422740 : SumOk 7759216 128879 2785 193 384 186398 := join (v:=7759216) (i:=128879) (s:=2785) (a:=193) (n:=192) (m:=192) (z:=112833) (w:=73565) t422738_422739 t422739_422740
private theorem t422737_422740 : SumOk 7759216 128879 2785 1 576 79675 := join (v:=7759216) (i:=128879) (s:=2785) (a:=1) (n:=192) (m:=384) (z:=(-106723)) (w:=186398) t422737_422738 t422738_422740
private theorem t422740_422741 : SumOk 7759216 128879 2785 577 192 (-78211) := Fast.checkedFast (by decide +kernel)
private theorem t422741_422742 : SumOk 7759216 128879 2785 769 192 36431 := Fast.checkedFast (by decide +kernel)
private theorem t422740_422742 : SumOk 7759216 128879 2785 577 384 (-41780) := join (v:=7759216) (i:=128879) (s:=2785) (a:=577) (n:=192) (m:=192) (z:=(-78211)) (w:=36431) t422740_422741 t422741_422742
private theorem t422742_422743 : SumOk 7759216 128879 2785 961 192 (-52015) := Fast.checkedFast (by decide +kernel)
private theorem t422743_422744 : SumOk 7759216 128879 2785 1153 192 22964 := Fast.checkedFast (by decide +kernel)
private theorem t422742_422744 : SumOk 7759216 128879 2785 961 384 (-29051) := join (v:=7759216) (i:=128879) (s:=2785) (a:=961) (n:=192) (m:=192) (z:=(-52015)) (w:=22964) t422742_422743 t422743_422744
private theorem t422740_422744 : SumOk 7759216 128879 2785 577 768 (-70831) := join (v:=7759216) (i:=128879) (s:=2785) (a:=577) (n:=384) (m:=384) (z:=(-41780)) (w:=(-29051)) t422740_422742 t422742_422744
private theorem t422737_422744 : SumOk 7759216 128879 2785 1 1344 8844 := join (v:=7759216) (i:=128879) (s:=2785) (a:=1) (n:=576) (m:=768) (z:=79675) (w:=(-70831)) t422737_422740 t422740_422744
private theorem t422744_422745 : SumOk 7759216 128879 2785 1345 192 (-981) := Fast.checkedFast (by decide +kernel)
private theorem t422745_422746 : SumOk 7759216 128879 2785 1537 192 (-13631) := Fast.checkedFast (by decide +kernel)
private theorem t422744_422746 : SumOk 7759216 128879 2785 1345 384 (-14612) := join (v:=7759216) (i:=128879) (s:=2785) (a:=1345) (n:=192) (m:=192) (z:=(-981)) (w:=(-13631)) t422744_422745 t422745_422746
private theorem t422746_422747 : SumOk 7759216 128879 2785 1729 192 2243 := Fast.checkedFast (by decide +kernel)
private theorem t422747_422748 : SumOk 7759216 128879 2785 1921 192 5364 := Fast.checkedFast (by decide +kernel)
private theorem t422746_422748 : SumOk 7759216 128879 2785 1729 384 7607 := join (v:=7759216) (i:=128879) (s:=2785) (a:=1729) (n:=192) (m:=192) (z:=2243) (w:=5364) t422746_422747 t422747_422748
private theorem t422744_422748 : SumOk 7759216 128879 2785 1345 768 (-7005) := join (v:=7759216) (i:=128879) (s:=2785) (a:=1345) (n:=384) (m:=384) (z:=(-14612)) (w:=7607) t422744_422746 t422746_422748
private theorem t422748_422749 : SumOk 7759216 128879 2785 2113 192 564 := Fast.checkedFast (by decide +kernel)
private theorem t422749_422750 : SumOk 7759216 128879 2785 2305 192 1024 := Fast.checkedFast (by decide +kernel)
private theorem t422748_422750 : SumOk 7759216 128879 2785 2113 384 1588 := join (v:=7759216) (i:=128879) (s:=2785) (a:=2113) (n:=192) (m:=192) (z:=564) (w:=1024) t422748_422749 t422749_422750
private theorem t422750_422751 : SumOk 7759216 128879 2785 2497 192 (-63) := Fast.checkedFast (by decide +kernel)
private theorem t422751_422752 : SumOk 7759216 128879 2785 2689 97 (-3363) := Fast.checkedFast (by decide +kernel)
private theorem t422750_422752 : SumOk 7759216 128879 2785 2497 289 (-3426) := join (v:=7759216) (i:=128879) (s:=2785) (a:=2497) (n:=192) (m:=97) (z:=(-63)) (w:=(-3363)) t422750_422751 t422751_422752
private theorem t422748_422752 : SumOk 7759216 128879 2785 2113 673 (-1838) := join (v:=7759216) (i:=128879) (s:=2785) (a:=2113) (n:=384) (m:=289) (z:=1588) (w:=(-3426)) t422748_422750 t422750_422752
private theorem t422744_422752 : SumOk 7759216 128879 2785 1345 1441 (-8843) := join (v:=7759216) (i:=128879) (s:=2785) (a:=1345) (n:=768) (m:=673) (z:=(-7005)) (w:=(-1838)) t422744_422748 t422748_422752
private theorem t422737_422752 : SumOk 7759216 128879 2785 1 2785 1 := join (v:=7759216) (i:=128879) (s:=2785) (a:=1) (n:=1344) (m:=1441) (z:=8844) (w:=(-8843)) t422737_422744 t422744_422752
public theorem p23 : SumOk 7759216 128879 2785 1 2785 1 := t422737_422752
private theorem t422752_422753 : SumOk 7759095 128881 2785 1 192 (-106712) := Fast.checkedFast (by decide +kernel)
private theorem t422753_422754 : SumOk 7759095 128881 2785 193 192 112826 := Fast.checkedFast (by decide +kernel)
private theorem t422754_422755 : SumOk 7759095 128881 2785 385 192 73559 := Fast.checkedFast (by decide +kernel)
private theorem t422753_422755 : SumOk 7759095 128881 2785 193 384 186385 := join (v:=7759095) (i:=128881) (s:=2785) (a:=193) (n:=192) (m:=192) (z:=112826) (w:=73559) t422753_422754 t422754_422755
private theorem t422752_422755 : SumOk 7759095 128881 2785 1 576 79673 := join (v:=7759095) (i:=128881) (s:=2785) (a:=1) (n:=192) (m:=384) (z:=(-106712)) (w:=186385) t422752_422753 t422753_422755
private theorem t422755_422756 : SumOk 7759095 128881 2785 577 192 (-78212) := Fast.checkedFast (by decide +kernel)
private theorem t422756_422757 : SumOk 7759095 128881 2785 769 192 36439 := Fast.checkedFast (by decide +kernel)
private theorem t422755_422757 : SumOk 7759095 128881 2785 577 384 (-41773) := join (v:=7759095) (i:=128881) (s:=2785) (a:=577) (n:=192) (m:=192) (z:=(-78212)) (w:=36439) t422755_422756 t422756_422757
private theorem t422757_422758 : SumOk 7759095 128881 2785 961 192 (-52010) := Fast.checkedFast (by decide +kernel)
private theorem t422758_422759 : SumOk 7759095 128881 2785 1153 192 22966 := Fast.checkedFast (by decide +kernel)
private theorem t422757_422759 : SumOk 7759095 128881 2785 961 384 (-29044) := join (v:=7759095) (i:=128881) (s:=2785) (a:=961) (n:=192) (m:=192) (z:=(-52010)) (w:=22966) t422757_422758 t422758_422759
private theorem t422755_422759 : SumOk 7759095 128881 2785 577 768 (-70817) := join (v:=7759095) (i:=128881) (s:=2785) (a:=577) (n:=384) (m:=384) (z:=(-41773)) (w:=(-29044)) t422755_422757 t422757_422759
private theorem t422752_422759 : SumOk 7759095 128881 2785 1 1344 8856 := join (v:=7759095) (i:=128881) (s:=2785) (a:=1) (n:=576) (m:=768) (z:=79673) (w:=(-70817)) t422752_422755 t422755_422759
private theorem t422759_422760 : SumOk 7759095 128881 2785 1345 192 (-980) := Fast.checkedFast (by decide +kernel)
private theorem t422760_422761 : SumOk 7759095 128881 2785 1537 192 (-13631) := Fast.checkedFast (by decide +kernel)
private theorem t422759_422761 : SumOk 7759095 128881 2785 1345 384 (-14611) := join (v:=7759095) (i:=128881) (s:=2785) (a:=1345) (n:=192) (m:=192) (z:=(-980)) (w:=(-13631)) t422759_422760 t422760_422761
private theorem t422761_422762 : SumOk 7759095 128881 2785 1729 192 2245 := Fast.checkedFast (by decide +kernel)
private theorem t422762_422763 : SumOk 7759095 128881 2785 1921 192 5359 := Fast.checkedFast (by decide +kernel)
private theorem t422761_422763 : SumOk 7759095 128881 2785 1729 384 7604 := join (v:=7759095) (i:=128881) (s:=2785) (a:=1729) (n:=192) (m:=192) (z:=2245) (w:=5359) t422761_422762 t422762_422763
private theorem t422759_422763 : SumOk 7759095 128881 2785 1345 768 (-7007) := join (v:=7759095) (i:=128881) (s:=2785) (a:=1345) (n:=384) (m:=384) (z:=(-14611)) (w:=7604) t422759_422761 t422761_422763
private theorem t422763_422764 : SumOk 7759095 128881 2785 2113 192 560 := Fast.checkedFast (by decide +kernel)
private theorem t422764_422765 : SumOk 7759095 128881 2785 2305 192 1018 := Fast.checkedFast (by decide +kernel)
private theorem t422763_422765 : SumOk 7759095 128881 2785 2113 384 1578 := join (v:=7759095) (i:=128881) (s:=2785) (a:=2113) (n:=192) (m:=192) (z:=560) (w:=1018) t422763_422764 t422764_422765
private theorem t422765_422766 : SumOk 7759095 128881 2785 2497 192 (-64) := Fast.checkedFast (by decide +kernel)
private theorem t422766_422767 : SumOk 7759095 128881 2785 2689 97 (-3362) := Fast.checkedFast (by decide +kernel)
private theorem t422765_422767 : SumOk 7759095 128881 2785 2497 289 (-3426) := join (v:=7759095) (i:=128881) (s:=2785) (a:=2497) (n:=192) (m:=97) (z:=(-64)) (w:=(-3362)) t422765_422766 t422766_422767
private theorem t422763_422767 : SumOk 7759095 128881 2785 2113 673 (-1848) := join (v:=7759095) (i:=128881) (s:=2785) (a:=2113) (n:=384) (m:=289) (z:=1578) (w:=(-3426)) t422763_422765 t422765_422767
private theorem t422759_422767 : SumOk 7759095 128881 2785 1345 1441 (-8855) := join (v:=7759095) (i:=128881) (s:=2785) (a:=1345) (n:=768) (m:=673) (z:=(-7007)) (w:=(-1848)) t422759_422763 t422763_422767
private theorem t422752_422767 : SumOk 7759095 128881 2785 1 2785 1 := join (v:=7759095) (i:=128881) (s:=2785) (a:=1) (n:=1344) (m:=1441) (z:=8856) (w:=(-8855)) t422752_422759 t422759_422767
public theorem p24 : SumOk 7759095 128881 2785 1 2785 1 := t422752_422767
private theorem t422767_422768 : SumOk 7757771 128903 2785 1 192 (-106707) := Fast.checkedFast (by decide +kernel)
private theorem t422768_422769 : SumOk 7757771 128903 2785 193 192 112800 := Fast.checkedFast (by decide +kernel)
private theorem t422769_422770 : SumOk 7757771 128903 2785 385 192 73511 := Fast.checkedFast (by decide +kernel)
private theorem t422768_422770 : SumOk 7757771 128903 2785 193 384 186311 := join (v:=7757771) (i:=128903) (s:=2785) (a:=193) (n:=192) (m:=192) (z:=112800) (w:=73511) t422768_422769 t422769_422770
private theorem t422767_422770 : SumOk 7757771 128903 2785 1 576 79604 := join (v:=7757771) (i:=128903) (s:=2785) (a:=1) (n:=192) (m:=384) (z:=(-106707)) (w:=186311) t422767_422768 t422768_422770
private theorem t422770_422771 : SumOk 7757771 128903 2785 577 192 (-78176) := Fast.checkedFast (by decide +kernel)
private theorem t422771_422772 : SumOk 7757771 128903 2785 769 192 36444 := Fast.checkedFast (by decide +kernel)
private theorem t422770_422772 : SumOk 7757771 128903 2785 577 384 (-41732) := join (v:=7757771) (i:=128903) (s:=2785) (a:=577) (n:=192) (m:=192) (z:=(-78176)) (w:=36444) t422770_422771 t422771_422772
private theorem t422772_422773 : SumOk 7757771 128903 2785 961 192 (-51983) := Fast.checkedFast (by decide +kernel)
private theorem t422773_422774 : SumOk 7757771 128903 2785 1153 192 22952 := Fast.checkedFast (by decide +kernel)
private theorem t422772_422774 : SumOk 7757771 128903 2785 961 384 (-29031) := join (v:=7757771) (i:=128903) (s:=2785) (a:=961) (n:=192) (m:=192) (z:=(-51983)) (w:=22952) t422772_422773 t422773_422774
private theorem t422770_422774 : SumOk 7757771 128903 2785 577 768 (-70763) := join (v:=7757771) (i:=128903) (s:=2785) (a:=577) (n:=384) (m:=384) (z:=(-41732)) (w:=(-29031)) t422770_422772 t422772_422774
private theorem t422767_422774 : SumOk 7757771 128903 2785 1 1344 8841 := join (v:=7757771) (i:=128903) (s:=2785) (a:=1) (n:=576) (m:=768) (z:=79604) (w:=(-70763)) t422767_422770 t422770_422774
private theorem t422774_422775 : SumOk 7757771 128903 2785 1345 192 (-971) := Fast.checkedFast (by decide +kernel)
private theorem t422775_422776 : SumOk 7757771 128903 2785 1537 192 (-13610) := Fast.checkedFast (by decide +kernel)
private theorem t422774_422776 : SumOk 7757771 128903 2785 1345 384 (-14581) := join (v:=7757771) (i:=128903) (s:=2785) (a:=1345) (n:=192) (m:=192) (z:=(-971)) (w:=(-13610)) t422774_422775 t422775_422776
private theorem t422776_422777 : SumOk 7757771 128903 2785 1729 192 2243 := Fast.checkedFast (by decide +kernel)
private theorem t422777_422778 : SumOk 7757771 128903 2785 1921 192 5359 := Fast.checkedFast (by decide +kernel)
private theorem t422776_422778 : SumOk 7757771 128903 2785 1729 384 7602 := join (v:=7757771) (i:=128903) (s:=2785) (a:=1729) (n:=192) (m:=192) (z:=2243) (w:=5359) t422776_422777 t422777_422778
private theorem t422774_422778 : SumOk 7757771 128903 2785 1345 768 (-6979) := join (v:=7757771) (i:=128903) (s:=2785) (a:=1345) (n:=384) (m:=384) (z:=(-14581)) (w:=7602) t422774_422776 t422776_422778
private theorem t422778_422779 : SumOk 7757771 128903 2785 2113 192 564 := Fast.checkedFast (by decide +kernel)
private theorem t422779_422780 : SumOk 7757771 128903 2785 2305 192 1016 := Fast.checkedFast (by decide +kernel)
private theorem t422778_422780 : SumOk 7757771 128903 2785 2113 384 1580 := join (v:=7757771) (i:=128903) (s:=2785) (a:=2113) (n:=192) (m:=192) (z:=564) (w:=1016) t422778_422779 t422779_422780
private theorem t422780_422781 : SumOk 7757771 128903 2785 2497 192 (-88) := Fast.checkedFast (by decide +kernel)
private theorem t422781_422782 : SumOk 7757771 128903 2785 2689 97 (-3353) := Fast.checkedFast (by decide +kernel)
private theorem t422780_422782 : SumOk 7757771 128903 2785 2497 289 (-3441) := join (v:=7757771) (i:=128903) (s:=2785) (a:=2497) (n:=192) (m:=97) (z:=(-88)) (w:=(-3353)) t422780_422781 t422781_422782
private theorem t422778_422782 : SumOk 7757771 128903 2785 2113 673 (-1861) := join (v:=7757771) (i:=128903) (s:=2785) (a:=2113) (n:=384) (m:=289) (z:=1580) (w:=(-3441)) t422778_422780 t422780_422782
private theorem t422774_422782 : SumOk 7757771 128903 2785 1345 1441 (-8840) := join (v:=7757771) (i:=128903) (s:=2785) (a:=1345) (n:=768) (m:=673) (z:=(-6979)) (w:=(-1861)) t422774_422778 t422778_422782
private theorem t422767_422782 : SumOk 7757771 128903 2785 1 2785 1 := join (v:=7757771) (i:=128903) (s:=2785) (a:=1) (n:=1344) (m:=1441) (z:=8841) (w:=(-8840)) t422767_422774 t422774_422782
public theorem p25 : SumOk 7757771 128903 2785 1 2785 1 := t422767_422782
private theorem t422782_422783 : SumOk 7756567 128923 2785 1 192 (-106682) := Fast.checkedFast (by decide +kernel)
private theorem t422783_422784 : SumOk 7756567 128923 2785 193 192 112762 := Fast.checkedFast (by decide +kernel)
private theorem t422782_422784 : SumOk 7756567 128923 2785 1 384 6080 := join (v:=7756567) (i:=128923) (s:=2785) (a:=1) (n:=192) (m:=192) (z:=(-106682)) (w:=112762) t422782_422783 t422783_422784
public theorem p26 : SumOk 7756567 128923 2785 1 384 6080 := t422782_422784
end ButheNumeric.SparseBlock1100
