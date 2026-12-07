module
public import FastNumeric
namespace ButheNumeric.SparseBlock1103
private theorem t423552_423553 : SumOk 7723856 129469 2779 961 192 (-51825) := Fast.checkedFast (by decide +kernel)
private theorem t423553_423554 : SumOk 7723856 129469 2779 1153 192 22934 := Fast.checkedFast (by decide +kernel)
private theorem t423552_423554 : SumOk 7723856 129469 2779 961 384 (-28891) := join (v:=7723856) (i:=129469) (s:=2779) (a:=961) (n:=192) (m:=192) (z:=(-51825)) (w:=22934) t423552_423553 t423553_423554
private theorem t423554_423555 : SumOk 7723856 129469 2779 1345 192 (-1008) := Fast.checkedFast (by decide +kernel)
private theorem t423555_423556 : SumOk 7723856 129469 2779 1537 192 (-13547) := Fast.checkedFast (by decide +kernel)
private theorem t423556_423557 : SumOk 7723856 129469 2779 1729 192 2137 := Fast.checkedFast (by decide +kernel)
private theorem t423555_423557 : SumOk 7723856 129469 2779 1537 384 (-11410) := join (v:=7723856) (i:=129469) (s:=2779) (a:=1537) (n:=192) (m:=192) (z:=(-13547)) (w:=2137) t423555_423556 t423556_423557
private theorem t423554_423557 : SumOk 7723856 129469 2779 1345 576 (-12418) := join (v:=7723856) (i:=129469) (s:=2779) (a:=1345) (n:=192) (m:=384) (z:=(-1008)) (w:=(-11410)) t423554_423555 t423555_423557
private theorem t423552_423557 : SumOk 7723856 129469 2779 961 960 (-41309) := join (v:=7723856) (i:=129469) (s:=2779) (a:=961) (n:=384) (m:=576) (z:=(-28891)) (w:=(-12418)) t423552_423554 t423554_423557
private theorem t423557_423558 : SumOk 7723856 129469 2779 1921 192 5383 := Fast.checkedFast (by decide +kernel)
private theorem t423558_423559 : SumOk 7723856 129469 2779 2113 192 787 := Fast.checkedFast (by decide +kernel)
private theorem t423557_423559 : SumOk 7723856 129469 2779 1921 384 6170 := join (v:=7723856) (i:=129469) (s:=2779) (a:=1921) (n:=192) (m:=192) (z:=5383) (w:=787) t423557_423558 t423558_423559
private theorem t423559_423560 : SumOk 7723856 129469 2779 2305 192 886 := Fast.checkedFast (by decide +kernel)
private theorem t423560_423561 : SumOk 7723856 129469 2779 2497 192 (-372) := Fast.checkedFast (by decide +kernel)
private theorem t423561_423562 : SumOk 7723856 129469 2779 2689 91 (-3104) := Fast.checkedFast (by decide +kernel)
private theorem t423560_423562 : SumOk 7723856 129469 2779 2497 283 (-3476) := join (v:=7723856) (i:=129469) (s:=2779) (a:=2497) (n:=192) (m:=91) (z:=(-372)) (w:=(-3104)) t423560_423561 t423561_423562
private theorem t423559_423562 : SumOk 7723856 129469 2779 2305 475 (-2590) := join (v:=7723856) (i:=129469) (s:=2779) (a:=2305) (n:=192) (m:=283) (z:=886) (w:=(-3476)) t423559_423560 t423560_423562
private theorem t423557_423562 : SumOk 7723856 129469 2779 1921 859 3580 := join (v:=7723856) (i:=129469) (s:=2779) (a:=1921) (n:=384) (m:=475) (z:=6170) (w:=(-2590)) t423557_423559 t423559_423562
private theorem t423552_423562 : SumOk 7723856 129469 2779 961 1819 (-37729) := join (v:=7723856) (i:=129469) (s:=2779) (a:=961) (n:=960) (m:=859) (z:=(-41309)) (w:=3580) t423552_423557 t423557_423562
public theorem p0 : SumOk 7723856 129469 2779 961 1819 (-37729) := t423552_423562
private theorem t423562_423563 : SumOk 7722544 129491 2778 1 192 (-106222) := Fast.checkedFast (by decide +kernel)
private theorem t423563_423564 : SumOk 7722544 129491 2778 193 192 112334 := Fast.checkedFast (by decide +kernel)
private theorem t423564_423565 : SumOk 7722544 129491 2778 385 192 73120 := Fast.checkedFast (by decide +kernel)
private theorem t423563_423565 : SumOk 7722544 129491 2778 193 384 185454 := join (v:=7722544) (i:=129491) (s:=2778) (a:=193) (n:=192) (m:=192) (z:=112334) (w:=73120) t423563_423564 t423564_423565
private theorem t423562_423565 : SumOk 7722544 129491 2778 1 576 79232 := join (v:=7722544) (i:=129491) (s:=2778) (a:=1) (n:=192) (m:=384) (z:=(-106222)) (w:=185454) t423562_423563 t423563_423565
private theorem t423565_423566 : SumOk 7722544 129491 2778 577 192 (-77831) := Fast.checkedFast (by decide +kernel)
private theorem t423566_423567 : SumOk 7722544 129491 2778 769 192 36358 := Fast.checkedFast (by decide +kernel)
private theorem t423565_423567 : SumOk 7722544 129491 2778 577 384 (-41473) := join (v:=7722544) (i:=129491) (s:=2778) (a:=577) (n:=192) (m:=192) (z:=(-77831)) (w:=36358) t423565_423566 t423566_423567
private theorem t423567_423568 : SumOk 7722544 129491 2778 961 192 (-51831) := Fast.checkedFast (by decide +kernel)
private theorem t423568_423569 : SumOk 7722544 129491 2778 1153 192 22936 := Fast.checkedFast (by decide +kernel)
private theorem t423567_423569 : SumOk 7722544 129491 2778 961 384 (-28895) := join (v:=7722544) (i:=129491) (s:=2778) (a:=961) (n:=192) (m:=192) (z:=(-51831)) (w:=22936) t423567_423568 t423568_423569
private theorem t423565_423569 : SumOk 7722544 129491 2778 577 768 (-70368) := join (v:=7722544) (i:=129491) (s:=2778) (a:=577) (n:=384) (m:=384) (z:=(-41473)) (w:=(-28895)) t423565_423567 t423567_423569
private theorem t423562_423569 : SumOk 7722544 129491 2778 1 1344 8864 := join (v:=7722544) (i:=129491) (s:=2778) (a:=1) (n:=576) (m:=768) (z:=79232) (w:=(-70368)) t423562_423565 t423565_423569
private theorem t423569_423570 : SumOk 7722544 129491 2778 1345 192 (-1017) := Fast.checkedFast (by decide +kernel)
private theorem t423570_423571 : SumOk 7722544 129491 2778 1537 192 (-13548) := Fast.checkedFast (by decide +kernel)
private theorem t423569_423571 : SumOk 7722544 129491 2778 1345 384 (-14565) := join (v:=7722544) (i:=129491) (s:=2778) (a:=1345) (n:=192) (m:=192) (z:=(-1017)) (w:=(-13548)) t423569_423570 t423570_423571
private theorem t423571_423572 : SumOk 7722544 129491 2778 1729 192 2134 := Fast.checkedFast (by decide +kernel)
private theorem t423572_423573 : SumOk 7722544 129491 2778 1921 192 5377 := Fast.checkedFast (by decide +kernel)
private theorem t423571_423573 : SumOk 7722544 129491 2778 1729 384 7511 := join (v:=7722544) (i:=129491) (s:=2778) (a:=1729) (n:=192) (m:=192) (z:=2134) (w:=5377) t423571_423572 t423572_423573
private theorem t423569_423573 : SumOk 7722544 129491 2778 1345 768 (-7054) := join (v:=7722544) (i:=129491) (s:=2778) (a:=1345) (n:=384) (m:=384) (z:=(-14565)) (w:=7511) t423569_423571 t423571_423573
private theorem t423573_423574 : SumOk 7722544 129491 2778 2113 192 788 := Fast.checkedFast (by decide +kernel)
private theorem t423574_423575 : SumOk 7722544 129491 2778 2305 192 879 := Fast.checkedFast (by decide +kernel)
private theorem t423573_423575 : SumOk 7722544 129491 2778 2113 384 1667 := join (v:=7722544) (i:=129491) (s:=2778) (a:=2113) (n:=192) (m:=192) (z:=788) (w:=879) t423573_423574 t423574_423575
private theorem t423575_423576 : SumOk 7722544 129491 2778 2497 192 (-385) := Fast.checkedFast (by decide +kernel)
private theorem t423576_423577 : SumOk 7722544 129491 2778 2689 90 (-3091) := Fast.checkedFast (by decide +kernel)
private theorem t423575_423577 : SumOk 7722544 129491 2778 2497 282 (-3476) := join (v:=7722544) (i:=129491) (s:=2778) (a:=2497) (n:=192) (m:=90) (z:=(-385)) (w:=(-3091)) t423575_423576 t423576_423577
private theorem t423573_423577 : SumOk 7722544 129491 2778 2113 666 (-1809) := join (v:=7722544) (i:=129491) (s:=2778) (a:=2113) (n:=384) (m:=282) (z:=1667) (w:=(-3476)) t423573_423575 t423575_423577
private theorem t423569_423577 : SumOk 7722544 129491 2778 1345 1434 (-8863) := join (v:=7722544) (i:=129491) (s:=2778) (a:=1345) (n:=768) (m:=666) (z:=(-7054)) (w:=(-1809)) t423569_423573 t423573_423577
private theorem t423562_423577 : SumOk 7722544 129491 2778 1 2778 1 := join (v:=7722544) (i:=129491) (s:=2778) (a:=1) (n:=1344) (m:=1434) (z:=8864) (w:=(-8863)) t423562_423569 t423569_423577
public theorem p1 : SumOk 7722544 129491 2778 1 2778 1 := t423562_423577
private theorem t423577_423578 : SumOk 7722186 129497 2778 1 192 (-106214) := Fast.checkedFast (by decide +kernel)
private theorem t423578_423579 : SumOk 7722186 129497 2778 193 192 112336 := Fast.checkedFast (by decide +kernel)
private theorem t423579_423580 : SumOk 7722186 129497 2778 385 192 73115 := Fast.checkedFast (by decide +kernel)
private theorem t423578_423580 : SumOk 7722186 129497 2778 193 384 185451 := join (v:=7722186) (i:=129497) (s:=2778) (a:=193) (n:=192) (m:=192) (z:=112336) (w:=73115) t423578_423579 t423579_423580
private theorem t423577_423580 : SumOk 7722186 129497 2778 1 576 79237 := join (v:=7722186) (i:=129497) (s:=2778) (a:=1) (n:=192) (m:=384) (z:=(-106214)) (w:=185451) t423577_423578 t423578_423580
private theorem t423580_423581 : SumOk 7722186 129497 2778 577 192 (-77828) := Fast.checkedFast (by decide +kernel)
private theorem t423581_423582 : SumOk 7722186 129497 2778 769 192 36355 := Fast.checkedFast (by decide +kernel)
private theorem t423580_423582 : SumOk 7722186 129497 2778 577 384 (-41473) := join (v:=7722186) (i:=129497) (s:=2778) (a:=577) (n:=192) (m:=192) (z:=(-77828)) (w:=36355) t423580_423581 t423581_423582
private theorem t423582_423583 : SumOk 7722186 129497 2778 961 192 (-51847) := Fast.checkedFast (by decide +kernel)
private theorem t423583_423584 : SumOk 7722186 129497 2778 1153 192 22927 := Fast.checkedFast (by decide +kernel)
private theorem t423582_423584 : SumOk 7722186 129497 2778 961 384 (-28920) := join (v:=7722186) (i:=129497) (s:=2778) (a:=961) (n:=192) (m:=192) (z:=(-51847)) (w:=22927) t423582_423583 t423583_423584
private theorem t423580_423584 : SumOk 7722186 129497 2778 577 768 (-70393) := join (v:=7722186) (i:=129497) (s:=2778) (a:=577) (n:=384) (m:=384) (z:=(-41473)) (w:=(-28920)) t423580_423582 t423582_423584
private theorem t423577_423584 : SumOk 7722186 129497 2778 1 1344 8844 := join (v:=7722186) (i:=129497) (s:=2778) (a:=1) (n:=576) (m:=768) (z:=79237) (w:=(-70393)) t423577_423580 t423580_423584
private theorem t423584_423585 : SumOk 7722186 129497 2778 1345 192 (-1019) := Fast.checkedFast (by decide +kernel)
private theorem t423585_423586 : SumOk 7722186 129497 2778 1537 192 (-13549) := Fast.checkedFast (by decide +kernel)
private theorem t423584_423586 : SumOk 7722186 129497 2778 1345 384 (-14568) := join (v:=7722186) (i:=129497) (s:=2778) (a:=1345) (n:=192) (m:=192) (z:=(-1019)) (w:=(-13549)) t423584_423585 t423585_423586
private theorem t423586_423587 : SumOk 7722186 129497 2778 1729 192 2131 := Fast.checkedFast (by decide +kernel)
private theorem t423587_423588 : SumOk 7722186 129497 2778 1921 192 5379 := Fast.checkedFast (by decide +kernel)
private theorem t423586_423588 : SumOk 7722186 129497 2778 1729 384 7510 := join (v:=7722186) (i:=129497) (s:=2778) (a:=1729) (n:=192) (m:=192) (z:=2131) (w:=5379) t423586_423587 t423587_423588
private theorem t423584_423588 : SumOk 7722186 129497 2778 1345 768 (-7058) := join (v:=7722186) (i:=129497) (s:=2778) (a:=1345) (n:=384) (m:=384) (z:=(-14568)) (w:=7510) t423584_423586 t423586_423588
private theorem t423588_423589 : SumOk 7722186 129497 2778 2113 192 809 := Fast.checkedFast (by decide +kernel)
private theorem t423589_423590 : SumOk 7722186 129497 2778 2305 192 887 := Fast.checkedFast (by decide +kernel)
private theorem t423588_423590 : SumOk 7722186 129497 2778 2113 384 1696 := join (v:=7722186) (i:=129497) (s:=2778) (a:=2113) (n:=192) (m:=192) (z:=809) (w:=887) t423588_423589 t423589_423590
private theorem t423590_423591 : SumOk 7722186 129497 2778 2497 192 (-391) := Fast.checkedFast (by decide +kernel)
private theorem t423591_423592 : SumOk 7722186 129497 2778 2689 90 (-3090) := Fast.checkedFast (by decide +kernel)
private theorem t423590_423592 : SumOk 7722186 129497 2778 2497 282 (-3481) := join (v:=7722186) (i:=129497) (s:=2778) (a:=2497) (n:=192) (m:=90) (z:=(-391)) (w:=(-3090)) t423590_423591 t423591_423592
private theorem t423588_423592 : SumOk 7722186 129497 2778 2113 666 (-1785) := join (v:=7722186) (i:=129497) (s:=2778) (a:=2113) (n:=384) (m:=282) (z:=1696) (w:=(-3481)) t423588_423590 t423590_423592
private theorem t423584_423592 : SumOk 7722186 129497 2778 1345 1434 (-8843) := join (v:=7722186) (i:=129497) (s:=2778) (a:=1345) (n:=768) (m:=666) (z:=(-7058)) (w:=(-1785)) t423584_423588 t423588_423592
private theorem t423577_423592 : SumOk 7722186 129497 2778 1 2778 1 := join (v:=7722186) (i:=129497) (s:=2778) (a:=1) (n:=1344) (m:=1434) (z:=8844) (w:=(-8843)) t423577_423584 t423584_423592
public theorem p2 : SumOk 7722186 129497 2778 1 2778 1 := t423577_423592
private theorem t423592_423593 : SumOk 7722067 129499 2778 1 192 (-106217) := Fast.checkedFast (by decide +kernel)
private theorem t423593_423594 : SumOk 7722067 129499 2778 193 192 112337 := Fast.checkedFast (by decide +kernel)
private theorem t423594_423595 : SumOk 7722067 129499 2778 385 192 73119 := Fast.checkedFast (by decide +kernel)
private theorem t423593_423595 : SumOk 7722067 129499 2778 193 384 185456 := join (v:=7722067) (i:=129499) (s:=2778) (a:=193) (n:=192) (m:=192) (z:=112337) (w:=73119) t423593_423594 t423594_423595
private theorem t423592_423595 : SumOk 7722067 129499 2778 1 576 79239 := join (v:=7722067) (i:=129499) (s:=2778) (a:=1) (n:=192) (m:=384) (z:=(-106217)) (w:=185456) t423592_423593 t423593_423595
private theorem t423595_423596 : SumOk 7722067 129499 2778 577 192 (-77831) := Fast.checkedFast (by decide +kernel)
private theorem t423596_423597 : SumOk 7722067 129499 2778 769 192 36351 := Fast.checkedFast (by decide +kernel)
private theorem t423595_423597 : SumOk 7722067 129499 2778 577 384 (-41480) := join (v:=7722067) (i:=129499) (s:=2778) (a:=577) (n:=192) (m:=192) (z:=(-77831)) (w:=36351) t423595_423596 t423596_423597
private theorem t423597_423598 : SumOk 7722067 129499 2778 961 192 (-51849) := Fast.checkedFast (by decide +kernel)
private theorem t423598_423599 : SumOk 7722067 129499 2778 1153 192 22919 := Fast.checkedFast (by decide +kernel)
private theorem t423597_423599 : SumOk 7722067 129499 2778 961 384 (-28930) := join (v:=7722067) (i:=129499) (s:=2778) (a:=961) (n:=192) (m:=192) (z:=(-51849)) (w:=22919) t423597_423598 t423598_423599
private theorem t423595_423599 : SumOk 7722067 129499 2778 577 768 (-70410) := join (v:=7722067) (i:=129499) (s:=2778) (a:=577) (n:=384) (m:=384) (z:=(-41480)) (w:=(-28930)) t423595_423597 t423597_423599
private theorem t423592_423599 : SumOk 7722067 129499 2778 1 1344 8829 := join (v:=7722067) (i:=129499) (s:=2778) (a:=1) (n:=576) (m:=768) (z:=79239) (w:=(-70410)) t423592_423595 t423595_423599
private theorem t423599_423600 : SumOk 7722067 129499 2778 1345 192 (-1012) := Fast.checkedFast (by decide +kernel)
private theorem t423600_423601 : SumOk 7722067 129499 2778 1537 192 (-13551) := Fast.checkedFast (by decide +kernel)
private theorem t423599_423601 : SumOk 7722067 129499 2778 1345 384 (-14563) := join (v:=7722067) (i:=129499) (s:=2778) (a:=1345) (n:=192) (m:=192) (z:=(-1012)) (w:=(-13551)) t423599_423600 t423600_423601
private theorem t423601_423602 : SumOk 7722067 129499 2778 1729 192 2131 := Fast.checkedFast (by decide +kernel)
private theorem t423602_423603 : SumOk 7722067 129499 2778 1921 192 5384 := Fast.checkedFast (by decide +kernel)
private theorem t423601_423603 : SumOk 7722067 129499 2778 1729 384 7515 := join (v:=7722067) (i:=129499) (s:=2778) (a:=1729) (n:=192) (m:=192) (z:=2131) (w:=5384) t423601_423602 t423602_423603
private theorem t423599_423603 : SumOk 7722067 129499 2778 1345 768 (-7048) := join (v:=7722067) (i:=129499) (s:=2778) (a:=1345) (n:=384) (m:=384) (z:=(-14563)) (w:=7515) t423599_423601 t423601_423603
private theorem t423603_423604 : SumOk 7722067 129499 2778 2113 192 814 := Fast.checkedFast (by decide +kernel)
private theorem t423604_423605 : SumOk 7722067 129499 2778 2305 192 889 := Fast.checkedFast (by decide +kernel)
private theorem t423603_423605 : SumOk 7722067 129499 2778 2113 384 1703 := join (v:=7722067) (i:=129499) (s:=2778) (a:=2113) (n:=192) (m:=192) (z:=814) (w:=889) t423603_423604 t423604_423605
private theorem t423605_423606 : SumOk 7722067 129499 2778 2497 192 (-391) := Fast.checkedFast (by decide +kernel)
private theorem t423606_423607 : SumOk 7722067 129499 2778 2689 90 (-3092) := Fast.checkedFast (by decide +kernel)
private theorem t423605_423607 : SumOk 7722067 129499 2778 2497 282 (-3483) := join (v:=7722067) (i:=129499) (s:=2778) (a:=2497) (n:=192) (m:=90) (z:=(-391)) (w:=(-3092)) t423605_423606 t423606_423607
private theorem t423603_423607 : SumOk 7722067 129499 2778 2113 666 (-1780) := join (v:=7722067) (i:=129499) (s:=2778) (a:=2113) (n:=384) (m:=282) (z:=1703) (w:=(-3483)) t423603_423605 t423605_423607
private theorem t423599_423607 : SumOk 7722067 129499 2778 1345 1434 (-8828) := join (v:=7722067) (i:=129499) (s:=2778) (a:=1345) (n:=768) (m:=666) (z:=(-7048)) (w:=(-1780)) t423599_423603 t423603_423607
private theorem t423592_423607 : SumOk 7722067 129499 2778 1 2778 1 := join (v:=7722067) (i:=129499) (s:=2778) (a:=1) (n:=1344) (m:=1434) (z:=8829) (w:=(-8828)) t423592_423599 t423599_423607
public theorem p3 : SumOk 7722067 129499 2778 1 2778 1 := t423592_423607
private theorem t423607_423608 : SumOk 7721471 129509 2778 1 192 (-106229) := Fast.checkedFast (by decide +kernel)
private theorem t423608_423609 : SumOk 7721471 129509 2778 193 192 112322 := Fast.checkedFast (by decide +kernel)
private theorem t423609_423610 : SumOk 7721471 129509 2778 385 192 73117 := Fast.checkedFast (by decide +kernel)
private theorem t423608_423610 : SumOk 7721471 129509 2778 193 384 185439 := join (v:=7721471) (i:=129509) (s:=2778) (a:=193) (n:=192) (m:=192) (z:=112322) (w:=73117) t423608_423609 t423609_423610
private theorem t423607_423610 : SumOk 7721471 129509 2778 1 576 79210 := join (v:=7721471) (i:=129509) (s:=2778) (a:=1) (n:=192) (m:=384) (z:=(-106229)) (w:=185439) t423607_423608 t423608_423610
private theorem t423610_423611 : SumOk 7721471 129509 2778 577 192 (-77807) := Fast.checkedFast (by decide +kernel)
private theorem t423611_423612 : SumOk 7721471 129509 2778 769 192 36350 := Fast.checkedFast (by decide +kernel)
private theorem t423610_423612 : SumOk 7721471 129509 2778 577 384 (-41457) := join (v:=7721471) (i:=129509) (s:=2778) (a:=577) (n:=192) (m:=192) (z:=(-77807)) (w:=36350) t423610_423611 t423611_423612
private theorem t423612_423613 : SumOk 7721471 129509 2778 961 192 (-51846) := Fast.checkedFast (by decide +kernel)
private theorem t423613_423614 : SumOk 7721471 129509 2778 1153 192 22911 := Fast.checkedFast (by decide +kernel)
private theorem t423612_423614 : SumOk 7721471 129509 2778 961 384 (-28935) := join (v:=7721471) (i:=129509) (s:=2778) (a:=961) (n:=192) (m:=192) (z:=(-51846)) (w:=22911) t423612_423613 t423613_423614
private theorem t423610_423614 : SumOk 7721471 129509 2778 577 768 (-70392) := join (v:=7721471) (i:=129509) (s:=2778) (a:=577) (n:=384) (m:=384) (z:=(-41457)) (w:=(-28935)) t423610_423612 t423612_423614
private theorem t423607_423614 : SumOk 7721471 129509 2778 1 1344 8818 := join (v:=7721471) (i:=129509) (s:=2778) (a:=1) (n:=576) (m:=768) (z:=79210) (w:=(-70392)) t423607_423610 t423610_423614
private theorem t423614_423615 : SumOk 7721471 129509 2778 1345 192 (-1006) := Fast.checkedFast (by decide +kernel)
private theorem t423615_423616 : SumOk 7721471 129509 2778 1537 192 (-13530) := Fast.checkedFast (by decide +kernel)
private theorem t423614_423616 : SumOk 7721471 129509 2778 1345 384 (-14536) := join (v:=7721471) (i:=129509) (s:=2778) (a:=1345) (n:=192) (m:=192) (z:=(-1006)) (w:=(-13530)) t423614_423615 t423615_423616
private theorem t423616_423617 : SumOk 7721471 129509 2778 1729 192 2128 := Fast.checkedFast (by decide +kernel)
private theorem t423617_423618 : SumOk 7721471 129509 2778 1921 192 5393 := Fast.checkedFast (by decide +kernel)
private theorem t423616_423618 : SumOk 7721471 129509 2778 1729 384 7521 := join (v:=7721471) (i:=129509) (s:=2778) (a:=1729) (n:=192) (m:=192) (z:=2128) (w:=5393) t423616_423617 t423617_423618
private theorem t423614_423618 : SumOk 7721471 129509 2778 1345 768 (-7015) := join (v:=7721471) (i:=129509) (s:=2778) (a:=1345) (n:=384) (m:=384) (z:=(-14536)) (w:=7521) t423614_423616 t423616_423618
private theorem t423618_423619 : SumOk 7721471 129509 2778 2113 192 806 := Fast.checkedFast (by decide +kernel)
private theorem t423619_423620 : SumOk 7721471 129509 2778 2305 192 870 := Fast.checkedFast (by decide +kernel)
private theorem t423618_423620 : SumOk 7721471 129509 2778 2113 384 1676 := join (v:=7721471) (i:=129509) (s:=2778) (a:=2113) (n:=192) (m:=192) (z:=806) (w:=870) t423618_423619 t423619_423620
private theorem t423620_423621 : SumOk 7721471 129509 2778 2497 192 (-387) := Fast.checkedFast (by decide +kernel)
private theorem t423621_423622 : SumOk 7721471 129509 2778 2689 90 (-3091) := Fast.checkedFast (by decide +kernel)
private theorem t423620_423622 : SumOk 7721471 129509 2778 2497 282 (-3478) := join (v:=7721471) (i:=129509) (s:=2778) (a:=2497) (n:=192) (m:=90) (z:=(-387)) (w:=(-3091)) t423620_423621 t423621_423622
private theorem t423618_423622 : SumOk 7721471 129509 2778 2113 666 (-1802) := join (v:=7721471) (i:=129509) (s:=2778) (a:=2113) (n:=384) (m:=282) (z:=1676) (w:=(-3478)) t423618_423620 t423620_423622
private theorem t423614_423622 : SumOk 7721471 129509 2778 1345 1434 (-8817) := join (v:=7721471) (i:=129509) (s:=2778) (a:=1345) (n:=768) (m:=666) (z:=(-7015)) (w:=(-1802)) t423614_423618 t423618_423622
private theorem t423607_423622 : SumOk 7721471 129509 2778 1 2778 1 := join (v:=7721471) (i:=129509) (s:=2778) (a:=1) (n:=1344) (m:=1434) (z:=8818) (w:=(-8817)) t423607_423614 t423614_423622
public theorem p4 : SumOk 7721471 129509 2778 1 2778 1 := t423607_423622
private theorem t423622_423623 : SumOk 7720994 129517 2778 1 192 (-106238) := Fast.checkedFast (by decide +kernel)
private theorem t423623_423624 : SumOk 7720994 129517 2778 193 192 112329 := Fast.checkedFast (by decide +kernel)
private theorem t423624_423625 : SumOk 7720994 129517 2778 385 192 73104 := Fast.checkedFast (by decide +kernel)
private theorem t423623_423625 : SumOk 7720994 129517 2778 193 384 185433 := join (v:=7720994) (i:=129517) (s:=2778) (a:=193) (n:=192) (m:=192) (z:=112329) (w:=73104) t423623_423624 t423624_423625
private theorem t423622_423625 : SumOk 7720994 129517 2778 1 576 79195 := join (v:=7720994) (i:=129517) (s:=2778) (a:=1) (n:=192) (m:=384) (z:=(-106238)) (w:=185433) t423622_423623 t423623_423625
private theorem t423625_423626 : SumOk 7720994 129517 2778 577 192 (-77800) := Fast.checkedFast (by decide +kernel)
private theorem t423626_423627 : SumOk 7720994 129517 2778 769 192 36343 := Fast.checkedFast (by decide +kernel)
private theorem t423625_423627 : SumOk 7720994 129517 2778 577 384 (-41457) := join (v:=7720994) (i:=129517) (s:=2778) (a:=577) (n:=192) (m:=192) (z:=(-77800)) (w:=36343) t423625_423626 t423626_423627
private theorem t423627_423628 : SumOk 7720994 129517 2778 961 192 (-51850) := Fast.checkedFast (by decide +kernel)
private theorem t423628_423629 : SumOk 7720994 129517 2778 1153 192 22925 := Fast.checkedFast (by decide +kernel)
private theorem t423627_423629 : SumOk 7720994 129517 2778 961 384 (-28925) := join (v:=7720994) (i:=129517) (s:=2778) (a:=961) (n:=192) (m:=192) (z:=(-51850)) (w:=22925) t423627_423628 t423628_423629
private theorem t423625_423629 : SumOk 7720994 129517 2778 577 768 (-70382) := join (v:=7720994) (i:=129517) (s:=2778) (a:=577) (n:=384) (m:=384) (z:=(-41457)) (w:=(-28925)) t423625_423627 t423627_423629
private theorem t423622_423629 : SumOk 7720994 129517 2778 1 1344 8813 := join (v:=7720994) (i:=129517) (s:=2778) (a:=1) (n:=576) (m:=768) (z:=79195) (w:=(-70382)) t423622_423625 t423625_423629
private theorem t423629_423630 : SumOk 7720994 129517 2778 1345 192 (-1008) := Fast.checkedFast (by decide +kernel)
private theorem t423630_423631 : SumOk 7720994 129517 2778 1537 192 (-13537) := Fast.checkedFast (by decide +kernel)
private theorem t423629_423631 : SumOk 7720994 129517 2778 1345 384 (-14545) := join (v:=7720994) (i:=129517) (s:=2778) (a:=1345) (n:=192) (m:=192) (z:=(-1008)) (w:=(-13537)) t423629_423630 t423630_423631
private theorem t423631_423632 : SumOk 7720994 129517 2778 1729 192 2135 := Fast.checkedFast (by decide +kernel)
private theorem t423632_423633 : SumOk 7720994 129517 2778 1921 192 5399 := Fast.checkedFast (by decide +kernel)
private theorem t423631_423633 : SumOk 7720994 129517 2778 1729 384 7534 := join (v:=7720994) (i:=129517) (s:=2778) (a:=1729) (n:=192) (m:=192) (z:=2135) (w:=5399) t423631_423632 t423632_423633
private theorem t423629_423633 : SumOk 7720994 129517 2778 1345 768 (-7011) := join (v:=7720994) (i:=129517) (s:=2778) (a:=1345) (n:=384) (m:=384) (z:=(-14545)) (w:=7534) t423629_423631 t423631_423633
private theorem t423633_423634 : SumOk 7720994 129517 2778 2113 192 798 := Fast.checkedFast (by decide +kernel)
private theorem t423634_423635 : SumOk 7720994 129517 2778 2305 192 875 := Fast.checkedFast (by decide +kernel)
private theorem t423633_423635 : SumOk 7720994 129517 2778 2113 384 1673 := join (v:=7720994) (i:=129517) (s:=2778) (a:=2113) (n:=192) (m:=192) (z:=798) (w:=875) t423633_423634 t423634_423635
private theorem t423635_423636 : SumOk 7720994 129517 2778 2497 192 (-390) := Fast.checkedFast (by decide +kernel)
private theorem t423636_423637 : SumOk 7720994 129517 2778 2689 90 (-3084) := Fast.checkedFast (by decide +kernel)
private theorem t423635_423637 : SumOk 7720994 129517 2778 2497 282 (-3474) := join (v:=7720994) (i:=129517) (s:=2778) (a:=2497) (n:=192) (m:=90) (z:=(-390)) (w:=(-3084)) t423635_423636 t423636_423637
private theorem t423633_423637 : SumOk 7720994 129517 2778 2113 666 (-1801) := join (v:=7720994) (i:=129517) (s:=2778) (a:=2113) (n:=384) (m:=282) (z:=1673) (w:=(-3474)) t423633_423635 t423635_423637
private theorem t423629_423637 : SumOk 7720994 129517 2778 1345 1434 (-8812) := join (v:=7720994) (i:=129517) (s:=2778) (a:=1345) (n:=768) (m:=666) (z:=(-7011)) (w:=(-1801)) t423629_423633 t423633_423637
private theorem t423622_423637 : SumOk 7720994 129517 2778 1 2778 1 := join (v:=7720994) (i:=129517) (s:=2778) (a:=1) (n:=1344) (m:=1434) (z:=8813) (w:=(-8812)) t423622_423629 t423629_423637
public theorem p5 : SumOk 7720994 129517 2778 1 2778 1 := t423622_423637
private theorem t423637_423638 : SumOk 7720398 129527 2778 1 192 (-106189) := Fast.checkedFast (by decide +kernel)
private theorem t423638_423639 : SumOk 7720398 129527 2778 193 192 112301 := Fast.checkedFast (by decide +kernel)
private theorem t423639_423640 : SumOk 7720398 129527 2778 385 192 73072 := Fast.checkedFast (by decide +kernel)
private theorem t423638_423640 : SumOk 7720398 129527 2778 193 384 185373 := join (v:=7720398) (i:=129527) (s:=2778) (a:=193) (n:=192) (m:=192) (z:=112301) (w:=73072) t423638_423639 t423639_423640
private theorem t423637_423640 : SumOk 7720398 129527 2778 1 576 79184 := join (v:=7720398) (i:=129527) (s:=2778) (a:=1) (n:=192) (m:=384) (z:=(-106189)) (w:=185373) t423637_423638 t423638_423640
private theorem t423640_423641 : SumOk 7720398 129527 2778 577 192 (-77796) := Fast.checkedFast (by decide +kernel)
private theorem t423641_423642 : SumOk 7720398 129527 2778 769 192 36348 := Fast.checkedFast (by decide +kernel)
private theorem t423640_423642 : SumOk 7720398 129527 2778 577 384 (-41448) := join (v:=7720398) (i:=129527) (s:=2778) (a:=577) (n:=192) (m:=192) (z:=(-77796)) (w:=36348) t423640_423641 t423641_423642
private theorem t423642_423643 : SumOk 7720398 129527 2778 961 192 (-51822) := Fast.checkedFast (by decide +kernel)
private theorem t423643_423644 : SumOk 7720398 129527 2778 1153 192 22930 := Fast.checkedFast (by decide +kernel)
private theorem t423642_423644 : SumOk 7720398 129527 2778 961 384 (-28892) := join (v:=7720398) (i:=129527) (s:=2778) (a:=961) (n:=192) (m:=192) (z:=(-51822)) (w:=22930) t423642_423643 t423643_423644
private theorem t423640_423644 : SumOk 7720398 129527 2778 577 768 (-70340) := join (v:=7720398) (i:=129527) (s:=2778) (a:=577) (n:=384) (m:=384) (z:=(-41448)) (w:=(-28892)) t423640_423642 t423642_423644
private theorem t423637_423644 : SumOk 7720398 129527 2778 1 1344 8844 := join (v:=7720398) (i:=129527) (s:=2778) (a:=1) (n:=576) (m:=768) (z:=79184) (w:=(-70340)) t423637_423640 t423640_423644
private theorem t423644_423645 : SumOk 7720398 129527 2778 1345 192 (-1010) := Fast.checkedFast (by decide +kernel)
private theorem t423645_423646 : SumOk 7720398 129527 2778 1537 192 (-13552) := Fast.checkedFast (by decide +kernel)
private theorem t423644_423646 : SumOk 7720398 129527 2778 1345 384 (-14562) := join (v:=7720398) (i:=129527) (s:=2778) (a:=1345) (n:=192) (m:=192) (z:=(-1010)) (w:=(-13552)) t423644_423645 t423645_423646
private theorem t423646_423647 : SumOk 7720398 129527 2778 1729 192 2134 := Fast.checkedFast (by decide +kernel)
private theorem t423647_423648 : SumOk 7720398 129527 2778 1921 192 5388 := Fast.checkedFast (by decide +kernel)
private theorem t423646_423648 : SumOk 7720398 129527 2778 1729 384 7522 := join (v:=7720398) (i:=129527) (s:=2778) (a:=1729) (n:=192) (m:=192) (z:=2134) (w:=5388) t423646_423647 t423647_423648
private theorem t423644_423648 : SumOk 7720398 129527 2778 1345 768 (-7040) := join (v:=7720398) (i:=129527) (s:=2778) (a:=1345) (n:=384) (m:=384) (z:=(-14562)) (w:=7522) t423644_423646 t423646_423648
private theorem t423648_423649 : SumOk 7720398 129527 2778 2113 192 803 := Fast.checkedFast (by decide +kernel)
private theorem t423649_423650 : SumOk 7720398 129527 2778 2305 192 868 := Fast.checkedFast (by decide +kernel)
private theorem t423648_423650 : SumOk 7720398 129527 2778 2113 384 1671 := join (v:=7720398) (i:=129527) (s:=2778) (a:=2113) (n:=192) (m:=192) (z:=803) (w:=868) t423648_423649 t423649_423650
private theorem t423650_423651 : SumOk 7720398 129527 2778 2497 192 (-391) := Fast.checkedFast (by decide +kernel)
private theorem t423651_423652 : SumOk 7720398 129527 2778 2689 90 (-3083) := Fast.checkedFast (by decide +kernel)
private theorem t423650_423652 : SumOk 7720398 129527 2778 2497 282 (-3474) := join (v:=7720398) (i:=129527) (s:=2778) (a:=2497) (n:=192) (m:=90) (z:=(-391)) (w:=(-3083)) t423650_423651 t423651_423652
private theorem t423648_423652 : SumOk 7720398 129527 2778 2113 666 (-1803) := join (v:=7720398) (i:=129527) (s:=2778) (a:=2113) (n:=384) (m:=282) (z:=1671) (w:=(-3474)) t423648_423650 t423650_423652
private theorem t423644_423652 : SumOk 7720398 129527 2778 1345 1434 (-8843) := join (v:=7720398) (i:=129527) (s:=2778) (a:=1345) (n:=768) (m:=666) (z:=(-7040)) (w:=(-1803)) t423644_423648 t423648_423652
private theorem t423637_423652 : SumOk 7720398 129527 2778 1 2778 1 := join (v:=7720398) (i:=129527) (s:=2778) (a:=1) (n:=1344) (m:=1434) (z:=8844) (w:=(-8843)) t423637_423644 t423644_423652
public theorem p6 : SumOk 7720398 129527 2778 1 2778 1 := t423637_423652
private theorem t423652_423653 : SumOk 7720278 129529 2778 1 192 (-106171) := Fast.checkedFast (by decide +kernel)
private theorem t423653_423654 : SumOk 7720278 129529 2778 193 192 112282 := Fast.checkedFast (by decide +kernel)
private theorem t423654_423655 : SumOk 7720278 129529 2778 385 192 73066 := Fast.checkedFast (by decide +kernel)
private theorem t423653_423655 : SumOk 7720278 129529 2778 193 384 185348 := join (v:=7720278) (i:=129529) (s:=2778) (a:=193) (n:=192) (m:=192) (z:=112282) (w:=73066) t423653_423654 t423654_423655
private theorem t423652_423655 : SumOk 7720278 129529 2778 1 576 79177 := join (v:=7720278) (i:=129529) (s:=2778) (a:=1) (n:=192) (m:=384) (z:=(-106171)) (w:=185348) t423652_423653 t423653_423655
private theorem t423655_423656 : SumOk 7720278 129529 2778 577 192 (-77799) := Fast.checkedFast (by decide +kernel)
private theorem t423656_423657 : SumOk 7720278 129529 2778 769 192 36344 := Fast.checkedFast (by decide +kernel)
private theorem t423655_423657 : SumOk 7720278 129529 2778 577 384 (-41455) := join (v:=7720278) (i:=129529) (s:=2778) (a:=577) (n:=192) (m:=192) (z:=(-77799)) (w:=36344) t423655_423656 t423656_423657
private theorem t423657_423658 : SumOk 7720278 129529 2778 961 192 (-51821) := Fast.checkedFast (by decide +kernel)
private theorem t423658_423659 : SumOk 7720278 129529 2778 1153 192 22933 := Fast.checkedFast (by decide +kernel)
private theorem t423657_423659 : SumOk 7720278 129529 2778 961 384 (-28888) := join (v:=7720278) (i:=129529) (s:=2778) (a:=961) (n:=192) (m:=192) (z:=(-51821)) (w:=22933) t423657_423658 t423658_423659
private theorem t423655_423659 : SumOk 7720278 129529 2778 577 768 (-70343) := join (v:=7720278) (i:=129529) (s:=2778) (a:=577) (n:=384) (m:=384) (z:=(-41455)) (w:=(-28888)) t423655_423657 t423657_423659
private theorem t423652_423659 : SumOk 7720278 129529 2778 1 1344 8834 := join (v:=7720278) (i:=129529) (s:=2778) (a:=1) (n:=576) (m:=768) (z:=79177) (w:=(-70343)) t423652_423655 t423655_423659
private theorem t423659_423660 : SumOk 7720278 129529 2778 1345 192 (-1009) := Fast.checkedFast (by decide +kernel)
private theorem t423660_423661 : SumOk 7720278 129529 2778 1537 192 (-13552) := Fast.checkedFast (by decide +kernel)
private theorem t423659_423661 : SumOk 7720278 129529 2778 1345 384 (-14561) := join (v:=7720278) (i:=129529) (s:=2778) (a:=1345) (n:=192) (m:=192) (z:=(-1009)) (w:=(-13552)) t423659_423660 t423660_423661
private theorem t423661_423662 : SumOk 7720278 129529 2778 1729 192 2135 := Fast.checkedFast (by decide +kernel)
private theorem t423662_423663 : SumOk 7720278 129529 2778 1921 192 5395 := Fast.checkedFast (by decide +kernel)
private theorem t423661_423663 : SumOk 7720278 129529 2778 1729 384 7530 := join (v:=7720278) (i:=129529) (s:=2778) (a:=1729) (n:=192) (m:=192) (z:=2135) (w:=5395) t423661_423662 t423662_423663
private theorem t423659_423663 : SumOk 7720278 129529 2778 1345 768 (-7031) := join (v:=7720278) (i:=129529) (s:=2778) (a:=1345) (n:=384) (m:=384) (z:=(-14561)) (w:=7530) t423659_423661 t423661_423663
private theorem t423663_423664 : SumOk 7720278 129529 2778 2113 192 800 := Fast.checkedFast (by decide +kernel)
private theorem t423664_423665 : SumOk 7720278 129529 2778 2305 192 871 := Fast.checkedFast (by decide +kernel)
private theorem t423663_423665 : SumOk 7720278 129529 2778 2113 384 1671 := join (v:=7720278) (i:=129529) (s:=2778) (a:=2113) (n:=192) (m:=192) (z:=800) (w:=871) t423663_423664 t423664_423665
private theorem t423665_423666 : SumOk 7720278 129529 2778 2497 192 (-393) := Fast.checkedFast (by decide +kernel)
private theorem t423666_423667 : SumOk 7720278 129529 2778 2689 90 (-3080) := Fast.checkedFast (by decide +kernel)
private theorem t423665_423667 : SumOk 7720278 129529 2778 2497 282 (-3473) := join (v:=7720278) (i:=129529) (s:=2778) (a:=2497) (n:=192) (m:=90) (z:=(-393)) (w:=(-3080)) t423665_423666 t423666_423667
private theorem t423663_423667 : SumOk 7720278 129529 2778 2113 666 (-1802) := join (v:=7720278) (i:=129529) (s:=2778) (a:=2113) (n:=384) (m:=282) (z:=1671) (w:=(-3473)) t423663_423665 t423665_423667
private theorem t423659_423667 : SumOk 7720278 129529 2778 1345 1434 (-8833) := join (v:=7720278) (i:=129529) (s:=2778) (a:=1345) (n:=768) (m:=666) (z:=(-7031)) (w:=(-1802)) t423659_423663 t423663_423667
private theorem t423652_423667 : SumOk 7720278 129529 2778 1 2778 1 := join (v:=7720278) (i:=129529) (s:=2778) (a:=1) (n:=1344) (m:=1434) (z:=8834) (w:=(-8833)) t423652_423659 t423659_423667
public theorem p7 : SumOk 7720278 129529 2778 1 2778 1 := t423652_423667
private theorem t423667_423668 : SumOk 7720040 129533 2778 1 192 (-106165) := Fast.checkedFast (by decide +kernel)
private theorem t423668_423669 : SumOk 7720040 129533 2778 193 192 112275 := Fast.checkedFast (by decide +kernel)
private theorem t423669_423670 : SumOk 7720040 129533 2778 385 192 73069 := Fast.checkedFast (by decide +kernel)
private theorem t423668_423670 : SumOk 7720040 129533 2778 193 384 185344 := join (v:=7720040) (i:=129533) (s:=2778) (a:=193) (n:=192) (m:=192) (z:=112275) (w:=73069) t423668_423669 t423669_423670
private theorem t423667_423670 : SumOk 7720040 129533 2778 1 576 79179 := join (v:=7720040) (i:=129533) (s:=2778) (a:=1) (n:=192) (m:=384) (z:=(-106165)) (w:=185344) t423667_423668 t423668_423670
private theorem t423670_423671 : SumOk 7720040 129533 2778 577 192 (-77794) := Fast.checkedFast (by decide +kernel)
private theorem t423671_423672 : SumOk 7720040 129533 2778 769 192 36337 := Fast.checkedFast (by decide +kernel)
private theorem t423670_423672 : SumOk 7720040 129533 2778 577 384 (-41457) := join (v:=7720040) (i:=129533) (s:=2778) (a:=577) (n:=192) (m:=192) (z:=(-77794)) (w:=36337) t423670_423671 t423671_423672
private theorem t423672_423673 : SumOk 7720040 129533 2778 961 192 (-51827) := Fast.checkedFast (by decide +kernel)
private theorem t423673_423674 : SumOk 7720040 129533 2778 1153 192 22933 := Fast.checkedFast (by decide +kernel)
private theorem t423672_423674 : SumOk 7720040 129533 2778 961 384 (-28894) := join (v:=7720040) (i:=129533) (s:=2778) (a:=961) (n:=192) (m:=192) (z:=(-51827)) (w:=22933) t423672_423673 t423673_423674
private theorem t423670_423674 : SumOk 7720040 129533 2778 577 768 (-70351) := join (v:=7720040) (i:=129533) (s:=2778) (a:=577) (n:=384) (m:=384) (z:=(-41457)) (w:=(-28894)) t423670_423672 t423672_423674
private theorem t423667_423674 : SumOk 7720040 129533 2778 1 1344 8828 := join (v:=7720040) (i:=129533) (s:=2778) (a:=1) (n:=576) (m:=768) (z:=79179) (w:=(-70351)) t423667_423670 t423670_423674
private theorem t423674_423675 : SumOk 7720040 129533 2778 1345 192 (-1003) := Fast.checkedFast (by decide +kernel)
private theorem t423675_423676 : SumOk 7720040 129533 2778 1537 192 (-13544) := Fast.checkedFast (by decide +kernel)
private theorem t423674_423676 : SumOk 7720040 129533 2778 1345 384 (-14547) := join (v:=7720040) (i:=129533) (s:=2778) (a:=1345) (n:=192) (m:=192) (z:=(-1003)) (w:=(-13544)) t423674_423675 t423675_423676
private theorem t423676_423677 : SumOk 7720040 129533 2778 1729 192 2129 := Fast.checkedFast (by decide +kernel)
private theorem t423677_423678 : SumOk 7720040 129533 2778 1921 192 5394 := Fast.checkedFast (by decide +kernel)
private theorem t423676_423678 : SumOk 7720040 129533 2778 1729 384 7523 := join (v:=7720040) (i:=129533) (s:=2778) (a:=1729) (n:=192) (m:=192) (z:=2129) (w:=5394) t423676_423677 t423677_423678
private theorem t423674_423678 : SumOk 7720040 129533 2778 1345 768 (-7024) := join (v:=7720040) (i:=129533) (s:=2778) (a:=1345) (n:=384) (m:=384) (z:=(-14547)) (w:=7523) t423674_423676 t423676_423678
private theorem t423678_423679 : SumOk 7720040 129533 2778 2113 192 812 := Fast.checkedFast (by decide +kernel)
private theorem t423679_423680 : SumOk 7720040 129533 2778 2305 192 865 := Fast.checkedFast (by decide +kernel)
private theorem t423678_423680 : SumOk 7720040 129533 2778 2113 384 1677 := join (v:=7720040) (i:=129533) (s:=2778) (a:=2113) (n:=192) (m:=192) (z:=812) (w:=865) t423678_423679 t423679_423680
private theorem t423680_423681 : SumOk 7720040 129533 2778 2497 192 (-401) := Fast.checkedFast (by decide +kernel)
private theorem t423681_423682 : SumOk 7720040 129533 2778 2689 90 (-3079) := Fast.checkedFast (by decide +kernel)
private theorem t423680_423682 : SumOk 7720040 129533 2778 2497 282 (-3480) := join (v:=7720040) (i:=129533) (s:=2778) (a:=2497) (n:=192) (m:=90) (z:=(-401)) (w:=(-3079)) t423680_423681 t423681_423682
private theorem t423678_423682 : SumOk 7720040 129533 2778 2113 666 (-1803) := join (v:=7720040) (i:=129533) (s:=2778) (a:=2113) (n:=384) (m:=282) (z:=1677) (w:=(-3480)) t423678_423680 t423680_423682
private theorem t423674_423682 : SumOk 7720040 129533 2778 1345 1434 (-8827) := join (v:=7720040) (i:=129533) (s:=2778) (a:=1345) (n:=768) (m:=666) (z:=(-7024)) (w:=(-1803)) t423674_423678 t423678_423682
private theorem t423667_423682 : SumOk 7720040 129533 2778 1 2778 1 := join (v:=7720040) (i:=129533) (s:=2778) (a:=1) (n:=1344) (m:=1434) (z:=8828) (w:=(-8827)) t423667_423674 t423674_423682
public theorem p8 : SumOk 7720040 129533 2778 1 2778 1 := t423667_423682
private theorem t423682_423683 : SumOk 7719682 129539 2778 1 192 (-106151) := Fast.checkedFast (by decide +kernel)
private theorem t423683_423684 : SumOk 7719682 129539 2778 193 192 112257 := Fast.checkedFast (by decide +kernel)
private theorem t423684_423685 : SumOk 7719682 129539 2778 385 192 73051 := Fast.checkedFast (by decide +kernel)
private theorem t423683_423685 : SumOk 7719682 129539 2778 193 384 185308 := join (v:=7719682) (i:=129539) (s:=2778) (a:=193) (n:=192) (m:=192) (z:=112257) (w:=73051) t423683_423684 t423684_423685
private theorem t423682_423685 : SumOk 7719682 129539 2778 1 576 79157 := join (v:=7719682) (i:=129539) (s:=2778) (a:=1) (n:=192) (m:=384) (z:=(-106151)) (w:=185308) t423682_423683 t423683_423685
private theorem t423685_423686 : SumOk 7719682 129539 2778 577 192 (-77787) := Fast.checkedFast (by decide +kernel)
private theorem t423686_423687 : SumOk 7719682 129539 2778 769 192 36347 := Fast.checkedFast (by decide +kernel)
private theorem t423685_423687 : SumOk 7719682 129539 2778 577 384 (-41440) := join (v:=7719682) (i:=129539) (s:=2778) (a:=577) (n:=192) (m:=192) (z:=(-77787)) (w:=36347) t423685_423686 t423686_423687
private theorem t423687_423688 : SumOk 7719682 129539 2778 961 192 (-51815) := Fast.checkedFast (by decide +kernel)
private theorem t423688_423689 : SumOk 7719682 129539 2778 1153 192 22918 := Fast.checkedFast (by decide +kernel)
private theorem t423687_423689 : SumOk 7719682 129539 2778 961 384 (-28897) := join (v:=7719682) (i:=129539) (s:=2778) (a:=961) (n:=192) (m:=192) (z:=(-51815)) (w:=22918) t423687_423688 t423688_423689
private theorem t423685_423689 : SumOk 7719682 129539 2778 577 768 (-70337) := join (v:=7719682) (i:=129539) (s:=2778) (a:=577) (n:=384) (m:=384) (z:=(-41440)) (w:=(-28897)) t423685_423687 t423687_423689
private theorem t423682_423689 : SumOk 7719682 129539 2778 1 1344 8820 := join (v:=7719682) (i:=129539) (s:=2778) (a:=1) (n:=576) (m:=768) (z:=79157) (w:=(-70337)) t423682_423685 t423685_423689
private theorem t423689_423690 : SumOk 7719682 129539 2778 1345 192 (-999) := Fast.checkedFast (by decide +kernel)
private theorem t423690_423691 : SumOk 7719682 129539 2778 1537 192 (-13544) := Fast.checkedFast (by decide +kernel)
private theorem t423689_423691 : SumOk 7719682 129539 2778 1345 384 (-14543) := join (v:=7719682) (i:=129539) (s:=2778) (a:=1345) (n:=192) (m:=192) (z:=(-999)) (w:=(-13544)) t423689_423690 t423690_423691
private theorem t423691_423692 : SumOk 7719682 129539 2778 1729 192 2133 := Fast.checkedFast (by decide +kernel)
private theorem t423692_423693 : SumOk 7719682 129539 2778 1921 192 5394 := Fast.checkedFast (by decide +kernel)
private theorem t423691_423693 : SumOk 7719682 129539 2778 1729 384 7527 := join (v:=7719682) (i:=129539) (s:=2778) (a:=1729) (n:=192) (m:=192) (z:=2133) (w:=5394) t423691_423692 t423692_423693
private theorem t423689_423693 : SumOk 7719682 129539 2778 1345 768 (-7016) := join (v:=7719682) (i:=129539) (s:=2778) (a:=1345) (n:=384) (m:=384) (z:=(-14543)) (w:=7527) t423689_423691 t423691_423693
private theorem t423693_423694 : SumOk 7719682 129539 2778 2113 192 812 := Fast.checkedFast (by decide +kernel)
private theorem t423694_423695 : SumOk 7719682 129539 2778 2305 192 864 := Fast.checkedFast (by decide +kernel)
private theorem t423693_423695 : SumOk 7719682 129539 2778 2113 384 1676 := join (v:=7719682) (i:=129539) (s:=2778) (a:=2113) (n:=192) (m:=192) (z:=812) (w:=864) t423693_423694 t423694_423695
private theorem t423695_423696 : SumOk 7719682 129539 2778 2497 192 (-407) := Fast.checkedFast (by decide +kernel)
private theorem t423696_423697 : SumOk 7719682 129539 2778 2689 90 (-3072) := Fast.checkedFast (by decide +kernel)
private theorem t423695_423697 : SumOk 7719682 129539 2778 2497 282 (-3479) := join (v:=7719682) (i:=129539) (s:=2778) (a:=2497) (n:=192) (m:=90) (z:=(-407)) (w:=(-3072)) t423695_423696 t423696_423697
private theorem t423693_423697 : SumOk 7719682 129539 2778 2113 666 (-1803) := join (v:=7719682) (i:=129539) (s:=2778) (a:=2113) (n:=384) (m:=282) (z:=1676) (w:=(-3479)) t423693_423695 t423695_423697
private theorem t423689_423697 : SumOk 7719682 129539 2778 1345 1434 (-8819) := join (v:=7719682) (i:=129539) (s:=2778) (a:=1345) (n:=768) (m:=666) (z:=(-7016)) (w:=(-1803)) t423689_423693 t423693_423697
private theorem t423682_423697 : SumOk 7719682 129539 2778 1 2778 1 := join (v:=7719682) (i:=129539) (s:=2778) (a:=1) (n:=1344) (m:=1434) (z:=8820) (w:=(-8819)) t423682_423689 t423689_423697
public theorem p9 : SumOk 7719682 129539 2778 1 2778 1 := t423682_423697
private theorem t423697_423698 : SumOk 7718848 129553 2778 1 192 (-106143) := Fast.checkedFast (by decide +kernel)
private theorem t423698_423699 : SumOk 7718848 129553 2778 193 192 112279 := Fast.checkedFast (by decide +kernel)
private theorem t423699_423700 : SumOk 7718848 129553 2778 385 192 73040 := Fast.checkedFast (by decide +kernel)
private theorem t423698_423700 : SumOk 7718848 129553 2778 193 384 185319 := join (v:=7718848) (i:=129553) (s:=2778) (a:=193) (n:=192) (m:=192) (z:=112279) (w:=73040) t423698_423699 t423699_423700
private theorem t423697_423700 : SumOk 7718848 129553 2778 1 576 79176 := join (v:=7718848) (i:=129553) (s:=2778) (a:=1) (n:=192) (m:=384) (z:=(-106143)) (w:=185319) t423697_423698 t423698_423700
private theorem t423700_423701 : SumOk 7718848 129553 2778 577 192 (-77784) := Fast.checkedFast (by decide +kernel)
private theorem t423701_423702 : SumOk 7718848 129553 2778 769 192 36331 := Fast.checkedFast (by decide +kernel)
private theorem t423700_423702 : SumOk 7718848 129553 2778 577 384 (-41453) := join (v:=7718848) (i:=129553) (s:=2778) (a:=577) (n:=192) (m:=192) (z:=(-77784)) (w:=36331) t423700_423701 t423701_423702
private theorem t423702_423703 : SumOk 7718848 129553 2778 961 192 (-51817) := Fast.checkedFast (by decide +kernel)
private theorem t423703_423704 : SumOk 7718848 129553 2778 1153 192 22924 := Fast.checkedFast (by decide +kernel)
private theorem t423702_423704 : SumOk 7718848 129553 2778 961 384 (-28893) := join (v:=7718848) (i:=129553) (s:=2778) (a:=961) (n:=192) (m:=192) (z:=(-51817)) (w:=22924) t423702_423703 t423703_423704
private theorem t423700_423704 : SumOk 7718848 129553 2778 577 768 (-70346) := join (v:=7718848) (i:=129553) (s:=2778) (a:=577) (n:=384) (m:=384) (z:=(-41453)) (w:=(-28893)) t423700_423702 t423702_423704
private theorem t423697_423704 : SumOk 7718848 129553 2778 1 1344 8830 := join (v:=7718848) (i:=129553) (s:=2778) (a:=1) (n:=576) (m:=768) (z:=79176) (w:=(-70346)) t423697_423700 t423700_423704
private theorem t423704_423705 : SumOk 7718848 129553 2778 1345 192 (-995) := Fast.checkedFast (by decide +kernel)
private theorem t423705_423706 : SumOk 7718848 129553 2778 1537 192 (-13552) := Fast.checkedFast (by decide +kernel)
private theorem t423704_423706 : SumOk 7718848 129553 2778 1345 384 (-14547) := join (v:=7718848) (i:=129553) (s:=2778) (a:=1345) (n:=192) (m:=192) (z:=(-995)) (w:=(-13552)) t423704_423705 t423705_423706
private theorem t423706_423707 : SumOk 7718848 129553 2778 1729 192 2124 := Fast.checkedFast (by decide +kernel)
private theorem t423707_423708 : SumOk 7718848 129553 2778 1921 192 5382 := Fast.checkedFast (by decide +kernel)
private theorem t423706_423708 : SumOk 7718848 129553 2778 1729 384 7506 := join (v:=7718848) (i:=129553) (s:=2778) (a:=1729) (n:=192) (m:=192) (z:=2124) (w:=5382) t423706_423707 t423707_423708
private theorem t423704_423708 : SumOk 7718848 129553 2778 1345 768 (-7041) := join (v:=7718848) (i:=129553) (s:=2778) (a:=1345) (n:=384) (m:=384) (z:=(-14547)) (w:=7506) t423704_423706 t423706_423708
private theorem t423708_423709 : SumOk 7718848 129553 2778 2113 192 827 := Fast.checkedFast (by decide +kernel)
private theorem t423709_423710 : SumOk 7718848 129553 2778 2305 192 868 := Fast.checkedFast (by decide +kernel)
private theorem t423708_423710 : SumOk 7718848 129553 2778 2113 384 1695 := join (v:=7718848) (i:=129553) (s:=2778) (a:=2113) (n:=192) (m:=192) (z:=827) (w:=868) t423708_423709 t423709_423710
private theorem t423710_423711 : SumOk 7718848 129553 2778 2497 192 (-412) := Fast.checkedFast (by decide +kernel)
private theorem t423711_423712 : SumOk 7718848 129553 2778 2689 90 (-3071) := Fast.checkedFast (by decide +kernel)
private theorem t423710_423712 : SumOk 7718848 129553 2778 2497 282 (-3483) := join (v:=7718848) (i:=129553) (s:=2778) (a:=2497) (n:=192) (m:=90) (z:=(-412)) (w:=(-3071)) t423710_423711 t423711_423712
private theorem t423708_423712 : SumOk 7718848 129553 2778 2113 666 (-1788) := join (v:=7718848) (i:=129553) (s:=2778) (a:=2113) (n:=384) (m:=282) (z:=1695) (w:=(-3483)) t423708_423710 t423710_423712
private theorem t423704_423712 : SumOk 7718848 129553 2778 1345 1434 (-8829) := join (v:=7718848) (i:=129553) (s:=2778) (a:=1345) (n:=768) (m:=666) (z:=(-7041)) (w:=(-1788)) t423704_423708 t423708_423712
private theorem t423697_423712 : SumOk 7718848 129553 2778 1 2778 1 := join (v:=7718848) (i:=129553) (s:=2778) (a:=1) (n:=1344) (m:=1434) (z:=8830) (w:=(-8829)) t423697_423704 t423704_423712
public theorem p10 : SumOk 7718848 129553 2778 1 2778 1 := t423697_423712
private theorem t423712_423713 : SumOk 7717180 129581 2777 1 192 (-106141) := Fast.checkedFast (by decide +kernel)
private theorem t423713_423714 : SumOk 7717180 129581 2777 193 192 112266 := Fast.checkedFast (by decide +kernel)
private theorem t423714_423715 : SumOk 7717180 129581 2777 385 192 73034 := Fast.checkedFast (by decide +kernel)
private theorem t423713_423715 : SumOk 7717180 129581 2777 193 384 185300 := join (v:=7717180) (i:=129581) (s:=2777) (a:=193) (n:=192) (m:=192) (z:=112266) (w:=73034) t423713_423714 t423714_423715
private theorem t423712_423715 : SumOk 7717180 129581 2777 1 576 79159 := join (v:=7717180) (i:=129581) (s:=2777) (a:=1) (n:=192) (m:=384) (z:=(-106141)) (w:=185300) t423712_423713 t423713_423715
private theorem t423715_423716 : SumOk 7717180 129581 2777 577 192 (-77782) := Fast.checkedFast (by decide +kernel)
private theorem t423716_423717 : SumOk 7717180 129581 2777 769 192 36326 := Fast.checkedFast (by decide +kernel)
private theorem t423715_423717 : SumOk 7717180 129581 2777 577 384 (-41456) := join (v:=7717180) (i:=129581) (s:=2777) (a:=577) (n:=192) (m:=192) (z:=(-77782)) (w:=36326) t423715_423716 t423716_423717
private theorem t423717_423718 : SumOk 7717180 129581 2777 961 192 (-51796) := Fast.checkedFast (by decide +kernel)
private theorem t423718_423719 : SumOk 7717180 129581 2777 1153 192 22925 := Fast.checkedFast (by decide +kernel)
private theorem t423717_423719 : SumOk 7717180 129581 2777 961 384 (-28871) := join (v:=7717180) (i:=129581) (s:=2777) (a:=961) (n:=192) (m:=192) (z:=(-51796)) (w:=22925) t423717_423718 t423718_423719
private theorem t423715_423719 : SumOk 7717180 129581 2777 577 768 (-70327) := join (v:=7717180) (i:=129581) (s:=2777) (a:=577) (n:=384) (m:=384) (z:=(-41456)) (w:=(-28871)) t423715_423717 t423717_423719
private theorem t423712_423719 : SumOk 7717180 129581 2777 1 1344 8832 := join (v:=7717180) (i:=129581) (s:=2777) (a:=1) (n:=576) (m:=768) (z:=79159) (w:=(-70327)) t423712_423715 t423715_423719
private theorem t423719_423720 : SumOk 7717180 129581 2777 1345 192 (-1013) := Fast.checkedFast (by decide +kernel)
private theorem t423720_423721 : SumOk 7717180 129581 2777 1537 192 (-13548) := Fast.checkedFast (by decide +kernel)
private theorem t423719_423721 : SumOk 7717180 129581 2777 1345 384 (-14561) := join (v:=7717180) (i:=129581) (s:=2777) (a:=1345) (n:=192) (m:=192) (z:=(-1013)) (w:=(-13548)) t423719_423720 t423720_423721
private theorem t423721_423722 : SumOk 7717180 129581 2777 1729 192 2120 := Fast.checkedFast (by decide +kernel)
private theorem t423722_423723 : SumOk 7717180 129581 2777 1921 192 5404 := Fast.checkedFast (by decide +kernel)
private theorem t423721_423723 : SumOk 7717180 129581 2777 1729 384 7524 := join (v:=7717180) (i:=129581) (s:=2777) (a:=1729) (n:=192) (m:=192) (z:=2120) (w:=5404) t423721_423722 t423722_423723
private theorem t423719_423723 : SumOk 7717180 129581 2777 1345 768 (-7037) := join (v:=7717180) (i:=129581) (s:=2777) (a:=1345) (n:=384) (m:=384) (z:=(-14561)) (w:=7524) t423719_423721 t423721_423723
private theorem t423723_423724 : SumOk 7717180 129581 2777 2113 192 824 := Fast.checkedFast (by decide +kernel)
private theorem t423724_423725 : SumOk 7717180 129581 2777 2305 192 860 := Fast.checkedFast (by decide +kernel)
private theorem t423723_423725 : SumOk 7717180 129581 2777 2113 384 1684 := join (v:=7717180) (i:=129581) (s:=2777) (a:=2113) (n:=192) (m:=192) (z:=824) (w:=860) t423723_423724 t423724_423725
private theorem t423725_423726 : SumOk 7717180 129581 2777 2497 192 (-417) := Fast.checkedFast (by decide +kernel)
private theorem t423726_423727 : SumOk 7717180 129581 2777 2689 89 (-3061) := Fast.checkedFast (by decide +kernel)
private theorem t423725_423727 : SumOk 7717180 129581 2777 2497 281 (-3478) := join (v:=7717180) (i:=129581) (s:=2777) (a:=2497) (n:=192) (m:=89) (z:=(-417)) (w:=(-3061)) t423725_423726 t423726_423727
private theorem t423723_423727 : SumOk 7717180 129581 2777 2113 665 (-1794) := join (v:=7717180) (i:=129581) (s:=2777) (a:=2113) (n:=384) (m:=281) (z:=1684) (w:=(-3478)) t423723_423725 t423725_423727
private theorem t423719_423727 : SumOk 7717180 129581 2777 1345 1433 (-8831) := join (v:=7717180) (i:=129581) (s:=2777) (a:=1345) (n:=768) (m:=665) (z:=(-7037)) (w:=(-1794)) t423719_423723 t423723_423727
private theorem t423712_423727 : SumOk 7717180 129581 2777 1 2777 1 := join (v:=7717180) (i:=129581) (s:=2777) (a:=1) (n:=1344) (m:=1433) (z:=8832) (w:=(-8831)) t423712_423719 t423719_423727
public theorem p11 : SumOk 7717180 129581 2777 1 2777 1 := t423712_423727
private theorem t423727_423728 : SumOk 7716823 129587 2777 1 192 (-106136) := Fast.checkedFast (by decide +kernel)
private theorem t423728_423729 : SumOk 7716823 129587 2777 193 192 112276 := Fast.checkedFast (by decide +kernel)
private theorem t423729_423730 : SumOk 7716823 129587 2777 385 192 73031 := Fast.checkedFast (by decide +kernel)
private theorem t423728_423730 : SumOk 7716823 129587 2777 193 384 185307 := join (v:=7716823) (i:=129587) (s:=2777) (a:=193) (n:=192) (m:=192) (z:=112276) (w:=73031) t423728_423729 t423729_423730
private theorem t423727_423730 : SumOk 7716823 129587 2777 1 576 79171 := join (v:=7716823) (i:=129587) (s:=2777) (a:=1) (n:=192) (m:=384) (z:=(-106136)) (w:=185307) t423727_423728 t423728_423730
private theorem t423730_423731 : SumOk 7716823 129587 2777 577 192 (-77779) := Fast.checkedFast (by decide +kernel)
private theorem t423731_423732 : SumOk 7716823 129587 2777 769 192 36320 := Fast.checkedFast (by decide +kernel)
private theorem t423730_423732 : SumOk 7716823 129587 2777 577 384 (-41459) := join (v:=7716823) (i:=129587) (s:=2777) (a:=577) (n:=192) (m:=192) (z:=(-77779)) (w:=36320) t423730_423731 t423731_423732
private theorem t423732_423733 : SumOk 7716823 129587 2777 961 192 (-51813) := Fast.checkedFast (by decide +kernel)
private theorem t423733_423734 : SumOk 7716823 129587 2777 1153 192 22932 := Fast.checkedFast (by decide +kernel)
private theorem t423732_423734 : SumOk 7716823 129587 2777 961 384 (-28881) := join (v:=7716823) (i:=129587) (s:=2777) (a:=961) (n:=192) (m:=192) (z:=(-51813)) (w:=22932) t423732_423733 t423733_423734
private theorem t423730_423734 : SumOk 7716823 129587 2777 577 768 (-70340) := join (v:=7716823) (i:=129587) (s:=2777) (a:=577) (n:=384) (m:=384) (z:=(-41459)) (w:=(-28881)) t423730_423732 t423732_423734
private theorem t423727_423734 : SumOk 7716823 129587 2777 1 1344 8831 := join (v:=7716823) (i:=129587) (s:=2777) (a:=1) (n:=576) (m:=768) (z:=79171) (w:=(-70340)) t423727_423730 t423730_423734
private theorem t423734_423735 : SumOk 7716823 129587 2777 1345 192 (-1015) := Fast.checkedFast (by decide +kernel)
private theorem t423735_423736 : SumOk 7716823 129587 2777 1537 192 (-13537) := Fast.checkedFast (by decide +kernel)
private theorem t423734_423736 : SumOk 7716823 129587 2777 1345 384 (-14552) := join (v:=7716823) (i:=129587) (s:=2777) (a:=1345) (n:=192) (m:=192) (z:=(-1015)) (w:=(-13537)) t423734_423735 t423735_423736
private theorem t423736_423737 : SumOk 7716823 129587 2777 1729 192 2125 := Fast.checkedFast (by decide +kernel)
private theorem t423737_423738 : SumOk 7716823 129587 2777 1921 192 5403 := Fast.checkedFast (by decide +kernel)
private theorem t423736_423738 : SumOk 7716823 129587 2777 1729 384 7528 := join (v:=7716823) (i:=129587) (s:=2777) (a:=1729) (n:=192) (m:=192) (z:=2125) (w:=5403) t423736_423737 t423737_423738
private theorem t423734_423738 : SumOk 7716823 129587 2777 1345 768 (-7024) := join (v:=7716823) (i:=129587) (s:=2777) (a:=1345) (n:=384) (m:=384) (z:=(-14552)) (w:=7528) t423734_423736 t423736_423738
private theorem t423738_423739 : SumOk 7716823 129587 2777 2113 192 831 := Fast.checkedFast (by decide +kernel)
private theorem t423739_423740 : SumOk 7716823 129587 2777 2305 192 843 := Fast.checkedFast (by decide +kernel)
private theorem t423738_423740 : SumOk 7716823 129587 2777 2113 384 1674 := join (v:=7716823) (i:=129587) (s:=2777) (a:=2113) (n:=192) (m:=192) (z:=831) (w:=843) t423738_423739 t423739_423740
private theorem t423740_423741 : SumOk 7716823 129587 2777 2497 192 (-424) := Fast.checkedFast (by decide +kernel)
private theorem t423741_423742 : SumOk 7716823 129587 2777 2689 89 (-3056) := Fast.checkedFast (by decide +kernel)
private theorem t423740_423742 : SumOk 7716823 129587 2777 2497 281 (-3480) := join (v:=7716823) (i:=129587) (s:=2777) (a:=2497) (n:=192) (m:=89) (z:=(-424)) (w:=(-3056)) t423740_423741 t423741_423742
private theorem t423738_423742 : SumOk 7716823 129587 2777 2113 665 (-1806) := join (v:=7716823) (i:=129587) (s:=2777) (a:=2113) (n:=384) (m:=281) (z:=1674) (w:=(-3480)) t423738_423740 t423740_423742
private theorem t423734_423742 : SumOk 7716823 129587 2777 1345 1433 (-8830) := join (v:=7716823) (i:=129587) (s:=2777) (a:=1345) (n:=768) (m:=665) (z:=(-7024)) (w:=(-1806)) t423734_423738 t423738_423742
private theorem t423727_423742 : SumOk 7716823 129587 2777 1 2777 1 := join (v:=7716823) (i:=129587) (s:=2777) (a:=1) (n:=1344) (m:=1433) (z:=8831) (w:=(-8830)) t423727_423734 t423734_423742
public theorem p12 : SumOk 7716823 129587 2777 1 2777 1 := t423727_423742
private theorem t423742_423743 : SumOk 7716704 129589 2777 1 192 (-106128) := Fast.checkedFast (by decide +kernel)
private theorem t423743_423744 : SumOk 7716704 129589 2777 193 192 112257 := Fast.checkedFast (by decide +kernel)
private theorem t423744_423745 : SumOk 7716704 129589 2777 385 192 73034 := Fast.checkedFast (by decide +kernel)
private theorem t423743_423745 : SumOk 7716704 129589 2777 193 384 185291 := join (v:=7716704) (i:=129589) (s:=2777) (a:=193) (n:=192) (m:=192) (z:=112257) (w:=73034) t423743_423744 t423744_423745
private theorem t423742_423745 : SumOk 7716704 129589 2777 1 576 79163 := join (v:=7716704) (i:=129589) (s:=2777) (a:=1) (n:=192) (m:=384) (z:=(-106128)) (w:=185291) t423742_423743 t423743_423745
private theorem t423745_423746 : SumOk 7716704 129589 2777 577 192 (-77770) := Fast.checkedFast (by decide +kernel)
private theorem t423746_423747 : SumOk 7716704 129589 2777 769 192 36322 := Fast.checkedFast (by decide +kernel)
private theorem t423745_423747 : SumOk 7716704 129589 2777 577 384 (-41448) := join (v:=7716704) (i:=129589) (s:=2777) (a:=577) (n:=192) (m:=192) (z:=(-77770)) (w:=36322) t423745_423746 t423746_423747
private theorem t423747_423748 : SumOk 7716704 129589 2777 961 192 (-51815) := Fast.checkedFast (by decide +kernel)
private theorem t423748_423749 : SumOk 7716704 129589 2777 1153 192 22928 := Fast.checkedFast (by decide +kernel)
private theorem t423747_423749 : SumOk 7716704 129589 2777 961 384 (-28887) := join (v:=7716704) (i:=129589) (s:=2777) (a:=961) (n:=192) (m:=192) (z:=(-51815)) (w:=22928) t423747_423748 t423748_423749
private theorem t423745_423749 : SumOk 7716704 129589 2777 577 768 (-70335) := join (v:=7716704) (i:=129589) (s:=2777) (a:=577) (n:=384) (m:=384) (z:=(-41448)) (w:=(-28887)) t423745_423747 t423747_423749
private theorem t423742_423749 : SumOk 7716704 129589 2777 1 1344 8828 := join (v:=7716704) (i:=129589) (s:=2777) (a:=1) (n:=576) (m:=768) (z:=79163) (w:=(-70335)) t423742_423745 t423745_423749
private theorem t423749_423750 : SumOk 7716704 129589 2777 1345 192 (-1016) := Fast.checkedFast (by decide +kernel)
private theorem t423750_423751 : SumOk 7716704 129589 2777 1537 192 (-13532) := Fast.checkedFast (by decide +kernel)
private theorem t423749_423751 : SumOk 7716704 129589 2777 1345 384 (-14548) := join (v:=7716704) (i:=129589) (s:=2777) (a:=1345) (n:=192) (m:=192) (z:=(-1016)) (w:=(-13532)) t423749_423750 t423750_423751
private theorem t423751_423752 : SumOk 7716704 129589 2777 1729 192 2125 := Fast.checkedFast (by decide +kernel)
private theorem t423752_423753 : SumOk 7716704 129589 2777 1921 192 5402 := Fast.checkedFast (by decide +kernel)
private theorem t423751_423753 : SumOk 7716704 129589 2777 1729 384 7527 := join (v:=7716704) (i:=129589) (s:=2777) (a:=1729) (n:=192) (m:=192) (z:=2125) (w:=5402) t423751_423752 t423752_423753
private theorem t423749_423753 : SumOk 7716704 129589 2777 1345 768 (-7021) := join (v:=7716704) (i:=129589) (s:=2777) (a:=1345) (n:=384) (m:=384) (z:=(-14548)) (w:=7527) t423749_423751 t423751_423753
private theorem t423753_423754 : SumOk 7716704 129589 2777 2113 192 833 := Fast.checkedFast (by decide +kernel)
private theorem t423754_423755 : SumOk 7716704 129589 2777 2305 192 837 := Fast.checkedFast (by decide +kernel)
private theorem t423753_423755 : SumOk 7716704 129589 2777 2113 384 1670 := join (v:=7716704) (i:=129589) (s:=2777) (a:=2113) (n:=192) (m:=192) (z:=833) (w:=837) t423753_423754 t423754_423755
private theorem t423755_423756 : SumOk 7716704 129589 2777 2497 192 (-422) := Fast.checkedFast (by decide +kernel)
private theorem t423756_423757 : SumOk 7716704 129589 2777 2689 89 (-3054) := Fast.checkedFast (by decide +kernel)
private theorem t423755_423757 : SumOk 7716704 129589 2777 2497 281 (-3476) := join (v:=7716704) (i:=129589) (s:=2777) (a:=2497) (n:=192) (m:=89) (z:=(-422)) (w:=(-3054)) t423755_423756 t423756_423757
private theorem t423753_423757 : SumOk 7716704 129589 2777 2113 665 (-1806) := join (v:=7716704) (i:=129589) (s:=2777) (a:=2113) (n:=384) (m:=281) (z:=1670) (w:=(-3476)) t423753_423755 t423755_423757
private theorem t423749_423757 : SumOk 7716704 129589 2777 1345 1433 (-8827) := join (v:=7716704) (i:=129589) (s:=2777) (a:=1345) (n:=768) (m:=665) (z:=(-7021)) (w:=(-1806)) t423749_423753 t423753_423757
private theorem t423742_423757 : SumOk 7716704 129589 2777 1 2777 1 := join (v:=7716704) (i:=129589) (s:=2777) (a:=1) (n:=1344) (m:=1433) (z:=8828) (w:=(-8827)) t423742_423749 t423749_423757
public theorem p13 : SumOk 7716704 129589 2777 1 2777 1 := t423742_423757
private theorem t423757_423758 : SumOk 7716466 129593 2777 1 192 (-106128) := Fast.checkedFast (by decide +kernel)
private theorem t423758_423759 : SumOk 7716466 129593 2777 193 192 112261 := Fast.checkedFast (by decide +kernel)
private theorem t423759_423760 : SumOk 7716466 129593 2777 385 192 73044 := Fast.checkedFast (by decide +kernel)
private theorem t423758_423760 : SumOk 7716466 129593 2777 193 384 185305 := join (v:=7716466) (i:=129593) (s:=2777) (a:=193) (n:=192) (m:=192) (z:=112261) (w:=73044) t423758_423759 t423759_423760
private theorem t423757_423760 : SumOk 7716466 129593 2777 1 576 79177 := join (v:=7716466) (i:=129593) (s:=2777) (a:=1) (n:=192) (m:=384) (z:=(-106128)) (w:=185305) t423757_423758 t423758_423760
private theorem t423760_423761 : SumOk 7716466 129593 2777 577 192 (-77771) := Fast.checkedFast (by decide +kernel)
private theorem t423761_423762 : SumOk 7716466 129593 2777 769 192 36311 := Fast.checkedFast (by decide +kernel)
private theorem t423760_423762 : SumOk 7716466 129593 2777 577 384 (-41460) := join (v:=7716466) (i:=129593) (s:=2777) (a:=577) (n:=192) (m:=192) (z:=(-77771)) (w:=36311) t423760_423761 t423761_423762
private theorem t423762_423763 : SumOk 7716466 129593 2777 961 192 (-51816) := Fast.checkedFast (by decide +kernel)
private theorem t423763_423764 : SumOk 7716466 129593 2777 1153 192 22930 := Fast.checkedFast (by decide +kernel)
private theorem t423762_423764 : SumOk 7716466 129593 2777 961 384 (-28886) := join (v:=7716466) (i:=129593) (s:=2777) (a:=961) (n:=192) (m:=192) (z:=(-51816)) (w:=22930) t423762_423763 t423763_423764
private theorem t423760_423764 : SumOk 7716466 129593 2777 577 768 (-70346) := join (v:=7716466) (i:=129593) (s:=2777) (a:=577) (n:=384) (m:=384) (z:=(-41460)) (w:=(-28886)) t423760_423762 t423762_423764
private theorem t423757_423764 : SumOk 7716466 129593 2777 1 1344 8831 := join (v:=7716466) (i:=129593) (s:=2777) (a:=1) (n:=576) (m:=768) (z:=79177) (w:=(-70346)) t423757_423760 t423760_423764
private theorem t423764_423765 : SumOk 7716466 129593 2777 1345 192 (-1023) := Fast.checkedFast (by decide +kernel)
private theorem t423765_423766 : SumOk 7716466 129593 2777 1537 192 (-13524) := Fast.checkedFast (by decide +kernel)
private theorem t423764_423766 : SumOk 7716466 129593 2777 1345 384 (-14547) := join (v:=7716466) (i:=129593) (s:=2777) (a:=1345) (n:=192) (m:=192) (z:=(-1023)) (w:=(-13524)) t423764_423765 t423765_423766
private theorem t423766_423767 : SumOk 7716466 129593 2777 1729 192 2130 := Fast.checkedFast (by decide +kernel)
private theorem t423767_423768 : SumOk 7716466 129593 2777 1921 192 5396 := Fast.checkedFast (by decide +kernel)
private theorem t423766_423768 : SumOk 7716466 129593 2777 1729 384 7526 := join (v:=7716466) (i:=129593) (s:=2777) (a:=1729) (n:=192) (m:=192) (z:=2130) (w:=5396) t423766_423767 t423767_423768
private theorem t423764_423768 : SumOk 7716466 129593 2777 1345 768 (-7021) := join (v:=7716466) (i:=129593) (s:=2777) (a:=1345) (n:=384) (m:=384) (z:=(-14547)) (w:=7526) t423764_423766 t423766_423768
private theorem t423768_423769 : SumOk 7716466 129593 2777 2113 192 829 := Fast.checkedFast (by decide +kernel)
private theorem t423769_423770 : SumOk 7716466 129593 2777 2305 192 836 := Fast.checkedFast (by decide +kernel)
private theorem t423768_423770 : SumOk 7716466 129593 2777 2113 384 1665 := join (v:=7716466) (i:=129593) (s:=2777) (a:=2113) (n:=192) (m:=192) (z:=829) (w:=836) t423768_423769 t423769_423770
private theorem t423770_423771 : SumOk 7716466 129593 2777 2497 192 (-423) := Fast.checkedFast (by decide +kernel)
private theorem t423771_423772 : SumOk 7716466 129593 2777 2689 89 (-3051) := Fast.checkedFast (by decide +kernel)
private theorem t423770_423772 : SumOk 7716466 129593 2777 2497 281 (-3474) := join (v:=7716466) (i:=129593) (s:=2777) (a:=2497) (n:=192) (m:=89) (z:=(-423)) (w:=(-3051)) t423770_423771 t423771_423772
private theorem t423768_423772 : SumOk 7716466 129593 2777 2113 665 (-1809) := join (v:=7716466) (i:=129593) (s:=2777) (a:=2113) (n:=384) (m:=281) (z:=1665) (w:=(-3474)) t423768_423770 t423770_423772
private theorem t423764_423772 : SumOk 7716466 129593 2777 1345 1433 (-8830) := join (v:=7716466) (i:=129593) (s:=2777) (a:=1345) (n:=768) (m:=665) (z:=(-7021)) (w:=(-1809)) t423764_423768 t423768_423772
private theorem t423757_423772 : SumOk 7716466 129593 2777 1 2777 1 := join (v:=7716466) (i:=129593) (s:=2777) (a:=1) (n:=1344) (m:=1433) (z:=8831) (w:=(-8830)) t423757_423764 t423764_423772
public theorem p14 : SumOk 7716466 129593 2777 1 2777 1 := t423757_423772
private theorem t423772_423773 : SumOk 7715632 129607 2777 1 192 (-106087) := Fast.checkedFast (by decide +kernel)
private theorem t423773_423774 : SumOk 7715632 129607 2777 193 192 112221 := Fast.checkedFast (by decide +kernel)
private theorem t423774_423775 : SumOk 7715632 129607 2777 385 192 73033 := Fast.checkedFast (by decide +kernel)
private theorem t423773_423775 : SumOk 7715632 129607 2777 193 384 185254 := join (v:=7715632) (i:=129607) (s:=2777) (a:=193) (n:=192) (m:=192) (z:=112221) (w:=73033) t423773_423774 t423774_423775
private theorem t423772_423775 : SumOk 7715632 129607 2777 1 576 79167 := join (v:=7715632) (i:=129607) (s:=2777) (a:=1) (n:=192) (m:=384) (z:=(-106087)) (w:=185254) t423772_423773 t423773_423775
private theorem t423775_423776 : SumOk 7715632 129607 2777 577 192 (-77771) := Fast.checkedFast (by decide +kernel)
private theorem t423776_423777 : SumOk 7715632 129607 2777 769 192 36320 := Fast.checkedFast (by decide +kernel)
private theorem t423775_423777 : SumOk 7715632 129607 2777 577 384 (-41451) := join (v:=7715632) (i:=129607) (s:=2777) (a:=577) (n:=192) (m:=192) (z:=(-77771)) (w:=36320) t423775_423776 t423776_423777
private theorem t423777_423778 : SumOk 7715632 129607 2777 961 192 (-51815) := Fast.checkedFast (by decide +kernel)
private theorem t423778_423779 : SumOk 7715632 129607 2777 1153 192 22911 := Fast.checkedFast (by decide +kernel)
private theorem t423777_423779 : SumOk 7715632 129607 2777 961 384 (-28904) := join (v:=7715632) (i:=129607) (s:=2777) (a:=961) (n:=192) (m:=192) (z:=(-51815)) (w:=22911) t423777_423778 t423778_423779
private theorem t423775_423779 : SumOk 7715632 129607 2777 577 768 (-70355) := join (v:=7715632) (i:=129607) (s:=2777) (a:=577) (n:=384) (m:=384) (z:=(-41451)) (w:=(-28904)) t423775_423777 t423777_423779
private theorem t423772_423779 : SumOk 7715632 129607 2777 1 1344 8812 := join (v:=7715632) (i:=129607) (s:=2777) (a:=1) (n:=576) (m:=768) (z:=79167) (w:=(-70355)) t423772_423775 t423775_423779
private theorem t423779_423780 : SumOk 7715632 129607 2777 1345 192 (-1008) := Fast.checkedFast (by decide +kernel)
private theorem t423780_423781 : SumOk 7715632 129607 2777 1537 192 (-13545) := Fast.checkedFast (by decide +kernel)
private theorem t423779_423781 : SumOk 7715632 129607 2777 1345 384 (-14553) := join (v:=7715632) (i:=129607) (s:=2777) (a:=1345) (n:=192) (m:=192) (z:=(-1008)) (w:=(-13545)) t423779_423780 t423780_423781
private theorem t423781_423782 : SumOk 7715632 129607 2777 1729 192 2128 := Fast.checkedFast (by decide +kernel)
private theorem t423782_423783 : SumOk 7715632 129607 2777 1921 192 5399 := Fast.checkedFast (by decide +kernel)
private theorem t423781_423783 : SumOk 7715632 129607 2777 1729 384 7527 := join (v:=7715632) (i:=129607) (s:=2777) (a:=1729) (n:=192) (m:=192) (z:=2128) (w:=5399) t423781_423782 t423782_423783
private theorem t423779_423783 : SumOk 7715632 129607 2777 1345 768 (-7026) := join (v:=7715632) (i:=129607) (s:=2777) (a:=1345) (n:=384) (m:=384) (z:=(-14553)) (w:=7527) t423779_423781 t423781_423783
private theorem t423783_423784 : SumOk 7715632 129607 2777 2113 192 840 := Fast.checkedFast (by decide +kernel)
private theorem t423784_423785 : SumOk 7715632 129607 2777 2305 192 848 := Fast.checkedFast (by decide +kernel)
private theorem t423783_423785 : SumOk 7715632 129607 2777 2113 384 1688 := join (v:=7715632) (i:=129607) (s:=2777) (a:=2113) (n:=192) (m:=192) (z:=840) (w:=848) t423783_423784 t423784_423785
private theorem t423785_423786 : SumOk 7715632 129607 2777 2497 192 (-422) := Fast.checkedFast (by decide +kernel)
private theorem t423786_423787 : SumOk 7715632 129607 2777 2689 89 (-3051) := Fast.checkedFast (by decide +kernel)
private theorem t423785_423787 : SumOk 7715632 129607 2777 2497 281 (-3473) := join (v:=7715632) (i:=129607) (s:=2777) (a:=2497) (n:=192) (m:=89) (z:=(-422)) (w:=(-3051)) t423785_423786 t423786_423787
private theorem t423783_423787 : SumOk 7715632 129607 2777 2113 665 (-1785) := join (v:=7715632) (i:=129607) (s:=2777) (a:=2113) (n:=384) (m:=281) (z:=1688) (w:=(-3473)) t423783_423785 t423785_423787
private theorem t423779_423787 : SumOk 7715632 129607 2777 1345 1433 (-8811) := join (v:=7715632) (i:=129607) (s:=2777) (a:=1345) (n:=768) (m:=665) (z:=(-7026)) (w:=(-1785)) t423779_423783 t423783_423787
private theorem t423772_423787 : SumOk 7715632 129607 2777 1 2777 1 := join (v:=7715632) (i:=129607) (s:=2777) (a:=1) (n:=1344) (m:=1433) (z:=8812) (w:=(-8811)) t423772_423779 t423779_423787
public theorem p15 : SumOk 7715632 129607 2777 1 2777 1 := t423772_423787
private theorem t423787_423788 : SumOk 7714323 129629 2777 1 192 (-106041) := Fast.checkedFast (by decide +kernel)
private theorem t423788_423789 : SumOk 7714323 129629 2777 193 192 112176 := Fast.checkedFast (by decide +kernel)
private theorem t423789_423790 : SumOk 7714323 129629 2777 385 192 72989 := Fast.checkedFast (by decide +kernel)
private theorem t423788_423790 : SumOk 7714323 129629 2777 193 384 185165 := join (v:=7714323) (i:=129629) (s:=2777) (a:=193) (n:=192) (m:=192) (z:=112176) (w:=72989) t423788_423789 t423789_423790
private theorem t423787_423790 : SumOk 7714323 129629 2777 1 576 79124 := join (v:=7714323) (i:=129629) (s:=2777) (a:=1) (n:=192) (m:=384) (z:=(-106041)) (w:=185165) t423787_423788 t423788_423790
private theorem t423790_423791 : SumOk 7714323 129629 2777 577 192 (-77735) := Fast.checkedFast (by decide +kernel)
private theorem t423791_423792 : SumOk 7714323 129629 2777 769 192 36318 := Fast.checkedFast (by decide +kernel)
private theorem t423790_423792 : SumOk 7714323 129629 2777 577 384 (-41417) := join (v:=7714323) (i:=129629) (s:=2777) (a:=577) (n:=192) (m:=192) (z:=(-77735)) (w:=36318) t423790_423791 t423791_423792
private theorem t423792_423793 : SumOk 7714323 129629 2777 961 192 (-51794) := Fast.checkedFast (by decide +kernel)
private theorem t423793_423794 : SumOk 7714323 129629 2777 1153 192 22921 := Fast.checkedFast (by decide +kernel)
private theorem t423792_423794 : SumOk 7714323 129629 2777 961 384 (-28873) := join (v:=7714323) (i:=129629) (s:=2777) (a:=961) (n:=192) (m:=192) (z:=(-51794)) (w:=22921) t423792_423793 t423793_423794
private theorem t423790_423794 : SumOk 7714323 129629 2777 577 768 (-70290) := join (v:=7714323) (i:=129629) (s:=2777) (a:=577) (n:=384) (m:=384) (z:=(-41417)) (w:=(-28873)) t423790_423792 t423792_423794
private theorem t423787_423794 : SumOk 7714323 129629 2777 1 1344 8834 := join (v:=7714323) (i:=129629) (s:=2777) (a:=1) (n:=576) (m:=768) (z:=79124) (w:=(-70290)) t423787_423790 t423790_423794
private theorem t423794_423795 : SumOk 7714323 129629 2777 1345 192 (-1006) := Fast.checkedFast (by decide +kernel)
private theorem t423795_423796 : SumOk 7714323 129629 2777 1537 192 (-13546) := Fast.checkedFast (by decide +kernel)
private theorem t423794_423796 : SumOk 7714323 129629 2777 1345 384 (-14552) := join (v:=7714323) (i:=129629) (s:=2777) (a:=1345) (n:=192) (m:=192) (z:=(-1006)) (w:=(-13546)) t423794_423795 t423795_423796
private theorem t423796_423797 : SumOk 7714323 129629 2777 1729 192 2118 := Fast.checkedFast (by decide +kernel)
private theorem t423797_423798 : SumOk 7714323 129629 2777 1921 192 5389 := Fast.checkedFast (by decide +kernel)
private theorem t423796_423798 : SumOk 7714323 129629 2777 1729 384 7507 := join (v:=7714323) (i:=129629) (s:=2777) (a:=1729) (n:=192) (m:=192) (z:=2118) (w:=5389) t423796_423797 t423797_423798
private theorem t423794_423798 : SumOk 7714323 129629 2777 1345 768 (-7045) := join (v:=7714323) (i:=129629) (s:=2777) (a:=1345) (n:=384) (m:=384) (z:=(-14552)) (w:=7507) t423794_423796 t423796_423798
private theorem t423798_423799 : SumOk 7714323 129629 2777 2113 192 846 := Fast.checkedFast (by decide +kernel)
private theorem t423799_423800 : SumOk 7714323 129629 2777 2305 192 836 := Fast.checkedFast (by decide +kernel)
private theorem t423798_423800 : SumOk 7714323 129629 2777 2113 384 1682 := join (v:=7714323) (i:=129629) (s:=2777) (a:=2113) (n:=192) (m:=192) (z:=846) (w:=836) t423798_423799 t423799_423800
private theorem t423800_423801 : SumOk 7714323 129629 2777 2497 192 (-435) := Fast.checkedFast (by decide +kernel)
private theorem t423801_423802 : SumOk 7714323 129629 2777 2689 89 (-3035) := Fast.checkedFast (by decide +kernel)
private theorem t423800_423802 : SumOk 7714323 129629 2777 2497 281 (-3470) := join (v:=7714323) (i:=129629) (s:=2777) (a:=2497) (n:=192) (m:=89) (z:=(-435)) (w:=(-3035)) t423800_423801 t423801_423802
private theorem t423798_423802 : SumOk 7714323 129629 2777 2113 665 (-1788) := join (v:=7714323) (i:=129629) (s:=2777) (a:=2113) (n:=384) (m:=281) (z:=1682) (w:=(-3470)) t423798_423800 t423800_423802
private theorem t423794_423802 : SumOk 7714323 129629 2777 1345 1433 (-8833) := join (v:=7714323) (i:=129629) (s:=2777) (a:=1345) (n:=768) (m:=665) (z:=(-7045)) (w:=(-1788)) t423794_423798 t423798_423802
private theorem t423787_423802 : SumOk 7714323 129629 2777 1 2777 1 := join (v:=7714323) (i:=129629) (s:=2777) (a:=1) (n:=1344) (m:=1433) (z:=8834) (w:=(-8833)) t423787_423794 t423794_423802
public theorem p16 : SumOk 7714323 129629 2777 1 2777 1 := t423787_423802
private theorem t423802_423803 : SumOk 7714204 129631 2777 1 192 (-106035) := Fast.checkedFast (by decide +kernel)
private theorem t423803_423804 : SumOk 7714204 129631 2777 193 192 112184 := Fast.checkedFast (by decide +kernel)
private theorem t423804_423805 : SumOk 7714204 129631 2777 385 192 72987 := Fast.checkedFast (by decide +kernel)
private theorem t423803_423805 : SumOk 7714204 129631 2777 193 384 185171 := join (v:=7714204) (i:=129631) (s:=2777) (a:=193) (n:=192) (m:=192) (z:=112184) (w:=72987) t423803_423804 t423804_423805
private theorem t423802_423805 : SumOk 7714204 129631 2777 1 576 79136 := join (v:=7714204) (i:=129631) (s:=2777) (a:=1) (n:=192) (m:=384) (z:=(-106035)) (w:=185171) t423802_423803 t423803_423805
private theorem t423805_423806 : SumOk 7714204 129631 2777 577 192 (-77740) := Fast.checkedFast (by decide +kernel)
private theorem t423806_423807 : SumOk 7714204 129631 2777 769 192 36321 := Fast.checkedFast (by decide +kernel)
private theorem t423805_423807 : SumOk 7714204 129631 2777 577 384 (-41419) := join (v:=7714204) (i:=129631) (s:=2777) (a:=577) (n:=192) (m:=192) (z:=(-77740)) (w:=36321) t423805_423806 t423806_423807
private theorem t423807_423808 : SumOk 7714204 129631 2777 961 192 (-51798) := Fast.checkedFast (by decide +kernel)
private theorem t423808_423809 : SumOk 7714204 129631 2777 1153 192 22923 := Fast.checkedFast (by decide +kernel)
private theorem t423807_423809 : SumOk 7714204 129631 2777 961 384 (-28875) := join (v:=7714204) (i:=129631) (s:=2777) (a:=961) (n:=192) (m:=192) (z:=(-51798)) (w:=22923) t423807_423808 t423808_423809
private theorem t423805_423809 : SumOk 7714204 129631 2777 577 768 (-70294) := join (v:=7714204) (i:=129631) (s:=2777) (a:=577) (n:=384) (m:=384) (z:=(-41419)) (w:=(-28875)) t423805_423807 t423807_423809
private theorem t423802_423809 : SumOk 7714204 129631 2777 1 1344 8842 := join (v:=7714204) (i:=129631) (s:=2777) (a:=1) (n:=576) (m:=768) (z:=79136) (w:=(-70294)) t423802_423805 t423805_423809
private theorem t423809_423810 : SumOk 7714204 129631 2777 1345 192 (-1003) := Fast.checkedFast (by decide +kernel)
private theorem t423810_423811 : SumOk 7714204 129631 2777 1537 192 (-13550) := Fast.checkedFast (by decide +kernel)
private theorem t423809_423811 : SumOk 7714204 129631 2777 1345 384 (-14553) := join (v:=7714204) (i:=129631) (s:=2777) (a:=1345) (n:=192) (m:=192) (z:=(-1003)) (w:=(-13550)) t423809_423810 t423810_423811
private theorem t423811_423812 : SumOk 7714204 129631 2777 1729 192 2116 := Fast.checkedFast (by decide +kernel)
private theorem t423812_423813 : SumOk 7714204 129631 2777 1921 192 5389 := Fast.checkedFast (by decide +kernel)
private theorem t423811_423813 : SumOk 7714204 129631 2777 1729 384 7505 := join (v:=7714204) (i:=129631) (s:=2777) (a:=1729) (n:=192) (m:=192) (z:=2116) (w:=5389) t423811_423812 t423812_423813
private theorem t423809_423813 : SumOk 7714204 129631 2777 1345 768 (-7048) := join (v:=7714204) (i:=129631) (s:=2777) (a:=1345) (n:=384) (m:=384) (z:=(-14553)) (w:=7505) t423809_423811 t423811_423813
private theorem t423813_423814 : SumOk 7714204 129631 2777 2113 192 844 := Fast.checkedFast (by decide +kernel)
private theorem t423814_423815 : SumOk 7714204 129631 2777 2305 192 836 := Fast.checkedFast (by decide +kernel)
private theorem t423813_423815 : SumOk 7714204 129631 2777 2113 384 1680 := join (v:=7714204) (i:=129631) (s:=2777) (a:=2113) (n:=192) (m:=192) (z:=844) (w:=836) t423813_423814 t423814_423815
private theorem t423815_423816 : SumOk 7714204 129631 2777 2497 192 (-437) := Fast.checkedFast (by decide +kernel)
private theorem t423816_423817 : SumOk 7714204 129631 2777 2689 89 (-3036) := Fast.checkedFast (by decide +kernel)
private theorem t423815_423817 : SumOk 7714204 129631 2777 2497 281 (-3473) := join (v:=7714204) (i:=129631) (s:=2777) (a:=2497) (n:=192) (m:=89) (z:=(-437)) (w:=(-3036)) t423815_423816 t423816_423817
private theorem t423813_423817 : SumOk 7714204 129631 2777 2113 665 (-1793) := join (v:=7714204) (i:=129631) (s:=2777) (a:=2113) (n:=384) (m:=281) (z:=1680) (w:=(-3473)) t423813_423815 t423815_423817
private theorem t423809_423817 : SumOk 7714204 129631 2777 1345 1433 (-8841) := join (v:=7714204) (i:=129631) (s:=2777) (a:=1345) (n:=768) (m:=665) (z:=(-7048)) (w:=(-1793)) t423809_423813 t423813_423817
private theorem t423802_423817 : SumOk 7714204 129631 2777 1 2777 1 := join (v:=7714204) (i:=129631) (s:=2777) (a:=1) (n:=1344) (m:=1433) (z:=8842) (w:=(-8841)) t423802_423809 t423809_423817
public theorem p17 : SumOk 7714204 129631 2777 1 2777 1 := t423802_423817
private theorem t423817_423818 : SumOk 7713609 129641 2777 1 192 (-106033) := Fast.checkedFast (by decide +kernel)
private theorem t423818_423819 : SumOk 7713609 129641 2777 193 192 112207 := Fast.checkedFast (by decide +kernel)
private theorem t423819_423820 : SumOk 7713609 129641 2777 385 192 72957 := Fast.checkedFast (by decide +kernel)
private theorem t423818_423820 : SumOk 7713609 129641 2777 193 384 185164 := join (v:=7713609) (i:=129641) (s:=2777) (a:=193) (n:=192) (m:=192) (z:=112207) (w:=72957) t423818_423819 t423819_423820
private theorem t423817_423820 : SumOk 7713609 129641 2777 1 576 79131 := join (v:=7713609) (i:=129641) (s:=2777) (a:=1) (n:=192) (m:=384) (z:=(-106033)) (w:=185164) t423817_423818 t423818_423820
private theorem t423820_423821 : SumOk 7713609 129641 2777 577 192 (-77741) := Fast.checkedFast (by decide +kernel)
private theorem t423821_423822 : SumOk 7713609 129641 2777 769 192 36329 := Fast.checkedFast (by decide +kernel)
private theorem t423820_423822 : SumOk 7713609 129641 2777 577 384 (-41412) := join (v:=7713609) (i:=129641) (s:=2777) (a:=577) (n:=192) (m:=192) (z:=(-77741)) (w:=36329) t423820_423821 t423821_423822
private theorem t423822_423823 : SumOk 7713609 129641 2777 961 192 (-51793) := Fast.checkedFast (by decide +kernel)
private theorem t423823_423824 : SumOk 7713609 129641 2777 1153 192 22921 := Fast.checkedFast (by decide +kernel)
private theorem t423822_423824 : SumOk 7713609 129641 2777 961 384 (-28872) := join (v:=7713609) (i:=129641) (s:=2777) (a:=961) (n:=192) (m:=192) (z:=(-51793)) (w:=22921) t423822_423823 t423823_423824
private theorem t423820_423824 : SumOk 7713609 129641 2777 577 768 (-70284) := join (v:=7713609) (i:=129641) (s:=2777) (a:=577) (n:=384) (m:=384) (z:=(-41412)) (w:=(-28872)) t423820_423822 t423822_423824
private theorem t423817_423824 : SumOk 7713609 129641 2777 1 1344 8847 := join (v:=7713609) (i:=129641) (s:=2777) (a:=1) (n:=576) (m:=768) (z:=79131) (w:=(-70284)) t423817_423820 t423820_423824
private theorem t423824_423825 : SumOk 7713609 129641 2777 1345 192 (-1012) := Fast.checkedFast (by decide +kernel)
private theorem t423825_423826 : SumOk 7713609 129641 2777 1537 192 (-13539) := Fast.checkedFast (by decide +kernel)
private theorem t423824_423826 : SumOk 7713609 129641 2777 1345 384 (-14551) := join (v:=7713609) (i:=129641) (s:=2777) (a:=1345) (n:=192) (m:=192) (z:=(-1012)) (w:=(-13539)) t423824_423825 t423825_423826
private theorem t423826_423827 : SumOk 7713609 129641 2777 1729 192 2109 := Fast.checkedFast (by decide +kernel)
private theorem t423827_423828 : SumOk 7713609 129641 2777 1921 192 5397 := Fast.checkedFast (by decide +kernel)
private theorem t423826_423828 : SumOk 7713609 129641 2777 1729 384 7506 := join (v:=7713609) (i:=129641) (s:=2777) (a:=1729) (n:=192) (m:=192) (z:=2109) (w:=5397) t423826_423827 t423827_423828
private theorem t423824_423828 : SumOk 7713609 129641 2777 1345 768 (-7045) := join (v:=7713609) (i:=129641) (s:=2777) (a:=1345) (n:=384) (m:=384) (z:=(-14551)) (w:=7506) t423824_423826 t423826_423828
private theorem t423828_423829 : SumOk 7713609 129641 2777 2113 192 847 := Fast.checkedFast (by decide +kernel)
private theorem t423829_423830 : SumOk 7713609 129641 2777 2305 192 828 := Fast.checkedFast (by decide +kernel)
private theorem t423828_423830 : SumOk 7713609 129641 2777 2113 384 1675 := join (v:=7713609) (i:=129641) (s:=2777) (a:=2113) (n:=192) (m:=192) (z:=847) (w:=828) t423828_423829 t423829_423830
private theorem t423830_423831 : SumOk 7713609 129641 2777 2497 192 (-446) := Fast.checkedFast (by decide +kernel)
private theorem t423831_423832 : SumOk 7713609 129641 2777 2689 89 (-3030) := Fast.checkedFast (by decide +kernel)
private theorem t423830_423832 : SumOk 7713609 129641 2777 2497 281 (-3476) := join (v:=7713609) (i:=129641) (s:=2777) (a:=2497) (n:=192) (m:=89) (z:=(-446)) (w:=(-3030)) t423830_423831 t423831_423832
private theorem t423828_423832 : SumOk 7713609 129641 2777 2113 665 (-1801) := join (v:=7713609) (i:=129641) (s:=2777) (a:=2113) (n:=384) (m:=281) (z:=1675) (w:=(-3476)) t423828_423830 t423830_423832
private theorem t423824_423832 : SumOk 7713609 129641 2777 1345 1433 (-8846) := join (v:=7713609) (i:=129641) (s:=2777) (a:=1345) (n:=768) (m:=665) (z:=(-7045)) (w:=(-1801)) t423824_423828 t423828_423832
private theorem t423817_423832 : SumOk 7713609 129641 2777 1 2777 1 := join (v:=7713609) (i:=129641) (s:=2777) (a:=1) (n:=1344) (m:=1433) (z:=8847) (w:=(-8846)) t423817_423824 t423824_423832
public theorem p18 : SumOk 7713609 129641 2777 1 2777 1 := t423817_423832
private theorem t423832_423833 : SumOk 7713490 129643 2777 1 192 (-106019) := Fast.checkedFast (by decide +kernel)
private theorem t423833_423834 : SumOk 7713490 129643 2777 193 192 112201 := Fast.checkedFast (by decide +kernel)
private theorem t423834_423835 : SumOk 7713490 129643 2777 385 192 72958 := Fast.checkedFast (by decide +kernel)
private theorem t423833_423835 : SumOk 7713490 129643 2777 193 384 185159 := join (v:=7713490) (i:=129643) (s:=2777) (a:=193) (n:=192) (m:=192) (z:=112201) (w:=72958) t423833_423834 t423834_423835
private theorem t423832_423835 : SumOk 7713490 129643 2777 1 576 79140 := join (v:=7713490) (i:=129643) (s:=2777) (a:=1) (n:=192) (m:=384) (z:=(-106019)) (w:=185159) t423832_423833 t423833_423835
private theorem t423835_423836 : SumOk 7713490 129643 2777 577 192 (-77734) := Fast.checkedFast (by decide +kernel)
private theorem t423836_423837 : SumOk 7713490 129643 2777 769 192 36324 := Fast.checkedFast (by decide +kernel)
private theorem t423835_423837 : SumOk 7713490 129643 2777 577 384 (-41410) := join (v:=7713490) (i:=129643) (s:=2777) (a:=577) (n:=192) (m:=192) (z:=(-77734)) (w:=36324) t423835_423836 t423836_423837
private theorem t423837_423838 : SumOk 7713490 129643 2777 961 192 (-51799) := Fast.checkedFast (by decide +kernel)
private theorem t423838_423839 : SumOk 7713490 129643 2777 1153 192 22913 := Fast.checkedFast (by decide +kernel)
private theorem t423837_423839 : SumOk 7713490 129643 2777 961 384 (-28886) := join (v:=7713490) (i:=129643) (s:=2777) (a:=961) (n:=192) (m:=192) (z:=(-51799)) (w:=22913) t423837_423838 t423838_423839
private theorem t423835_423839 : SumOk 7713490 129643 2777 577 768 (-70296) := join (v:=7713490) (i:=129643) (s:=2777) (a:=577) (n:=384) (m:=384) (z:=(-41410)) (w:=(-28886)) t423835_423837 t423837_423839
private theorem t423832_423839 : SumOk 7713490 129643 2777 1 1344 8844 := join (v:=7713490) (i:=129643) (s:=2777) (a:=1) (n:=576) (m:=768) (z:=79140) (w:=(-70296)) t423832_423835 t423835_423839
private theorem t423839_423840 : SumOk 7713490 129643 2777 1345 192 (-1012) := Fast.checkedFast (by decide +kernel)
private theorem t423840_423841 : SumOk 7713490 129643 2777 1537 192 (-13538) := Fast.checkedFast (by decide +kernel)
private theorem t423839_423841 : SumOk 7713490 129643 2777 1345 384 (-14550) := join (v:=7713490) (i:=129643) (s:=2777) (a:=1345) (n:=192) (m:=192) (z:=(-1012)) (w:=(-13538)) t423839_423840 t423840_423841
private theorem t423841_423842 : SumOk 7713490 129643 2777 1729 192 2107 := Fast.checkedFast (by decide +kernel)
private theorem t423842_423843 : SumOk 7713490 129643 2777 1921 192 5404 := Fast.checkedFast (by decide +kernel)
private theorem t423841_423843 : SumOk 7713490 129643 2777 1729 384 7511 := join (v:=7713490) (i:=129643) (s:=2777) (a:=1729) (n:=192) (m:=192) (z:=2107) (w:=5404) t423841_423842 t423842_423843
private theorem t423839_423843 : SumOk 7713490 129643 2777 1345 768 (-7039) := join (v:=7713490) (i:=129643) (s:=2777) (a:=1345) (n:=384) (m:=384) (z:=(-14550)) (w:=7511) t423839_423841 t423841_423843
private theorem t423843_423844 : SumOk 7713490 129643 2777 2113 192 848 := Fast.checkedFast (by decide +kernel)
private theorem t423844_423845 : SumOk 7713490 129643 2777 2305 192 822 := Fast.checkedFast (by decide +kernel)
private theorem t423843_423845 : SumOk 7713490 129643 2777 2113 384 1670 := join (v:=7713490) (i:=129643) (s:=2777) (a:=2113) (n:=192) (m:=192) (z:=848) (w:=822) t423843_423844 t423844_423845
private theorem t423845_423846 : SumOk 7713490 129643 2777 2497 192 (-442) := Fast.checkedFast (by decide +kernel)
private theorem t423846_423847 : SumOk 7713490 129643 2777 2689 89 (-3032) := Fast.checkedFast (by decide +kernel)
private theorem t423845_423847 : SumOk 7713490 129643 2777 2497 281 (-3474) := join (v:=7713490) (i:=129643) (s:=2777) (a:=2497) (n:=192) (m:=89) (z:=(-442)) (w:=(-3032)) t423845_423846 t423846_423847
private theorem t423843_423847 : SumOk 7713490 129643 2777 2113 665 (-1804) := join (v:=7713490) (i:=129643) (s:=2777) (a:=2113) (n:=384) (m:=281) (z:=1670) (w:=(-3474)) t423843_423845 t423845_423847
private theorem t423839_423847 : SumOk 7713490 129643 2777 1345 1433 (-8843) := join (v:=7713490) (i:=129643) (s:=2777) (a:=1345) (n:=768) (m:=665) (z:=(-7039)) (w:=(-1804)) t423839_423843 t423843_423847
private theorem t423832_423847 : SumOk 7713490 129643 2777 1 2777 1 := join (v:=7713490) (i:=129643) (s:=2777) (a:=1) (n:=1344) (m:=1433) (z:=8844) (w:=(-8843)) t423832_423839 t423839_423847
public theorem p19 : SumOk 7713490 129643 2777 1 2777 1 := t423832_423847
private theorem t423847_423848 : SumOk 7711824 129671 2777 1 192 (-106013) := Fast.checkedFast (by decide +kernel)
private theorem t423848_423849 : SumOk 7711824 129671 2777 193 192 112166 := Fast.checkedFast (by decide +kernel)
private theorem t423849_423850 : SumOk 7711824 129671 2777 385 192 72941 := Fast.checkedFast (by decide +kernel)
private theorem t423848_423850 : SumOk 7711824 129671 2777 193 384 185107 := join (v:=7711824) (i:=129671) (s:=2777) (a:=193) (n:=192) (m:=192) (z:=112166) (w:=72941) t423848_423849 t423849_423850
private theorem t423847_423850 : SumOk 7711824 129671 2777 1 576 79094 := join (v:=7711824) (i:=129671) (s:=2777) (a:=1) (n:=192) (m:=384) (z:=(-106013)) (w:=185107) t423847_423848 t423848_423850
private theorem t423850_423851 : SumOk 7711824 129671 2777 577 192 (-77727) := Fast.checkedFast (by decide +kernel)
private theorem t423851_423852 : SumOk 7711824 129671 2777 769 192 36308 := Fast.checkedFast (by decide +kernel)
private theorem t423850_423852 : SumOk 7711824 129671 2777 577 384 (-41419) := join (v:=7711824) (i:=129671) (s:=2777) (a:=577) (n:=192) (m:=192) (z:=(-77727)) (w:=36308) t423850_423851 t423851_423852
private theorem t423852_423853 : SumOk 7711824 129671 2777 961 192 (-51776) := Fast.checkedFast (by decide +kernel)
private theorem t423853_423854 : SumOk 7711824 129671 2777 1153 192 22907 := Fast.checkedFast (by decide +kernel)
private theorem t423852_423854 : SumOk 7711824 129671 2777 961 384 (-28869) := join (v:=7711824) (i:=129671) (s:=2777) (a:=961) (n:=192) (m:=192) (z:=(-51776)) (w:=22907) t423852_423853 t423853_423854
private theorem t423850_423854 : SumOk 7711824 129671 2777 577 768 (-70288) := join (v:=7711824) (i:=129671) (s:=2777) (a:=577) (n:=384) (m:=384) (z:=(-41419)) (w:=(-28869)) t423850_423852 t423852_423854
private theorem t423847_423854 : SumOk 7711824 129671 2777 1 1344 8806 := join (v:=7711824) (i:=129671) (s:=2777) (a:=1) (n:=576) (m:=768) (z:=79094) (w:=(-70288)) t423847_423850 t423850_423854
private theorem t423854_423855 : SumOk 7711824 129671 2777 1345 192 (-1023) := Fast.checkedFast (by decide +kernel)
private theorem t423855_423856 : SumOk 7711824 129671 2777 1537 192 (-13522) := Fast.checkedFast (by decide +kernel)
private theorem t423854_423856 : SumOk 7711824 129671 2777 1345 384 (-14545) := join (v:=7711824) (i:=129671) (s:=2777) (a:=1345) (n:=192) (m:=192) (z:=(-1023)) (w:=(-13522)) t423854_423855 t423855_423856
private theorem t423856_423857 : SumOk 7711824 129671 2777 1729 192 2120 := Fast.checkedFast (by decide +kernel)
private theorem t423857_423858 : SumOk 7711824 129671 2777 1921 192 5401 := Fast.checkedFast (by decide +kernel)
private theorem t423856_423858 : SumOk 7711824 129671 2777 1729 384 7521 := join (v:=7711824) (i:=129671) (s:=2777) (a:=1729) (n:=192) (m:=192) (z:=2120) (w:=5401) t423856_423857 t423857_423858
private theorem t423854_423858 : SumOk 7711824 129671 2777 1345 768 (-7024) := join (v:=7711824) (i:=129671) (s:=2777) (a:=1345) (n:=384) (m:=384) (z:=(-14545)) (w:=7521) t423854_423856 t423856_423858
private theorem t423858_423859 : SumOk 7711824 129671 2777 2113 192 865 := Fast.checkedFast (by decide +kernel)
private theorem t423859_423860 : SumOk 7711824 129671 2777 2305 192 820 := Fast.checkedFast (by decide +kernel)
private theorem t423858_423860 : SumOk 7711824 129671 2777 2113 384 1685 := join (v:=7711824) (i:=129671) (s:=2777) (a:=2113) (n:=192) (m:=192) (z:=865) (w:=820) t423858_423859 t423859_423860
private theorem t423860_423861 : SumOk 7711824 129671 2777 2497 192 (-445) := Fast.checkedFast (by decide +kernel)
private theorem t423861_423862 : SumOk 7711824 129671 2777 2689 89 (-3021) := Fast.checkedFast (by decide +kernel)
private theorem t423860_423862 : SumOk 7711824 129671 2777 2497 281 (-3466) := join (v:=7711824) (i:=129671) (s:=2777) (a:=2497) (n:=192) (m:=89) (z:=(-445)) (w:=(-3021)) t423860_423861 t423861_423862
private theorem t423858_423862 : SumOk 7711824 129671 2777 2113 665 (-1781) := join (v:=7711824) (i:=129671) (s:=2777) (a:=2113) (n:=384) (m:=281) (z:=1685) (w:=(-3466)) t423858_423860 t423860_423862
private theorem t423854_423862 : SumOk 7711824 129671 2777 1345 1433 (-8805) := join (v:=7711824) (i:=129671) (s:=2777) (a:=1345) (n:=768) (m:=665) (z:=(-7024)) (w:=(-1781)) t423854_423858 t423858_423862
private theorem t423847_423862 : SumOk 7711824 129671 2777 1 2777 1 := join (v:=7711824) (i:=129671) (s:=2777) (a:=1) (n:=1344) (m:=1433) (z:=8806) (w:=(-8805)) t423847_423854 t423854_423862
public theorem p20 : SumOk 7711824 129671 2777 1 2777 1 := t423847_423862
private theorem t423862_423863 : SumOk 7709684 129707 2776 1 192 (-105967) := Fast.checkedFast (by decide +kernel)
private theorem t423863_423864 : SumOk 7709684 129707 2776 193 192 112104 := Fast.checkedFast (by decide +kernel)
private theorem t423864_423865 : SumOk 7709684 129707 2776 385 192 72941 := Fast.checkedFast (by decide +kernel)
private theorem t423863_423865 : SumOk 7709684 129707 2776 193 384 185045 := join (v:=7709684) (i:=129707) (s:=2776) (a:=193) (n:=192) (m:=192) (z:=112104) (w:=72941) t423863_423864 t423864_423865
private theorem t423862_423865 : SumOk 7709684 129707 2776 1 576 79078 := join (v:=7709684) (i:=129707) (s:=2776) (a:=1) (n:=192) (m:=384) (z:=(-105967)) (w:=185045) t423862_423863 t423863_423865
private theorem t423865_423866 : SumOk 7709684 129707 2776 577 192 (-77688) := Fast.checkedFast (by decide +kernel)
private theorem t423866_423867 : SumOk 7709684 129707 2776 769 192 36297 := Fast.checkedFast (by decide +kernel)
private theorem t423865_423867 : SumOk 7709684 129707 2776 577 384 (-41391) := join (v:=7709684) (i:=129707) (s:=2776) (a:=577) (n:=192) (m:=192) (z:=(-77688)) (w:=36297) t423865_423866 t423866_423867
private theorem t423867_423868 : SumOk 7709684 129707 2776 961 192 (-51758) := Fast.checkedFast (by decide +kernel)
private theorem t423868_423869 : SumOk 7709684 129707 2776 1153 192 22912 := Fast.checkedFast (by decide +kernel)
private theorem t423867_423869 : SumOk 7709684 129707 2776 961 384 (-28846) := join (v:=7709684) (i:=129707) (s:=2776) (a:=961) (n:=192) (m:=192) (z:=(-51758)) (w:=22912) t423867_423868 t423868_423869
private theorem t423865_423869 : SumOk 7709684 129707 2776 577 768 (-70237) := join (v:=7709684) (i:=129707) (s:=2776) (a:=577) (n:=384) (m:=384) (z:=(-41391)) (w:=(-28846)) t423865_423867 t423867_423869
private theorem t423862_423869 : SumOk 7709684 129707 2776 1 1344 8841 := join (v:=7709684) (i:=129707) (s:=2776) (a:=1) (n:=576) (m:=768) (z:=79078) (w:=(-70237)) t423862_423865 t423865_423869
private theorem t423869_423870 : SumOk 7709684 129707 2776 1345 192 (-1010) := Fast.checkedFast (by decide +kernel)
private theorem t423870_423871 : SumOk 7709684 129707 2776 1537 192 (-13548) := Fast.checkedFast (by decide +kernel)
private theorem t423869_423871 : SumOk 7709684 129707 2776 1345 384 (-14558) := join (v:=7709684) (i:=129707) (s:=2776) (a:=1345) (n:=192) (m:=192) (z:=(-1010)) (w:=(-13548)) t423869_423870 t423870_423871
private theorem t423871_423872 : SumOk 7709684 129707 2776 1729 192 2094 := Fast.checkedFast (by decide +kernel)
private theorem t423872_423873 : SumOk 7709684 129707 2776 1921 192 5404 := Fast.checkedFast (by decide +kernel)
private theorem t423871_423873 : SumOk 7709684 129707 2776 1729 384 7498 := join (v:=7709684) (i:=129707) (s:=2776) (a:=1729) (n:=192) (m:=192) (z:=2094) (w:=5404) t423871_423872 t423872_423873
private theorem t423869_423873 : SumOk 7709684 129707 2776 1345 768 (-7060) := join (v:=7709684) (i:=129707) (s:=2776) (a:=1345) (n:=384) (m:=384) (z:=(-14558)) (w:=7498) t423869_423871 t423871_423873
private theorem t423873_423874 : SumOk 7709684 129707 2776 2113 192 873 := Fast.checkedFast (by decide +kernel)
private theorem t423874_423875 : SumOk 7709684 129707 2776 2305 192 812 := Fast.checkedFast (by decide +kernel)
private theorem t423873_423875 : SumOk 7709684 129707 2776 2113 384 1685 := join (v:=7709684) (i:=129707) (s:=2776) (a:=2113) (n:=192) (m:=192) (z:=873) (w:=812) t423873_423874 t423874_423875
private theorem t423875_423876 : SumOk 7709684 129707 2776 2497 192 (-459) := Fast.checkedFast (by decide +kernel)
private theorem t423876_423877 : SumOk 7709684 129707 2776 2689 88 (-3006) := Fast.checkedFast (by decide +kernel)
private theorem t423875_423877 : SumOk 7709684 129707 2776 2497 280 (-3465) := join (v:=7709684) (i:=129707) (s:=2776) (a:=2497) (n:=192) (m:=88) (z:=(-459)) (w:=(-3006)) t423875_423876 t423876_423877
private theorem t423873_423877 : SumOk 7709684 129707 2776 2113 664 (-1780) := join (v:=7709684) (i:=129707) (s:=2776) (a:=2113) (n:=384) (m:=280) (z:=1685) (w:=(-3465)) t423873_423875 t423875_423877
private theorem t423869_423877 : SumOk 7709684 129707 2776 1345 1432 (-8840) := join (v:=7709684) (i:=129707) (s:=2776) (a:=1345) (n:=768) (m:=664) (z:=(-7060)) (w:=(-1780)) t423869_423873 t423873_423877
private theorem t423862_423877 : SumOk 7709684 129707 2776 1 2776 1 := join (v:=7709684) (i:=129707) (s:=2776) (a:=1) (n:=1344) (m:=1432) (z:=8841) (w:=(-8840)) t423862_423869 t423869_423877
public theorem p21 : SumOk 7709684 129707 2776 1 2776 1 := t423862_423877
private theorem t423877_423878 : SumOk 7708970 129719 2776 1 192 (-105966) := Fast.checkedFast (by decide +kernel)
private theorem t423878_423879 : SumOk 7708970 129719 2776 193 192 112098 := Fast.checkedFast (by decide +kernel)
private theorem t423879_423880 : SumOk 7708970 129719 2776 385 192 72926 := Fast.checkedFast (by decide +kernel)
private theorem t423878_423880 : SumOk 7708970 129719 2776 193 384 185024 := join (v:=7708970) (i:=129719) (s:=2776) (a:=193) (n:=192) (m:=192) (z:=112098) (w:=72926) t423878_423879 t423879_423880
private theorem t423877_423880 : SumOk 7708970 129719 2776 1 576 79058 := join (v:=7708970) (i:=129719) (s:=2776) (a:=1) (n:=192) (m:=384) (z:=(-105966)) (w:=185024) t423877_423878 t423878_423880
private theorem t423880_423881 : SumOk 7708970 129719 2776 577 192 (-77691) := Fast.checkedFast (by decide +kernel)
private theorem t423881_423882 : SumOk 7708970 129719 2776 769 192 36305 := Fast.checkedFast (by decide +kernel)
private theorem t423880_423882 : SumOk 7708970 129719 2776 577 384 (-41386) := join (v:=7708970) (i:=129719) (s:=2776) (a:=577) (n:=192) (m:=192) (z:=(-77691)) (w:=36305) t423880_423881 t423881_423882
private theorem t423882_423883 : SumOk 7708970 129719 2776 961 192 (-51761) := Fast.checkedFast (by decide +kernel)
private theorem t423883_423884 : SumOk 7708970 129719 2776 1153 192 22909 := Fast.checkedFast (by decide +kernel)
private theorem t423882_423884 : SumOk 7708970 129719 2776 961 384 (-28852) := join (v:=7708970) (i:=129719) (s:=2776) (a:=961) (n:=192) (m:=192) (z:=(-51761)) (w:=22909) t423882_423883 t423883_423884
private theorem t423880_423884 : SumOk 7708970 129719 2776 577 768 (-70238) := join (v:=7708970) (i:=129719) (s:=2776) (a:=577) (n:=384) (m:=384) (z:=(-41386)) (w:=(-28852)) t423880_423882 t423882_423884
private theorem t423877_423884 : SumOk 7708970 129719 2776 1 1344 8820 := join (v:=7708970) (i:=129719) (s:=2776) (a:=1) (n:=576) (m:=768) (z:=79058) (w:=(-70238)) t423877_423880 t423880_423884
private theorem t423884_423885 : SumOk 7708970 129719 2776 1345 192 (-1012) := Fast.checkedFast (by decide +kernel)
private theorem t423885_423886 : SumOk 7708970 129719 2776 1537 192 (-13544) := Fast.checkedFast (by decide +kernel)
private theorem t423884_423886 : SumOk 7708970 129719 2776 1345 384 (-14556) := join (v:=7708970) (i:=129719) (s:=2776) (a:=1345) (n:=192) (m:=192) (z:=(-1012)) (w:=(-13544)) t423884_423885 t423885_423886
private theorem t423886_423887 : SumOk 7708970 129719 2776 1729 192 2109 := Fast.checkedFast (by decide +kernel)
private theorem t423887_423888 : SumOk 7708970 129719 2776 1921 192 5408 := Fast.checkedFast (by decide +kernel)
private theorem t423886_423888 : SumOk 7708970 129719 2776 1729 384 7517 := join (v:=7708970) (i:=129719) (s:=2776) (a:=1729) (n:=192) (m:=192) (z:=2109) (w:=5408) t423886_423887 t423887_423888
private theorem t423884_423888 : SumOk 7708970 129719 2776 1345 768 (-7039) := join (v:=7708970) (i:=129719) (s:=2776) (a:=1345) (n:=384) (m:=384) (z:=(-14556)) (w:=7517) t423884_423886 t423886_423888
private theorem t423888_423889 : SumOk 7708970 129719 2776 2113 192 875 := Fast.checkedFast (by decide +kernel)
private theorem t423889_423890 : SumOk 7708970 129719 2776 2305 192 804 := Fast.checkedFast (by decide +kernel)
private theorem t423888_423890 : SumOk 7708970 129719 2776 2113 384 1679 := join (v:=7708970) (i:=129719) (s:=2776) (a:=2113) (n:=192) (m:=192) (z:=875) (w:=804) t423888_423889 t423889_423890
private theorem t423890_423891 : SumOk 7708970 129719 2776 2497 192 (-458) := Fast.checkedFast (by decide +kernel)
private theorem t423891_423892 : SumOk 7708970 129719 2776 2689 88 (-3001) := Fast.checkedFast (by decide +kernel)
private theorem t423890_423892 : SumOk 7708970 129719 2776 2497 280 (-3459) := join (v:=7708970) (i:=129719) (s:=2776) (a:=2497) (n:=192) (m:=88) (z:=(-458)) (w:=(-3001)) t423890_423891 t423891_423892
private theorem t423888_423892 : SumOk 7708970 129719 2776 2113 664 (-1780) := join (v:=7708970) (i:=129719) (s:=2776) (a:=2113) (n:=384) (m:=280) (z:=1679) (w:=(-3459)) t423888_423890 t423890_423892
private theorem t423884_423892 : SumOk 7708970 129719 2776 1345 1432 (-8819) := join (v:=7708970) (i:=129719) (s:=2776) (a:=1345) (n:=768) (m:=664) (z:=(-7039)) (w:=(-1780)) t423884_423888 t423888_423892
private theorem t423877_423892 : SumOk 7708970 129719 2776 1 2776 1 := join (v:=7708970) (i:=129719) (s:=2776) (a:=1) (n:=1344) (m:=1432) (z:=8820) (w:=(-8819)) t423877_423884 t423884_423892
public theorem p22 : SumOk 7708970 129719 2776 1 2776 1 := t423877_423892
private theorem t423892_423893 : SumOk 7708139 129733 2776 1 192 (-105961) := Fast.checkedFast (by decide +kernel)
private theorem t423893_423894 : SumOk 7708139 129733 2776 193 192 112082 := Fast.checkedFast (by decide +kernel)
private theorem t423894_423895 : SumOk 7708139 129733 2776 385 192 72926 := Fast.checkedFast (by decide +kernel)
private theorem t423893_423895 : SumOk 7708139 129733 2776 193 384 185008 := join (v:=7708139) (i:=129733) (s:=2776) (a:=193) (n:=192) (m:=192) (z:=112082) (w:=72926) t423893_423894 t423894_423895
private theorem t423892_423895 : SumOk 7708139 129733 2776 1 576 79047 := join (v:=7708139) (i:=129733) (s:=2776) (a:=1) (n:=192) (m:=384) (z:=(-105961)) (w:=185008) t423892_423893 t423893_423895
private theorem t423895_423896 : SumOk 7708139 129733 2776 577 192 (-77684) := Fast.checkedFast (by decide +kernel)
private theorem t423896_423897 : SumOk 7708139 129733 2776 769 192 36287 := Fast.checkedFast (by decide +kernel)
private theorem t423895_423897 : SumOk 7708139 129733 2776 577 384 (-41397) := join (v:=7708139) (i:=129733) (s:=2776) (a:=577) (n:=192) (m:=192) (z:=(-77684)) (w:=36287) t423895_423896 t423896_423897
private theorem t423897_423898 : SumOk 7708139 129733 2776 961 192 (-51759) := Fast.checkedFast (by decide +kernel)
private theorem t423898_423899 : SumOk 7708139 129733 2776 1153 192 22912 := Fast.checkedFast (by decide +kernel)
private theorem t423897_423899 : SumOk 7708139 129733 2776 961 384 (-28847) := join (v:=7708139) (i:=129733) (s:=2776) (a:=961) (n:=192) (m:=192) (z:=(-51759)) (w:=22912) t423897_423898 t423898_423899
private theorem t423895_423899 : SumOk 7708139 129733 2776 577 768 (-70244) := join (v:=7708139) (i:=129733) (s:=2776) (a:=577) (n:=384) (m:=384) (z:=(-41397)) (w:=(-28847)) t423895_423897 t423897_423899
private theorem t423892_423899 : SumOk 7708139 129733 2776 1 1344 8803 := join (v:=7708139) (i:=129733) (s:=2776) (a:=1) (n:=576) (m:=768) (z:=79047) (w:=(-70244)) t423892_423895 t423895_423899
private theorem t423899_423900 : SumOk 7708139 129733 2776 1345 192 (-1018) := Fast.checkedFast (by decide +kernel)
private theorem t423900_423901 : SumOk 7708139 129733 2776 1537 192 (-13535) := Fast.checkedFast (by decide +kernel)
private theorem t423899_423901 : SumOk 7708139 129733 2776 1345 384 (-14553) := join (v:=7708139) (i:=129733) (s:=2776) (a:=1345) (n:=192) (m:=192) (z:=(-1018)) (w:=(-13535)) t423899_423900 t423900_423901
private theorem t423901_423902 : SumOk 7708139 129733 2776 1729 192 2112 := Fast.checkedFast (by decide +kernel)
private theorem t423902_423903 : SumOk 7708139 129733 2776 1921 192 5407 := Fast.checkedFast (by decide +kernel)
private theorem t423901_423903 : SumOk 7708139 129733 2776 1729 384 7519 := join (v:=7708139) (i:=129733) (s:=2776) (a:=1729) (n:=192) (m:=192) (z:=2112) (w:=5407) t423901_423902 t423902_423903
private theorem t423899_423903 : SumOk 7708139 129733 2776 1345 768 (-7034) := join (v:=7708139) (i:=129733) (s:=2776) (a:=1345) (n:=384) (m:=384) (z:=(-14553)) (w:=7519) t423899_423901 t423901_423903
private theorem t423903_423904 : SumOk 7708139 129733 2776 2113 192 898 := Fast.checkedFast (by decide +kernel)
private theorem t423904_423905 : SumOk 7708139 129733 2776 2305 192 793 := Fast.checkedFast (by decide +kernel)
private theorem t423903_423905 : SumOk 7708139 129733 2776 2113 384 1691 := join (v:=7708139) (i:=129733) (s:=2776) (a:=2113) (n:=192) (m:=192) (z:=898) (w:=793) t423903_423904 t423904_423905
private theorem t423905_423906 : SumOk 7708139 129733 2776 2497 192 (-472) := Fast.checkedFast (by decide +kernel)
private theorem t423906_423907 : SumOk 7708139 129733 2776 2689 88 (-2987) := Fast.checkedFast (by decide +kernel)
private theorem t423905_423907 : SumOk 7708139 129733 2776 2497 280 (-3459) := join (v:=7708139) (i:=129733) (s:=2776) (a:=2497) (n:=192) (m:=88) (z:=(-472)) (w:=(-2987)) t423905_423906 t423906_423907
private theorem t423903_423907 : SumOk 7708139 129733 2776 2113 664 (-1768) := join (v:=7708139) (i:=129733) (s:=2776) (a:=2113) (n:=384) (m:=280) (z:=1691) (w:=(-3459)) t423903_423905 t423905_423907
private theorem t423899_423907 : SumOk 7708139 129733 2776 1345 1432 (-8802) := join (v:=7708139) (i:=129733) (s:=2776) (a:=1345) (n:=768) (m:=664) (z:=(-7034)) (w:=(-1768)) t423899_423903 t423903_423907
private theorem t423892_423907 : SumOk 7708139 129733 2776 1 2776 1 := join (v:=7708139) (i:=129733) (s:=2776) (a:=1) (n:=1344) (m:=1432) (z:=8803) (w:=(-8802)) t423892_423899 t423899_423907
public theorem p23 : SumOk 7708139 129733 2776 1 2776 1 := t423892_423907
private theorem t423907_423908 : SumOk 7707901 129737 2776 1 192 (-105946) := Fast.checkedFast (by decide +kernel)
private theorem t423908_423909 : SumOk 7707901 129737 2776 193 192 112081 := Fast.checkedFast (by decide +kernel)
private theorem t423909_423910 : SumOk 7707901 129737 2776 385 192 72927 := Fast.checkedFast (by decide +kernel)
private theorem t423908_423910 : SumOk 7707901 129737 2776 193 384 185008 := join (v:=7707901) (i:=129737) (s:=2776) (a:=193) (n:=192) (m:=192) (z:=112081) (w:=72927) t423908_423909 t423909_423910
private theorem t423907_423910 : SumOk 7707901 129737 2776 1 576 79062 := join (v:=7707901) (i:=129737) (s:=2776) (a:=1) (n:=192) (m:=384) (z:=(-105946)) (w:=185008) t423907_423908 t423908_423910
private theorem t423910_423911 : SumOk 7707901 129737 2776 577 192 (-77681) := Fast.checkedFast (by decide +kernel)
private theorem t423911_423912 : SumOk 7707901 129737 2776 769 192 36274 := Fast.checkedFast (by decide +kernel)
private theorem t423910_423912 : SumOk 7707901 129737 2776 577 384 (-41407) := join (v:=7707901) (i:=129737) (s:=2776) (a:=577) (n:=192) (m:=192) (z:=(-77681)) (w:=36274) t423910_423911 t423911_423912
private theorem t423912_423913 : SumOk 7707901 129737 2776 961 192 (-51763) := Fast.checkedFast (by decide +kernel)
private theorem t423913_423914 : SumOk 7707901 129737 2776 1153 192 22907 := Fast.checkedFast (by decide +kernel)
private theorem t423912_423914 : SumOk 7707901 129737 2776 961 384 (-28856) := join (v:=7707901) (i:=129737) (s:=2776) (a:=961) (n:=192) (m:=192) (z:=(-51763)) (w:=22907) t423912_423913 t423913_423914
private theorem t423910_423914 : SumOk 7707901 129737 2776 577 768 (-70263) := join (v:=7707901) (i:=129737) (s:=2776) (a:=577) (n:=384) (m:=384) (z:=(-41407)) (w:=(-28856)) t423910_423912 t423912_423914
private theorem t423907_423914 : SumOk 7707901 129737 2776 1 1344 8799 := join (v:=7707901) (i:=129737) (s:=2776) (a:=1) (n:=576) (m:=768) (z:=79062) (w:=(-70263)) t423907_423910 t423910_423914
private theorem t423914_423915 : SumOk 7707901 129737 2776 1345 192 (-1014) := Fast.checkedFast (by decide +kernel)
private theorem t423915_423916 : SumOk 7707901 129737 2776 1537 192 (-13531) := Fast.checkedFast (by decide +kernel)
private theorem t423914_423916 : SumOk 7707901 129737 2776 1345 384 (-14545) := join (v:=7707901) (i:=129737) (s:=2776) (a:=1345) (n:=192) (m:=192) (z:=(-1014)) (w:=(-13531)) t423914_423915 t423915_423916
private theorem t423916_423917 : SumOk 7707901 129737 2776 1729 192 2113 := Fast.checkedFast (by decide +kernel)
private theorem t423917_423918 : SumOk 7707901 129737 2776 1921 192 5399 := Fast.checkedFast (by decide +kernel)
private theorem t423916_423918 : SumOk 7707901 129737 2776 1729 384 7512 := join (v:=7707901) (i:=129737) (s:=2776) (a:=1729) (n:=192) (m:=192) (z:=2113) (w:=5399) t423916_423917 t423917_423918
private theorem t423914_423918 : SumOk 7707901 129737 2776 1345 768 (-7033) := join (v:=7707901) (i:=129737) (s:=2776) (a:=1345) (n:=384) (m:=384) (z:=(-14545)) (w:=7512) t423914_423916 t423916_423918
private theorem t423918_423919 : SumOk 7707901 129737 2776 2113 192 898 := Fast.checkedFast (by decide +kernel)
private theorem t423919_423920 : SumOk 7707901 129737 2776 2305 192 802 := Fast.checkedFast (by decide +kernel)
private theorem t423918_423920 : SumOk 7707901 129737 2776 2113 384 1700 := join (v:=7707901) (i:=129737) (s:=2776) (a:=2113) (n:=192) (m:=192) (z:=898) (w:=802) t423918_423919 t423919_423920
private theorem t423920_423921 : SumOk 7707901 129737 2776 2497 192 (-477) := Fast.checkedFast (by decide +kernel)
private theorem t423921_423922 : SumOk 7707901 129737 2776 2689 88 (-2988) := Fast.checkedFast (by decide +kernel)
private theorem t423920_423922 : SumOk 7707901 129737 2776 2497 280 (-3465) := join (v:=7707901) (i:=129737) (s:=2776) (a:=2497) (n:=192) (m:=88) (z:=(-477)) (w:=(-2988)) t423920_423921 t423921_423922
private theorem t423918_423922 : SumOk 7707901 129737 2776 2113 664 (-1765) := join (v:=7707901) (i:=129737) (s:=2776) (a:=2113) (n:=384) (m:=280) (z:=1700) (w:=(-3465)) t423918_423920 t423920_423922
private theorem t423914_423922 : SumOk 7707901 129737 2776 1345 1432 (-8798) := join (v:=7707901) (i:=129737) (s:=2776) (a:=1345) (n:=768) (m:=664) (z:=(-7033)) (w:=(-1765)) t423914_423918 t423918_423922
private theorem t423907_423922 : SumOk 7707901 129737 2776 1 2776 1 := join (v:=7707901) (i:=129737) (s:=2776) (a:=1) (n:=1344) (m:=1432) (z:=8799) (w:=(-8798)) t423907_423914 t423914_423922
public theorem p24 : SumOk 7707901 129737 2776 1 2776 1 := t423907_423922
private theorem t423922_423923 : SumOk 7707188 129749 2776 1 192 (-105956) := Fast.checkedFast (by decide +kernel)
private theorem t423923_423924 : SumOk 7707188 129749 2776 193 192 112086 := Fast.checkedFast (by decide +kernel)
private theorem t423924_423925 : SumOk 7707188 129749 2776 385 192 72943 := Fast.checkedFast (by decide +kernel)
private theorem t423923_423925 : SumOk 7707188 129749 2776 193 384 185029 := join (v:=7707188) (i:=129749) (s:=2776) (a:=193) (n:=192) (m:=192) (z:=112086) (w:=72943) t423923_423924 t423924_423925
private theorem t423922_423925 : SumOk 7707188 129749 2776 1 576 79073 := join (v:=7707188) (i:=129749) (s:=2776) (a:=1) (n:=192) (m:=384) (z:=(-105956)) (w:=185029) t423922_423923 t423923_423925
private theorem t423925_423926 : SumOk 7707188 129749 2776 577 192 (-77680) := Fast.checkedFast (by decide +kernel)
private theorem t423926_423927 : SumOk 7707188 129749 2776 769 192 36273 := Fast.checkedFast (by decide +kernel)
private theorem t423925_423927 : SumOk 7707188 129749 2776 577 384 (-41407) := join (v:=7707188) (i:=129749) (s:=2776) (a:=577) (n:=192) (m:=192) (z:=(-77680)) (w:=36273) t423925_423926 t423926_423927
private theorem t423927_423928 : SumOk 7707188 129749 2776 961 192 (-51752) := Fast.checkedFast (by decide +kernel)
private theorem t423928_423929 : SumOk 7707188 129749 2776 1153 192 22914 := Fast.checkedFast (by decide +kernel)
private theorem t423927_423929 : SumOk 7707188 129749 2776 961 384 (-28838) := join (v:=7707188) (i:=129749) (s:=2776) (a:=961) (n:=192) (m:=192) (z:=(-51752)) (w:=22914) t423927_423928 t423928_423929
private theorem t423925_423929 : SumOk 7707188 129749 2776 577 768 (-70245) := join (v:=7707188) (i:=129749) (s:=2776) (a:=577) (n:=384) (m:=384) (z:=(-41407)) (w:=(-28838)) t423925_423927 t423927_423929
private theorem t423922_423929 : SumOk 7707188 129749 2776 1 1344 8828 := join (v:=7707188) (i:=129749) (s:=2776) (a:=1) (n:=576) (m:=768) (z:=79073) (w:=(-70245)) t423922_423925 t423925_423929
private theorem t423929_423930 : SumOk 7707188 129749 2776 1345 192 (-1011) := Fast.checkedFast (by decide +kernel)
private theorem t423930_423931 : SumOk 7707188 129749 2776 1537 192 (-13532) := Fast.checkedFast (by decide +kernel)
private theorem t423931_423932 : SumOk 7707188 129749 2776 1729 192 2114 := Fast.checkedFast (by decide +kernel)
private theorem t423930_423932 : SumOk 7707188 129749 2776 1537 384 (-11418) := join (v:=7707188) (i:=129749) (s:=2776) (a:=1537) (n:=192) (m:=192) (z:=(-13532)) (w:=2114) t423930_423931 t423931_423932
private theorem t423929_423932 : SumOk 7707188 129749 2776 1345 576 (-12429) := join (v:=7707188) (i:=129749) (s:=2776) (a:=1345) (n:=192) (m:=384) (z:=(-1011)) (w:=(-11418)) t423929_423930 t423930_423932
private theorem t423932_423933 : SumOk 7707188 129749 2776 1921 192 5390 := Fast.checkedFast (by decide +kernel)
private theorem t423933_423934 : SumOk 7707188 129749 2776 2113 192 889 := Fast.checkedFast (by decide +kernel)
private theorem t423932_423934 : SumOk 7707188 129749 2776 1921 384 6279 := join (v:=7707188) (i:=129749) (s:=2776) (a:=1921) (n:=192) (m:=192) (z:=5390) (w:=889) t423932_423933 t423933_423934
private theorem t423934_423935 : SumOk 7707188 129749 2776 2305 192 786 := Fast.checkedFast (by decide +kernel)
private theorem t423935_423936 : SumOk 7707188 129749 2776 2497 192 (-478) := Fast.checkedFast (by decide +kernel)
private theorem t423934_423936 : SumOk 7707188 129749 2776 2305 384 308 := join (v:=7707188) (i:=129749) (s:=2776) (a:=2305) (n:=192) (m:=192) (z:=786) (w:=(-478)) t423934_423935 t423935_423936
private theorem t423932_423936 : SumOk 7707188 129749 2776 1921 768 6587 := join (v:=7707188) (i:=129749) (s:=2776) (a:=1921) (n:=384) (m:=384) (z:=6279) (w:=308) t423932_423934 t423934_423936
private theorem t423929_423936 : SumOk 7707188 129749 2776 1345 1344 (-5842) := join (v:=7707188) (i:=129749) (s:=2776) (a:=1345) (n:=576) (m:=768) (z:=(-12429)) (w:=6587) t423929_423932 t423932_423936
private theorem t423922_423936 : SumOk 7707188 129749 2776 1 2688 2986 := join (v:=7707188) (i:=129749) (s:=2776) (a:=1) (n:=1344) (m:=1344) (z:=8828) (w:=(-5842)) t423922_423929 t423929_423936
public theorem p25 : SumOk 7707188 129749 2776 1 2688 2986 := t423922_423936
end ButheNumeric.SparseBlock1103
