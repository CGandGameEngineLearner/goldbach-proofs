module
public import FastNumeric
namespace ButheNumeric.SparseBlock1098
private theorem t421632_421633 : SumOk 7809632 128047 2794 961 192 (-52236) := Fast.checkedFast (by decide +kernel)
private theorem t421633_421634 : SumOk 7809632 128047 2794 1153 192 22985 := Fast.checkedFast (by decide +kernel)
private theorem t421632_421634 : SumOk 7809632 128047 2794 961 384 (-29251) := join (v:=7809632) (i:=128047) (s:=2794) (a:=961) (n:=192) (m:=192) (z:=(-52236)) (w:=22985) t421632_421633 t421633_421634
private theorem t421634_421635 : SumOk 7809632 128047 2794 1345 192 (-898) := Fast.checkedFast (by decide +kernel)
private theorem t421635_421636 : SumOk 7809632 128047 2794 1537 192 (-13772) := Fast.checkedFast (by decide +kernel)
private theorem t421636_421637 : SumOk 7809632 128047 2794 1729 192 2407 := Fast.checkedFast (by decide +kernel)
private theorem t421635_421637 : SumOk 7809632 128047 2794 1537 384 (-11365) := join (v:=7809632) (i:=128047) (s:=2794) (a:=1537) (n:=192) (m:=192) (z:=(-13772)) (w:=2407) t421635_421636 t421636_421637
private theorem t421634_421637 : SumOk 7809632 128047 2794 1345 576 (-12263) := join (v:=7809632) (i:=128047) (s:=2794) (a:=1345) (n:=192) (m:=384) (z:=(-898)) (w:=(-11365)) t421634_421635 t421635_421637
private theorem t421632_421637 : SumOk 7809632 128047 2794 961 960 (-41514) := join (v:=7809632) (i:=128047) (s:=2794) (a:=961) (n:=384) (m:=576) (z:=(-29251)) (w:=(-12263)) t421632_421634 t421634_421637
private theorem t421637_421638 : SumOk 7809632 128047 2794 1921 192 5381 := Fast.checkedFast (by decide +kernel)
private theorem t421638_421639 : SumOk 7809632 128047 2794 2113 192 255 := Fast.checkedFast (by decide +kernel)
private theorem t421637_421639 : SumOk 7809632 128047 2794 1921 384 5636 := join (v:=7809632) (i:=128047) (s:=2794) (a:=1921) (n:=192) (m:=192) (z:=5381) (w:=255) t421637_421638 t421638_421639
private theorem t421639_421640 : SumOk 7809632 128047 2794 2305 192 1119 := Fast.checkedFast (by decide +kernel)
private theorem t421640_421641 : SumOk 7809632 128047 2794 2497 192 358 := Fast.checkedFast (by decide +kernel)
private theorem t421641_421642 : SumOk 7809632 128047 2794 2689 106 (-3708) := Fast.checkedFast (by decide +kernel)
private theorem t421640_421642 : SumOk 7809632 128047 2794 2497 298 (-3350) := join (v:=7809632) (i:=128047) (s:=2794) (a:=2497) (n:=192) (m:=106) (z:=358) (w:=(-3708)) t421640_421641 t421641_421642
private theorem t421639_421642 : SumOk 7809632 128047 2794 2305 490 (-2231) := join (v:=7809632) (i:=128047) (s:=2794) (a:=2305) (n:=192) (m:=298) (z:=1119) (w:=(-3350)) t421639_421640 t421640_421642
private theorem t421637_421642 : SumOk 7809632 128047 2794 1921 874 3405 := join (v:=7809632) (i:=128047) (s:=2794) (a:=1921) (n:=384) (m:=490) (z:=5636) (w:=(-2231)) t421637_421639 t421639_421642
private theorem t421632_421642 : SumOk 7809632 128047 2794 961 1834 (-38109) := join (v:=7809632) (i:=128047) (s:=2794) (a:=961) (n:=960) (m:=874) (z:=(-41514)) (w:=3405) t421632_421637 t421637_421642
public theorem p0 : SumOk 7809632 128047 2794 961 1834 (-38109) := t421632_421642
private theorem t421642_421643 : SumOk 7809266 128053 2794 1 192 (-107463) := Fast.checkedFast (by decide +kernel)
private theorem t421643_421644 : SumOk 7809266 128053 2794 193 192 113528 := Fast.checkedFast (by decide +kernel)
private theorem t421644_421645 : SumOk 7809266 128053 2794 385 192 74143 := Fast.checkedFast (by decide +kernel)
private theorem t421643_421645 : SumOk 7809266 128053 2794 193 384 187671 := join (v:=7809266) (i:=128053) (s:=2794) (a:=193) (n:=192) (m:=192) (z:=113528) (w:=74143) t421643_421644 t421644_421645
private theorem t421642_421645 : SumOk 7809266 128053 2794 1 576 80208 := join (v:=7809266) (i:=128053) (s:=2794) (a:=1) (n:=192) (m:=384) (z:=(-107463)) (w:=187671) t421642_421643 t421643_421645
private theorem t421645_421646 : SumOk 7809266 128053 2794 577 192 (-78688) := Fast.checkedFast (by decide +kernel)
private theorem t421646_421647 : SumOk 7809266 128053 2794 769 192 36585 := Fast.checkedFast (by decide +kernel)
private theorem t421645_421647 : SumOk 7809266 128053 2794 577 384 (-42103) := join (v:=7809266) (i:=128053) (s:=2794) (a:=577) (n:=192) (m:=192) (z:=(-78688)) (w:=36585) t421645_421646 t421646_421647
private theorem t421647_421648 : SumOk 7809266 128053 2794 961 192 (-52231) := Fast.checkedFast (by decide +kernel)
private theorem t421648_421649 : SumOk 7809266 128053 2794 1153 192 22994 := Fast.checkedFast (by decide +kernel)
private theorem t421647_421649 : SumOk 7809266 128053 2794 961 384 (-29237) := join (v:=7809266) (i:=128053) (s:=2794) (a:=961) (n:=192) (m:=192) (z:=(-52231)) (w:=22994) t421647_421648 t421648_421649
private theorem t421645_421649 : SumOk 7809266 128053 2794 577 768 (-71340) := join (v:=7809266) (i:=128053) (s:=2794) (a:=577) (n:=384) (m:=384) (z:=(-42103)) (w:=(-29237)) t421645_421647 t421647_421649
private theorem t421642_421649 : SumOk 7809266 128053 2794 1 1344 8868 := join (v:=7809266) (i:=128053) (s:=2794) (a:=1) (n:=576) (m:=768) (z:=80208) (w:=(-71340)) t421642_421645 t421645_421649
private theorem t421649_421650 : SumOk 7809266 128053 2794 1345 192 (-890) := Fast.checkedFast (by decide +kernel)
private theorem t421650_421651 : SumOk 7809266 128053 2794 1537 192 (-13769) := Fast.checkedFast (by decide +kernel)
private theorem t421649_421651 : SumOk 7809266 128053 2794 1345 384 (-14659) := join (v:=7809266) (i:=128053) (s:=2794) (a:=1345) (n:=192) (m:=192) (z:=(-890)) (w:=(-13769)) t421649_421650 t421650_421651
private theorem t421651_421652 : SumOk 7809266 128053 2794 1729 192 2399 := Fast.checkedFast (by decide +kernel)
private theorem t421652_421653 : SumOk 7809266 128053 2794 1921 192 5379 := Fast.checkedFast (by decide +kernel)
private theorem t421651_421653 : SumOk 7809266 128053 2794 1729 384 7778 := join (v:=7809266) (i:=128053) (s:=2794) (a:=1729) (n:=192) (m:=192) (z:=2399) (w:=5379) t421651_421652 t421652_421653
private theorem t421649_421653 : SumOk 7809266 128053 2794 1345 768 (-6881) := join (v:=7809266) (i:=128053) (s:=2794) (a:=1345) (n:=384) (m:=384) (z:=(-14659)) (w:=7778) t421649_421651 t421651_421653
private theorem t421653_421654 : SumOk 7809266 128053 2794 2113 192 261 := Fast.checkedFast (by decide +kernel)
private theorem t421654_421655 : SumOk 7809266 128053 2794 2305 192 1113 := Fast.checkedFast (by decide +kernel)
private theorem t421653_421655 : SumOk 7809266 128053 2794 2113 384 1374 := join (v:=7809266) (i:=128053) (s:=2794) (a:=2113) (n:=192) (m:=192) (z:=261) (w:=1113) t421653_421654 t421654_421655
private theorem t421655_421656 : SumOk 7809266 128053 2794 2497 192 360 := Fast.checkedFast (by decide +kernel)
private theorem t421656_421657 : SumOk 7809266 128053 2794 2689 106 (-3720) := Fast.checkedFast (by decide +kernel)
private theorem t421655_421657 : SumOk 7809266 128053 2794 2497 298 (-3360) := join (v:=7809266) (i:=128053) (s:=2794) (a:=2497) (n:=192) (m:=106) (z:=360) (w:=(-3720)) t421655_421656 t421656_421657
private theorem t421653_421657 : SumOk 7809266 128053 2794 2113 682 (-1986) := join (v:=7809266) (i:=128053) (s:=2794) (a:=2113) (n:=384) (m:=298) (z:=1374) (w:=(-3360)) t421653_421655 t421655_421657
private theorem t421649_421657 : SumOk 7809266 128053 2794 1345 1450 (-8867) := join (v:=7809266) (i:=128053) (s:=2794) (a:=1345) (n:=768) (m:=682) (z:=(-6881)) (w:=(-1986)) t421649_421653 t421653_421657
private theorem t421642_421657 : SumOk 7809266 128053 2794 1 2794 1 := join (v:=7809266) (i:=128053) (s:=2794) (a:=1) (n:=1344) (m:=1450) (z:=8868) (w:=(-8867)) t421642_421649 t421649_421657
public theorem p1 : SumOk 7809266 128053 2794 1 2794 1 := t421642_421657
private theorem t421657_421658 : SumOk 7806462 128099 2794 1 192 (-107412) := Fast.checkedFast (by decide +kernel)
private theorem t421658_421659 : SumOk 7806462 128099 2794 193 192 113448 := Fast.checkedFast (by decide +kernel)
private theorem t421659_421660 : SumOk 7806462 128099 2794 385 192 74103 := Fast.checkedFast (by decide +kernel)
private theorem t421658_421660 : SumOk 7806462 128099 2794 193 384 187551 := join (v:=7806462) (i:=128099) (s:=2794) (a:=193) (n:=192) (m:=192) (z:=113448) (w:=74103) t421658_421659 t421659_421660
private theorem t421657_421660 : SumOk 7806462 128099 2794 1 576 80139 := join (v:=7806462) (i:=128099) (s:=2794) (a:=1) (n:=192) (m:=384) (z:=(-107412)) (w:=187551) t421657_421658 t421658_421660
private theorem t421660_421661 : SumOk 7806462 128099 2794 577 192 (-78653) := Fast.checkedFast (by decide +kernel)
private theorem t421661_421662 : SumOk 7806462 128099 2794 769 192 36586 := Fast.checkedFast (by decide +kernel)
private theorem t421660_421662 : SumOk 7806462 128099 2794 577 384 (-42067) := join (v:=7806462) (i:=128099) (s:=2794) (a:=577) (n:=192) (m:=192) (z:=(-78653)) (w:=36586) t421660_421661 t421661_421662
private theorem t421662_421663 : SumOk 7806462 128099 2794 961 192 (-52213) := Fast.checkedFast (by decide +kernel)
private theorem t421663_421664 : SumOk 7806462 128099 2794 1153 192 22995 := Fast.checkedFast (by decide +kernel)
private theorem t421662_421664 : SumOk 7806462 128099 2794 961 384 (-29218) := join (v:=7806462) (i:=128099) (s:=2794) (a:=961) (n:=192) (m:=192) (z:=(-52213)) (w:=22995) t421662_421663 t421663_421664
private theorem t421660_421664 : SumOk 7806462 128099 2794 577 768 (-71285) := join (v:=7806462) (i:=128099) (s:=2794) (a:=577) (n:=384) (m:=384) (z:=(-42067)) (w:=(-29218)) t421660_421662 t421662_421664
private theorem t421657_421664 : SumOk 7806462 128099 2794 1 1344 8854 := join (v:=7806462) (i:=128099) (s:=2794) (a:=1) (n:=576) (m:=768) (z:=80139) (w:=(-71285)) t421657_421660 t421660_421664
private theorem t421664_421665 : SumOk 7806462 128099 2794 1345 192 (-879) := Fast.checkedFast (by decide +kernel)
private theorem t421665_421666 : SumOk 7806462 128099 2794 1537 192 (-13749) := Fast.checkedFast (by decide +kernel)
private theorem t421664_421666 : SumOk 7806462 128099 2794 1345 384 (-14628) := join (v:=7806462) (i:=128099) (s:=2794) (a:=1345) (n:=192) (m:=192) (z:=(-879)) (w:=(-13749)) t421664_421665 t421665_421666
private theorem t421666_421667 : SumOk 7806462 128099 2794 1729 192 2386 := Fast.checkedFast (by decide +kernel)
private theorem t421667_421668 : SumOk 7806462 128099 2794 1921 192 5360 := Fast.checkedFast (by decide +kernel)
private theorem t421666_421668 : SumOk 7806462 128099 2794 1729 384 7746 := join (v:=7806462) (i:=128099) (s:=2794) (a:=1729) (n:=192) (m:=192) (z:=2386) (w:=5360) t421666_421667 t421667_421668
private theorem t421664_421668 : SumOk 7806462 128099 2794 1345 768 (-6882) := join (v:=7806462) (i:=128099) (s:=2794) (a:=1345) (n:=384) (m:=384) (z:=(-14628)) (w:=7746) t421664_421666 t421666_421668
private theorem t421668_421669 : SumOk 7806462 128099 2794 2113 192 286 := Fast.checkedFast (by decide +kernel)
private theorem t421669_421670 : SumOk 7806462 128099 2794 2305 192 1110 := Fast.checkedFast (by decide +kernel)
private theorem t421668_421670 : SumOk 7806462 128099 2794 2113 384 1396 := join (v:=7806462) (i:=128099) (s:=2794) (a:=2113) (n:=192) (m:=192) (z:=286) (w:=1110) t421668_421669 t421669_421670
private theorem t421670_421671 : SumOk 7806462 128099 2794 2497 192 333 := Fast.checkedFast (by decide +kernel)
private theorem t421671_421672 : SumOk 7806462 128099 2794 2689 106 (-3700) := Fast.checkedFast (by decide +kernel)
private theorem t421670_421672 : SumOk 7806462 128099 2794 2497 298 (-3367) := join (v:=7806462) (i:=128099) (s:=2794) (a:=2497) (n:=192) (m:=106) (z:=333) (w:=(-3700)) t421670_421671 t421671_421672
private theorem t421668_421672 : SumOk 7806462 128099 2794 2113 682 (-1971) := join (v:=7806462) (i:=128099) (s:=2794) (a:=2113) (n:=384) (m:=298) (z:=1396) (w:=(-3367)) t421668_421670 t421670_421672
private theorem t421664_421672 : SumOk 7806462 128099 2794 1345 1450 (-8853) := join (v:=7806462) (i:=128099) (s:=2794) (a:=1345) (n:=768) (m:=682) (z:=(-6882)) (w:=(-1971)) t421664_421668 t421668_421672
private theorem t421657_421672 : SumOk 7806462 128099 2794 1 2794 1 := join (v:=7806462) (i:=128099) (s:=2794) (a:=1) (n:=1344) (m:=1450) (z:=8854) (w:=(-8853)) t421657_421664 t421664_421672
public theorem p2 : SumOk 7806462 128099 2794 1 2794 1 := t421657_421672
private theorem t421672_421673 : SumOk 7805730 128111 2793 1 192 (-107416) := Fast.checkedFast (by decide +kernel)
private theorem t421673_421674 : SumOk 7805730 128111 2793 193 192 113463 := Fast.checkedFast (by decide +kernel)
private theorem t421674_421675 : SumOk 7805730 128111 2793 385 192 74089 := Fast.checkedFast (by decide +kernel)
private theorem t421673_421675 : SumOk 7805730 128111 2793 193 384 187552 := join (v:=7805730) (i:=128111) (s:=2793) (a:=193) (n:=192) (m:=192) (z:=113463) (w:=74089) t421673_421674 t421674_421675
private theorem t421672_421675 : SumOk 7805730 128111 2793 1 576 80136 := join (v:=7805730) (i:=128111) (s:=2793) (a:=1) (n:=192) (m:=384) (z:=(-107416)) (w:=187552) t421672_421673 t421673_421675
private theorem t421675_421676 : SumOk 7805730 128111 2793 577 192 (-78668) := Fast.checkedFast (by decide +kernel)
private theorem t421676_421677 : SumOk 7805730 128111 2793 769 192 36584 := Fast.checkedFast (by decide +kernel)
private theorem t421675_421677 : SumOk 7805730 128111 2793 577 384 (-42084) := join (v:=7805730) (i:=128111) (s:=2793) (a:=577) (n:=192) (m:=192) (z:=(-78668)) (w:=36584) t421675_421676 t421676_421677
private theorem t421677_421678 : SumOk 7805730 128111 2793 961 192 (-52217) := Fast.checkedFast (by decide +kernel)
private theorem t421678_421679 : SumOk 7805730 128111 2793 1153 192 23004 := Fast.checkedFast (by decide +kernel)
private theorem t421677_421679 : SumOk 7805730 128111 2793 961 384 (-29213) := join (v:=7805730) (i:=128111) (s:=2793) (a:=961) (n:=192) (m:=192) (z:=(-52217)) (w:=23004) t421677_421678 t421678_421679
private theorem t421675_421679 : SumOk 7805730 128111 2793 577 768 (-71297) := join (v:=7805730) (i:=128111) (s:=2793) (a:=577) (n:=384) (m:=384) (z:=(-42084)) (w:=(-29213)) t421675_421677 t421677_421679
private theorem t421672_421679 : SumOk 7805730 128111 2793 1 1344 8839 := join (v:=7805730) (i:=128111) (s:=2793) (a:=1) (n:=576) (m:=768) (z:=80136) (w:=(-71297)) t421672_421675 t421675_421679
private theorem t421679_421680 : SumOk 7805730 128111 2793 1345 192 (-897) := Fast.checkedFast (by decide +kernel)
private theorem t421680_421681 : SumOk 7805730 128111 2793 1537 192 (-13756) := Fast.checkedFast (by decide +kernel)
private theorem t421679_421681 : SumOk 7805730 128111 2793 1345 384 (-14653) := join (v:=7805730) (i:=128111) (s:=2793) (a:=1345) (n:=192) (m:=192) (z:=(-897)) (w:=(-13756)) t421679_421680 t421680_421681
private theorem t421681_421682 : SumOk 7805730 128111 2793 1729 192 2400 := Fast.checkedFast (by decide +kernel)
private theorem t421682_421683 : SumOk 7805730 128111 2793 1921 192 5377 := Fast.checkedFast (by decide +kernel)
private theorem t421681_421683 : SumOk 7805730 128111 2793 1729 384 7777 := join (v:=7805730) (i:=128111) (s:=2793) (a:=1729) (n:=192) (m:=192) (z:=2400) (w:=5377) t421681_421682 t421682_421683
private theorem t421679_421683 : SumOk 7805730 128111 2793 1345 768 (-6876) := join (v:=7805730) (i:=128111) (s:=2793) (a:=1345) (n:=384) (m:=384) (z:=(-14653)) (w:=7777) t421679_421681 t421681_421683
private theorem t421683_421684 : SumOk 7805730 128111 2793 2113 192 282 := Fast.checkedFast (by decide +kernel)
private theorem t421684_421685 : SumOk 7805730 128111 2793 2305 192 1102 := Fast.checkedFast (by decide +kernel)
private theorem t421683_421685 : SumOk 7805730 128111 2793 2113 384 1384 := join (v:=7805730) (i:=128111) (s:=2793) (a:=2113) (n:=192) (m:=192) (z:=282) (w:=1102) t421683_421684 t421684_421685
private theorem t421685_421686 : SumOk 7805730 128111 2793 2497 192 339 := Fast.checkedFast (by decide +kernel)
private theorem t421686_421687 : SumOk 7805730 128111 2793 2689 105 (-3685) := Fast.checkedFast (by decide +kernel)
private theorem t421685_421687 : SumOk 7805730 128111 2793 2497 297 (-3346) := join (v:=7805730) (i:=128111) (s:=2793) (a:=2497) (n:=192) (m:=105) (z:=339) (w:=(-3685)) t421685_421686 t421686_421687
private theorem t421683_421687 : SumOk 7805730 128111 2793 2113 681 (-1962) := join (v:=7805730) (i:=128111) (s:=2793) (a:=2113) (n:=384) (m:=297) (z:=1384) (w:=(-3346)) t421683_421685 t421685_421687
private theorem t421679_421687 : SumOk 7805730 128111 2793 1345 1449 (-8838) := join (v:=7805730) (i:=128111) (s:=2793) (a:=1345) (n:=768) (m:=681) (z:=(-6876)) (w:=(-1962)) t421679_421683 t421683_421687
private theorem t421672_421687 : SumOk 7805730 128111 2793 1 2793 1 := join (v:=7805730) (i:=128111) (s:=2793) (a:=1) (n:=1344) (m:=1449) (z:=8839) (w:=(-8838)) t421672_421679 t421679_421687
public theorem p3 : SumOk 7805730 128111 2793 1 2793 1 := t421672_421687
private theorem t421687_421688 : SumOk 7805609 128113 2793 1 192 (-107425) := Fast.checkedFast (by decide +kernel)
private theorem t421688_421689 : SumOk 7805609 128113 2793 193 192 113479 := Fast.checkedFast (by decide +kernel)
private theorem t421689_421690 : SumOk 7805609 128113 2793 385 192 74086 := Fast.checkedFast (by decide +kernel)
private theorem t421688_421690 : SumOk 7805609 128113 2793 193 384 187565 := join (v:=7805609) (i:=128113) (s:=2793) (a:=193) (n:=192) (m:=192) (z:=113479) (w:=74086) t421688_421689 t421689_421690
private theorem t421687_421690 : SumOk 7805609 128113 2793 1 576 80140 := join (v:=7805609) (i:=128113) (s:=2793) (a:=1) (n:=192) (m:=384) (z:=(-107425)) (w:=187565) t421687_421688 t421688_421690
private theorem t421690_421691 : SumOk 7805609 128113 2793 577 192 (-78668) := Fast.checkedFast (by decide +kernel)
private theorem t421691_421692 : SumOk 7805609 128113 2793 769 192 36587 := Fast.checkedFast (by decide +kernel)
private theorem t421690_421692 : SumOk 7805609 128113 2793 577 384 (-42081) := join (v:=7805609) (i:=128113) (s:=2793) (a:=577) (n:=192) (m:=192) (z:=(-78668)) (w:=36587) t421690_421691 t421691_421692
private theorem t421692_421693 : SumOk 7805609 128113 2793 961 192 (-52215) := Fast.checkedFast (by decide +kernel)
private theorem t421693_421694 : SumOk 7805609 128113 2793 1153 192 23004 := Fast.checkedFast (by decide +kernel)
private theorem t421692_421694 : SumOk 7805609 128113 2793 961 384 (-29211) := join (v:=7805609) (i:=128113) (s:=2793) (a:=961) (n:=192) (m:=192) (z:=(-52215)) (w:=23004) t421692_421693 t421693_421694
private theorem t421690_421694 : SumOk 7805609 128113 2793 577 768 (-71292) := join (v:=7805609) (i:=128113) (s:=2793) (a:=577) (n:=384) (m:=384) (z:=(-42081)) (w:=(-29211)) t421690_421692 t421692_421694
private theorem t421687_421694 : SumOk 7805609 128113 2793 1 1344 8848 := join (v:=7805609) (i:=128113) (s:=2793) (a:=1) (n:=576) (m:=768) (z:=80140) (w:=(-71292)) t421687_421690 t421690_421694
private theorem t421694_421695 : SumOk 7805609 128113 2793 1345 192 (-897) := Fast.checkedFast (by decide +kernel)
private theorem t421695_421696 : SumOk 7805609 128113 2793 1537 192 (-13755) := Fast.checkedFast (by decide +kernel)
private theorem t421694_421696 : SumOk 7805609 128113 2793 1345 384 (-14652) := join (v:=7805609) (i:=128113) (s:=2793) (a:=1345) (n:=192) (m:=192) (z:=(-897)) (w:=(-13755)) t421694_421695 t421695_421696
private theorem t421696_421697 : SumOk 7805609 128113 2793 1729 192 2392 := Fast.checkedFast (by decide +kernel)
private theorem t421697_421698 : SumOk 7805609 128113 2793 1921 192 5379 := Fast.checkedFast (by decide +kernel)
private theorem t421696_421698 : SumOk 7805609 128113 2793 1729 384 7771 := join (v:=7805609) (i:=128113) (s:=2793) (a:=1729) (n:=192) (m:=192) (z:=2392) (w:=5379) t421696_421697 t421697_421698
private theorem t421694_421698 : SumOk 7805609 128113 2793 1345 768 (-6881) := join (v:=7805609) (i:=128113) (s:=2793) (a:=1345) (n:=384) (m:=384) (z:=(-14652)) (w:=7771) t421694_421696 t421696_421698
private theorem t421698_421699 : SumOk 7805609 128113 2793 2113 192 275 := Fast.checkedFast (by decide +kernel)
private theorem t421699_421700 : SumOk 7805609 128113 2793 2305 192 1105 := Fast.checkedFast (by decide +kernel)
private theorem t421698_421700 : SumOk 7805609 128113 2793 2113 384 1380 := join (v:=7805609) (i:=128113) (s:=2793) (a:=2113) (n:=192) (m:=192) (z:=275) (w:=1105) t421698_421699 t421699_421700
private theorem t421700_421701 : SumOk 7805609 128113 2793 2497 192 336 := Fast.checkedFast (by decide +kernel)
private theorem t421701_421702 : SumOk 7805609 128113 2793 2689 105 (-3682) := Fast.checkedFast (by decide +kernel)
private theorem t421700_421702 : SumOk 7805609 128113 2793 2497 297 (-3346) := join (v:=7805609) (i:=128113) (s:=2793) (a:=2497) (n:=192) (m:=105) (z:=336) (w:=(-3682)) t421700_421701 t421701_421702
private theorem t421698_421702 : SumOk 7805609 128113 2793 2113 681 (-1966) := join (v:=7805609) (i:=128113) (s:=2793) (a:=2113) (n:=384) (m:=297) (z:=1380) (w:=(-3346)) t421698_421700 t421700_421702
private theorem t421694_421702 : SumOk 7805609 128113 2793 1345 1449 (-8847) := join (v:=7805609) (i:=128113) (s:=2793) (a:=1345) (n:=768) (m:=681) (z:=(-6881)) (w:=(-1966)) t421694_421698 t421698_421702
private theorem t421687_421702 : SumOk 7805609 128113 2793 1 2793 1 := join (v:=7805609) (i:=128113) (s:=2793) (a:=1) (n:=1344) (m:=1449) (z:=8848) (w:=(-8847)) t421687_421694 t421694_421702
public theorem p4 : SumOk 7805609 128113 2793 1 2793 1 := t421687_421702
private theorem t421702_421703 : SumOk 7805243 128119 2793 1 192 (-107417) := Fast.checkedFast (by decide +kernel)
private theorem t421703_421704 : SumOk 7805243 128119 2793 193 192 113489 := Fast.checkedFast (by decide +kernel)
private theorem t421704_421705 : SumOk 7805243 128119 2793 385 192 74082 := Fast.checkedFast (by decide +kernel)
private theorem t421703_421705 : SumOk 7805243 128119 2793 193 384 187571 := join (v:=7805243) (i:=128119) (s:=2793) (a:=193) (n:=192) (m:=192) (z:=113489) (w:=74082) t421703_421704 t421704_421705
private theorem t421702_421705 : SumOk 7805243 128119 2793 1 576 80154 := join (v:=7805243) (i:=128119) (s:=2793) (a:=1) (n:=192) (m:=384) (z:=(-107417)) (w:=187571) t421702_421703 t421703_421705
private theorem t421705_421706 : SumOk 7805243 128119 2793 577 192 (-78658) := Fast.checkedFast (by decide +kernel)
private theorem t421706_421707 : SumOk 7805243 128119 2793 769 192 36573 := Fast.checkedFast (by decide +kernel)
private theorem t421705_421707 : SumOk 7805243 128119 2793 577 384 (-42085) := join (v:=7805243) (i:=128119) (s:=2793) (a:=577) (n:=192) (m:=192) (z:=(-78658)) (w:=36573) t421705_421706 t421706_421707
private theorem t421707_421708 : SumOk 7805243 128119 2793 961 192 (-52224) := Fast.checkedFast (by decide +kernel)
private theorem t421708_421709 : SumOk 7805243 128119 2793 1153 192 22999 := Fast.checkedFast (by decide +kernel)
private theorem t421707_421709 : SumOk 7805243 128119 2793 961 384 (-29225) := join (v:=7805243) (i:=128119) (s:=2793) (a:=961) (n:=192) (m:=192) (z:=(-52224)) (w:=22999) t421707_421708 t421708_421709
private theorem t421705_421709 : SumOk 7805243 128119 2793 577 768 (-71310) := join (v:=7805243) (i:=128119) (s:=2793) (a:=577) (n:=384) (m:=384) (z:=(-42085)) (w:=(-29225)) t421705_421707 t421707_421709
private theorem t421702_421709 : SumOk 7805243 128119 2793 1 1344 8844 := join (v:=7805243) (i:=128119) (s:=2793) (a:=1) (n:=576) (m:=768) (z:=80154) (w:=(-71310)) t421702_421705 t421705_421709
private theorem t421709_421710 : SumOk 7805243 128119 2793 1345 192 (-896) := Fast.checkedFast (by decide +kernel)
private theorem t421710_421711 : SumOk 7805243 128119 2793 1537 192 (-13748) := Fast.checkedFast (by decide +kernel)
private theorem t421709_421711 : SumOk 7805243 128119 2793 1345 384 (-14644) := join (v:=7805243) (i:=128119) (s:=2793) (a:=1345) (n:=192) (m:=192) (z:=(-896)) (w:=(-13748)) t421709_421710 t421710_421711
private theorem t421711_421712 : SumOk 7805243 128119 2793 1729 192 2394 := Fast.checkedFast (by decide +kernel)
private theorem t421712_421713 : SumOk 7805243 128119 2793 1921 192 5379 := Fast.checkedFast (by decide +kernel)
private theorem t421711_421713 : SumOk 7805243 128119 2793 1729 384 7773 := join (v:=7805243) (i:=128119) (s:=2793) (a:=1729) (n:=192) (m:=192) (z:=2394) (w:=5379) t421711_421712 t421712_421713
private theorem t421709_421713 : SumOk 7805243 128119 2793 1345 768 (-6871) := join (v:=7805243) (i:=128119) (s:=2793) (a:=1345) (n:=384) (m:=384) (z:=(-14644)) (w:=7773) t421709_421711 t421711_421713
private theorem t421713_421714 : SumOk 7805243 128119 2793 2113 192 271 := Fast.checkedFast (by decide +kernel)
private theorem t421714_421715 : SumOk 7805243 128119 2793 2305 192 1101 := Fast.checkedFast (by decide +kernel)
private theorem t421713_421715 : SumOk 7805243 128119 2793 2113 384 1372 := join (v:=7805243) (i:=128119) (s:=2793) (a:=2113) (n:=192) (m:=192) (z:=271) (w:=1101) t421713_421714 t421714_421715
private theorem t421715_421716 : SumOk 7805243 128119 2793 2497 192 339 := Fast.checkedFast (by decide +kernel)
private theorem t421716_421717 : SumOk 7805243 128119 2793 2689 105 (-3683) := Fast.checkedFast (by decide +kernel)
private theorem t421715_421717 : SumOk 7805243 128119 2793 2497 297 (-3344) := join (v:=7805243) (i:=128119) (s:=2793) (a:=2497) (n:=192) (m:=105) (z:=339) (w:=(-3683)) t421715_421716 t421716_421717
private theorem t421713_421717 : SumOk 7805243 128119 2793 2113 681 (-1972) := join (v:=7805243) (i:=128119) (s:=2793) (a:=2113) (n:=384) (m:=297) (z:=1372) (w:=(-3344)) t421713_421715 t421715_421717
private theorem t421709_421717 : SumOk 7805243 128119 2793 1345 1449 (-8843) := join (v:=7805243) (i:=128119) (s:=2793) (a:=1345) (n:=768) (m:=681) (z:=(-6871)) (w:=(-1972)) t421709_421713 t421713_421717
private theorem t421702_421717 : SumOk 7805243 128119 2793 1 2793 1 := join (v:=7805243) (i:=128119) (s:=2793) (a:=1) (n:=1344) (m:=1449) (z:=8844) (w:=(-8843)) t421702_421709 t421709_421717
public theorem p5 : SumOk 7805243 128119 2793 1 2793 1 := t421702_421717
private theorem t421717_421718 : SumOk 7803538 128147 2793 1 192 (-107351) := Fast.checkedFast (by decide +kernel)
private theorem t421718_421719 : SumOk 7803538 128147 2793 193 192 113431 := Fast.checkedFast (by decide +kernel)
private theorem t421719_421720 : SumOk 7803538 128147 2793 385 192 74075 := Fast.checkedFast (by decide +kernel)
private theorem t421718_421720 : SumOk 7803538 128147 2793 193 384 187506 := join (v:=7803538) (i:=128147) (s:=2793) (a:=193) (n:=192) (m:=192) (z:=113431) (w:=74075) t421718_421719 t421719_421720
private theorem t421717_421720 : SumOk 7803538 128147 2793 1 576 80155 := join (v:=7803538) (i:=128147) (s:=2793) (a:=1) (n:=192) (m:=384) (z:=(-107351)) (w:=187506) t421717_421718 t421718_421720
private theorem t421720_421721 : SumOk 7803538 128147 2793 577 192 (-78618) := Fast.checkedFast (by decide +kernel)
private theorem t421721_421722 : SumOk 7803538 128147 2793 769 192 36566 := Fast.checkedFast (by decide +kernel)
private theorem t421720_421722 : SumOk 7803538 128147 2793 577 384 (-42052) := join (v:=7803538) (i:=128147) (s:=2793) (a:=577) (n:=192) (m:=192) (z:=(-78618)) (w:=36566) t421720_421721 t421721_421722
private theorem t421722_421723 : SumOk 7803538 128147 2793 961 192 (-52209) := Fast.checkedFast (by decide +kernel)
private theorem t421723_421724 : SumOk 7803538 128147 2793 1153 192 22983 := Fast.checkedFast (by decide +kernel)
private theorem t421722_421724 : SumOk 7803538 128147 2793 961 384 (-29226) := join (v:=7803538) (i:=128147) (s:=2793) (a:=961) (n:=192) (m:=192) (z:=(-52209)) (w:=22983) t421722_421723 t421723_421724
private theorem t421720_421724 : SumOk 7803538 128147 2793 577 768 (-71278) := join (v:=7803538) (i:=128147) (s:=2793) (a:=577) (n:=384) (m:=384) (z:=(-42052)) (w:=(-29226)) t421720_421722 t421722_421724
private theorem t421717_421724 : SumOk 7803538 128147 2793 1 1344 8877 := join (v:=7803538) (i:=128147) (s:=2793) (a:=1) (n:=576) (m:=768) (z:=80155) (w:=(-71278)) t421717_421720 t421720_421724
private theorem t421724_421725 : SumOk 7803538 128147 2793 1345 192 (-907) := Fast.checkedFast (by decide +kernel)
private theorem t421725_421726 : SumOk 7803538 128147 2793 1537 192 (-13750) := Fast.checkedFast (by decide +kernel)
private theorem t421724_421726 : SumOk 7803538 128147 2793 1345 384 (-14657) := join (v:=7803538) (i:=128147) (s:=2793) (a:=1345) (n:=192) (m:=192) (z:=(-907)) (w:=(-13750)) t421724_421725 t421725_421726
private theorem t421726_421727 : SumOk 7803538 128147 2793 1729 192 2366 := Fast.checkedFast (by decide +kernel)
private theorem t421727_421728 : SumOk 7803538 128147 2793 1921 192 5374 := Fast.checkedFast (by decide +kernel)
private theorem t421726_421728 : SumOk 7803538 128147 2793 1729 384 7740 := join (v:=7803538) (i:=128147) (s:=2793) (a:=1729) (n:=192) (m:=192) (z:=2366) (w:=5374) t421726_421727 t421727_421728
private theorem t421724_421728 : SumOk 7803538 128147 2793 1345 768 (-6917) := join (v:=7803538) (i:=128147) (s:=2793) (a:=1345) (n:=384) (m:=384) (z:=(-14657)) (w:=7740) t421724_421726 t421726_421728
private theorem t421728_421729 : SumOk 7803538 128147 2793 2113 192 299 := Fast.checkedFast (by decide +kernel)
private theorem t421729_421730 : SumOk 7803538 128147 2793 2305 192 1104 := Fast.checkedFast (by decide +kernel)
private theorem t421728_421730 : SumOk 7803538 128147 2793 2113 384 1403 := join (v:=7803538) (i:=128147) (s:=2793) (a:=2113) (n:=192) (m:=192) (z:=299) (w:=1104) t421728_421729 t421729_421730
private theorem t421730_421731 : SumOk 7803538 128147 2793 2497 192 311 := Fast.checkedFast (by decide +kernel)
private theorem t421731_421732 : SumOk 7803538 128147 2793 2689 105 (-3673) := Fast.checkedFast (by decide +kernel)
private theorem t421730_421732 : SumOk 7803538 128147 2793 2497 297 (-3362) := join (v:=7803538) (i:=128147) (s:=2793) (a:=2497) (n:=192) (m:=105) (z:=311) (w:=(-3673)) t421730_421731 t421731_421732
private theorem t421728_421732 : SumOk 7803538 128147 2793 2113 681 (-1959) := join (v:=7803538) (i:=128147) (s:=2793) (a:=2113) (n:=384) (m:=297) (z:=1403) (w:=(-3362)) t421728_421730 t421730_421732
private theorem t421724_421732 : SumOk 7803538 128147 2793 1345 1449 (-8876) := join (v:=7803538) (i:=128147) (s:=2793) (a:=1345) (n:=768) (m:=681) (z:=(-6917)) (w:=(-1959)) t421724_421728 t421728_421732
private theorem t421717_421732 : SumOk 7803538 128147 2793 1 2793 1 := join (v:=7803538) (i:=128147) (s:=2793) (a:=1) (n:=1344) (m:=1449) (z:=8877) (w:=(-8876)) t421717_421724 t421724_421732
public theorem p6 : SumOk 7803538 128147 2793 1 2793 1 := t421717_421732
private theorem t421732_421733 : SumOk 7803172 128153 2793 1 192 (-107357) := Fast.checkedFast (by decide +kernel)
private theorem t421733_421734 : SumOk 7803172 128153 2793 193 192 113420 := Fast.checkedFast (by decide +kernel)
private theorem t421734_421735 : SumOk 7803172 128153 2793 385 192 74076 := Fast.checkedFast (by decide +kernel)
private theorem t421733_421735 : SumOk 7803172 128153 2793 193 384 187496 := join (v:=7803172) (i:=128153) (s:=2793) (a:=193) (n:=192) (m:=192) (z:=113420) (w:=74076) t421733_421734 t421734_421735
private theorem t421732_421735 : SumOk 7803172 128153 2793 1 576 80139 := join (v:=7803172) (i:=128153) (s:=2793) (a:=1) (n:=192) (m:=384) (z:=(-107357)) (w:=187496) t421732_421733 t421733_421735
private theorem t421735_421736 : SumOk 7803172 128153 2793 577 192 (-78610) := Fast.checkedFast (by decide +kernel)
private theorem t421736_421737 : SumOk 7803172 128153 2793 769 192 36564 := Fast.checkedFast (by decide +kernel)
private theorem t421735_421737 : SumOk 7803172 128153 2793 577 384 (-42046) := join (v:=7803172) (i:=128153) (s:=2793) (a:=577) (n:=192) (m:=192) (z:=(-78610)) (w:=36564) t421735_421736 t421736_421737
private theorem t421737_421738 : SumOk 7803172 128153 2793 961 192 (-52203) := Fast.checkedFast (by decide +kernel)
private theorem t421738_421739 : SumOk 7803172 128153 2793 1153 192 22983 := Fast.checkedFast (by decide +kernel)
private theorem t421737_421739 : SumOk 7803172 128153 2793 961 384 (-29220) := join (v:=7803172) (i:=128153) (s:=2793) (a:=961) (n:=192) (m:=192) (z:=(-52203)) (w:=22983) t421737_421738 t421738_421739
private theorem t421735_421739 : SumOk 7803172 128153 2793 577 768 (-71266) := join (v:=7803172) (i:=128153) (s:=2793) (a:=577) (n:=384) (m:=384) (z:=(-42046)) (w:=(-29220)) t421735_421737 t421737_421739
private theorem t421732_421739 : SumOk 7803172 128153 2793 1 1344 8873 := join (v:=7803172) (i:=128153) (s:=2793) (a:=1) (n:=576) (m:=768) (z:=80139) (w:=(-71266)) t421732_421735 t421735_421739
private theorem t421739_421740 : SumOk 7803172 128153 2793 1345 192 (-909) := Fast.checkedFast (by decide +kernel)
private theorem t421740_421741 : SumOk 7803172 128153 2793 1537 192 (-13745) := Fast.checkedFast (by decide +kernel)
private theorem t421739_421741 : SumOk 7803172 128153 2793 1345 384 (-14654) := join (v:=7803172) (i:=128153) (s:=2793) (a:=1345) (n:=192) (m:=192) (z:=(-909)) (w:=(-13745)) t421739_421740 t421740_421741
private theorem t421741_421742 : SumOk 7803172 128153 2793 1729 192 2372 := Fast.checkedFast (by decide +kernel)
private theorem t421742_421743 : SumOk 7803172 128153 2793 1921 192 5370 := Fast.checkedFast (by decide +kernel)
private theorem t421741_421743 : SumOk 7803172 128153 2793 1729 384 7742 := join (v:=7803172) (i:=128153) (s:=2793) (a:=1729) (n:=192) (m:=192) (z:=2372) (w:=5370) t421741_421742 t421742_421743
private theorem t421739_421743 : SumOk 7803172 128153 2793 1345 768 (-6912) := join (v:=7803172) (i:=128153) (s:=2793) (a:=1345) (n:=384) (m:=384) (z:=(-14654)) (w:=7742) t421739_421741 t421741_421743
private theorem t421743_421744 : SumOk 7803172 128153 2793 2113 192 294 := Fast.checkedFast (by decide +kernel)
private theorem t421744_421745 : SumOk 7803172 128153 2793 2305 192 1100 := Fast.checkedFast (by decide +kernel)
private theorem t421743_421745 : SumOk 7803172 128153 2793 2113 384 1394 := join (v:=7803172) (i:=128153) (s:=2793) (a:=2113) (n:=192) (m:=192) (z:=294) (w:=1100) t421743_421744 t421744_421745
private theorem t421745_421746 : SumOk 7803172 128153 2793 2497 192 316 := Fast.checkedFast (by decide +kernel)
private theorem t421746_421747 : SumOk 7803172 128153 2793 2689 105 (-3670) := Fast.checkedFast (by decide +kernel)
private theorem t421745_421747 : SumOk 7803172 128153 2793 2497 297 (-3354) := join (v:=7803172) (i:=128153) (s:=2793) (a:=2497) (n:=192) (m:=105) (z:=316) (w:=(-3670)) t421745_421746 t421746_421747
private theorem t421743_421747 : SumOk 7803172 128153 2793 2113 681 (-1960) := join (v:=7803172) (i:=128153) (s:=2793) (a:=2113) (n:=384) (m:=297) (z:=1394) (w:=(-3354)) t421743_421745 t421745_421747
private theorem t421739_421747 : SumOk 7803172 128153 2793 1345 1449 (-8872) := join (v:=7803172) (i:=128153) (s:=2793) (a:=1345) (n:=768) (m:=681) (z:=(-6912)) (w:=(-1960)) t421739_421743 t421743_421747
private theorem t421732_421747 : SumOk 7803172 128153 2793 1 2793 1 := join (v:=7803172) (i:=128153) (s:=2793) (a:=1) (n:=1344) (m:=1449) (z:=8873) (w:=(-8872)) t421732_421739 t421739_421747
public theorem p7 : SumOk 7803172 128153 2793 1 2793 1 := t421732_421747
private theorem t421747_421748 : SumOk 7802807 128159 2793 1 192 (-107349) := Fast.checkedFast (by decide +kernel)
private theorem t421748_421749 : SumOk 7802807 128159 2793 193 192 113386 := Fast.checkedFast (by decide +kernel)
private theorem t421749_421750 : SumOk 7802807 128159 2793 385 192 74063 := Fast.checkedFast (by decide +kernel)
private theorem t421748_421750 : SumOk 7802807 128159 2793 193 384 187449 := join (v:=7802807) (i:=128159) (s:=2793) (a:=193) (n:=192) (m:=192) (z:=113386) (w:=74063) t421748_421749 t421749_421750
private theorem t421747_421750 : SumOk 7802807 128159 2793 1 576 80100 := join (v:=7802807) (i:=128159) (s:=2793) (a:=1) (n:=192) (m:=384) (z:=(-107349)) (w:=187449) t421747_421748 t421748_421750
private theorem t421750_421751 : SumOk 7802807 128159 2793 577 192 (-78598) := Fast.checkedFast (by decide +kernel)
private theorem t421751_421752 : SumOk 7802807 128159 2793 769 192 36567 := Fast.checkedFast (by decide +kernel)
private theorem t421750_421752 : SumOk 7802807 128159 2793 577 384 (-42031) := join (v:=7802807) (i:=128159) (s:=2793) (a:=577) (n:=192) (m:=192) (z:=(-78598)) (w:=36567) t421750_421751 t421751_421752
private theorem t421752_421753 : SumOk 7802807 128159 2793 961 192 (-52192) := Fast.checkedFast (by decide +kernel)
private theorem t421753_421754 : SumOk 7802807 128159 2793 1153 192 22987 := Fast.checkedFast (by decide +kernel)
private theorem t421752_421754 : SumOk 7802807 128159 2793 961 384 (-29205) := join (v:=7802807) (i:=128159) (s:=2793) (a:=961) (n:=192) (m:=192) (z:=(-52192)) (w:=22987) t421752_421753 t421753_421754
private theorem t421750_421754 : SumOk 7802807 128159 2793 577 768 (-71236) := join (v:=7802807) (i:=128159) (s:=2793) (a:=577) (n:=384) (m:=384) (z:=(-42031)) (w:=(-29205)) t421750_421752 t421752_421754
private theorem t421747_421754 : SumOk 7802807 128159 2793 1 1344 8864 := join (v:=7802807) (i:=128159) (s:=2793) (a:=1) (n:=576) (m:=768) (z:=80100) (w:=(-71236)) t421747_421750 t421750_421754
private theorem t421754_421755 : SumOk 7802807 128159 2793 1345 192 (-914) := Fast.checkedFast (by decide +kernel)
private theorem t421755_421756 : SumOk 7802807 128159 2793 1537 192 (-13731) := Fast.checkedFast (by decide +kernel)
private theorem t421754_421756 : SumOk 7802807 128159 2793 1345 384 (-14645) := join (v:=7802807) (i:=128159) (s:=2793) (a:=1345) (n:=192) (m:=192) (z:=(-914)) (w:=(-13731)) t421754_421755 t421755_421756
private theorem t421756_421757 : SumOk 7802807 128159 2793 1729 192 2372 := Fast.checkedFast (by decide +kernel)
private theorem t421757_421758 : SumOk 7802807 128159 2793 1921 192 5362 := Fast.checkedFast (by decide +kernel)
private theorem t421756_421758 : SumOk 7802807 128159 2793 1729 384 7734 := join (v:=7802807) (i:=128159) (s:=2793) (a:=1729) (n:=192) (m:=192) (z:=2372) (w:=5362) t421756_421757 t421757_421758
private theorem t421754_421758 : SumOk 7802807 128159 2793 1345 768 (-6911) := join (v:=7802807) (i:=128159) (s:=2793) (a:=1345) (n:=384) (m:=384) (z:=(-14645)) (w:=7734) t421754_421756 t421756_421758
private theorem t421758_421759 : SumOk 7802807 128159 2793 2113 192 298 := Fast.checkedFast (by decide +kernel)
private theorem t421759_421760 : SumOk 7802807 128159 2793 2305 192 1098 := Fast.checkedFast (by decide +kernel)
private theorem t421758_421760 : SumOk 7802807 128159 2793 2113 384 1396 := join (v:=7802807) (i:=128159) (s:=2793) (a:=2113) (n:=192) (m:=192) (z:=298) (w:=1098) t421758_421759 t421759_421760
private theorem t421760_421761 : SumOk 7802807 128159 2793 2497 192 316 := Fast.checkedFast (by decide +kernel)
private theorem t421761_421762 : SumOk 7802807 128159 2793 2689 105 (-3664) := Fast.checkedFast (by decide +kernel)
private theorem t421760_421762 : SumOk 7802807 128159 2793 2497 297 (-3348) := join (v:=7802807) (i:=128159) (s:=2793) (a:=2497) (n:=192) (m:=105) (z:=316) (w:=(-3664)) t421760_421761 t421761_421762
private theorem t421758_421762 : SumOk 7802807 128159 2793 2113 681 (-1952) := join (v:=7802807) (i:=128159) (s:=2793) (a:=2113) (n:=384) (m:=297) (z:=1396) (w:=(-3348)) t421758_421760 t421760_421762
private theorem t421754_421762 : SumOk 7802807 128159 2793 1345 1449 (-8863) := join (v:=7802807) (i:=128159) (s:=2793) (a:=1345) (n:=768) (m:=681) (z:=(-6911)) (w:=(-1952)) t421754_421758 t421758_421762
private theorem t421747_421762 : SumOk 7802807 128159 2793 1 2793 1 := join (v:=7802807) (i:=128159) (s:=2793) (a:=1) (n:=1344) (m:=1449) (z:=8864) (w:=(-8863)) t421747_421754 t421754_421762
public theorem p8 : SumOk 7802807 128159 2793 1 2793 1 := t421747_421762
private theorem t421762_421763 : SumOk 7801955 128173 2793 1 192 (-107317) := Fast.checkedFast (by decide +kernel)
private theorem t421763_421764 : SumOk 7801955 128173 2793 193 192 113373 := Fast.checkedFast (by decide +kernel)
private theorem t421764_421765 : SumOk 7801955 128173 2793 385 192 74044 := Fast.checkedFast (by decide +kernel)
private theorem t421763_421765 : SumOk 7801955 128173 2793 193 384 187417 := join (v:=7801955) (i:=128173) (s:=2793) (a:=193) (n:=192) (m:=192) (z:=113373) (w:=74044) t421763_421764 t421764_421765
private theorem t421762_421765 : SumOk 7801955 128173 2793 1 576 80100 := join (v:=7801955) (i:=128173) (s:=2793) (a:=1) (n:=192) (m:=384) (z:=(-107317)) (w:=187417) t421762_421763 t421763_421765
private theorem t421765_421766 : SumOk 7801955 128173 2793 577 192 (-78614) := Fast.checkedFast (by decide +kernel)
private theorem t421766_421767 : SumOk 7801955 128173 2793 769 192 36547 := Fast.checkedFast (by decide +kernel)
private theorem t421765_421767 : SumOk 7801955 128173 2793 577 384 (-42067) := join (v:=7801955) (i:=128173) (s:=2793) (a:=577) (n:=192) (m:=192) (z:=(-78614)) (w:=36547) t421765_421766 t421766_421767
private theorem t421767_421768 : SumOk 7801955 128173 2793 961 192 (-52192) := Fast.checkedFast (by decide +kernel)
private theorem t421768_421769 : SumOk 7801955 128173 2793 1153 192 22984 := Fast.checkedFast (by decide +kernel)
private theorem t421767_421769 : SumOk 7801955 128173 2793 961 384 (-29208) := join (v:=7801955) (i:=128173) (s:=2793) (a:=961) (n:=192) (m:=192) (z:=(-52192)) (w:=22984) t421767_421768 t421768_421769
private theorem t421765_421769 : SumOk 7801955 128173 2793 577 768 (-71275) := join (v:=7801955) (i:=128173) (s:=2793) (a:=577) (n:=384) (m:=384) (z:=(-42067)) (w:=(-29208)) t421765_421767 t421767_421769
private theorem t421762_421769 : SumOk 7801955 128173 2793 1 1344 8825 := join (v:=7801955) (i:=128173) (s:=2793) (a:=1) (n:=576) (m:=768) (z:=80100) (w:=(-71275)) t421762_421765 t421765_421769
private theorem t421769_421770 : SumOk 7801955 128173 2793 1345 192 (-898) := Fast.checkedFast (by decide +kernel)
private theorem t421770_421771 : SumOk 7801955 128173 2793 1537 192 (-13733) := Fast.checkedFast (by decide +kernel)
private theorem t421769_421771 : SumOk 7801955 128173 2793 1345 384 (-14631) := join (v:=7801955) (i:=128173) (s:=2793) (a:=1345) (n:=192) (m:=192) (z:=(-898)) (w:=(-13733)) t421769_421770 t421770_421771
private theorem t421771_421772 : SumOk 7801955 128173 2793 1729 192 2382 := Fast.checkedFast (by decide +kernel)
private theorem t421772_421773 : SumOk 7801955 128173 2793 1921 192 5372 := Fast.checkedFast (by decide +kernel)
private theorem t421771_421773 : SumOk 7801955 128173 2793 1729 384 7754 := join (v:=7801955) (i:=128173) (s:=2793) (a:=1729) (n:=192) (m:=192) (z:=2382) (w:=5372) t421771_421772 t421772_421773
private theorem t421769_421773 : SumOk 7801955 128173 2793 1345 768 (-6877) := join (v:=7801955) (i:=128173) (s:=2793) (a:=1345) (n:=384) (m:=384) (z:=(-14631)) (w:=7754) t421769_421771 t421771_421773
private theorem t421773_421774 : SumOk 7801955 128173 2793 2113 192 306 := Fast.checkedFast (by decide +kernel)
private theorem t421774_421775 : SumOk 7801955 128173 2793 2305 192 1098 := Fast.checkedFast (by decide +kernel)
private theorem t421773_421775 : SumOk 7801955 128173 2793 2113 384 1404 := join (v:=7801955) (i:=128173) (s:=2793) (a:=2113) (n:=192) (m:=192) (z:=306) (w:=1098) t421773_421774 t421774_421775
private theorem t421775_421776 : SumOk 7801955 128173 2793 2497 192 307 := Fast.checkedFast (by decide +kernel)
private theorem t421776_421777 : SumOk 7801955 128173 2793 2689 105 (-3658) := Fast.checkedFast (by decide +kernel)
private theorem t421775_421777 : SumOk 7801955 128173 2793 2497 297 (-3351) := join (v:=7801955) (i:=128173) (s:=2793) (a:=2497) (n:=192) (m:=105) (z:=307) (w:=(-3658)) t421775_421776 t421776_421777
private theorem t421773_421777 : SumOk 7801955 128173 2793 2113 681 (-1947) := join (v:=7801955) (i:=128173) (s:=2793) (a:=2113) (n:=384) (m:=297) (z:=1404) (w:=(-3351)) t421773_421775 t421775_421777
private theorem t421769_421777 : SumOk 7801955 128173 2793 1345 1449 (-8824) := join (v:=7801955) (i:=128173) (s:=2793) (a:=1345) (n:=768) (m:=681) (z:=(-6877)) (w:=(-1947)) t421769_421773 t421773_421777
private theorem t421762_421777 : SumOk 7801955 128173 2793 1 2793 1 := join (v:=7801955) (i:=128173) (s:=2793) (a:=1) (n:=1344) (m:=1449) (z:=8825) (w:=(-8824)) t421762_421769 t421769_421777
public theorem p9 : SumOk 7801955 128173 2793 1 2793 1 := t421762_421777
private theorem t421777_421778 : SumOk 7800981 128189 2793 1 192 (-107271) := Fast.checkedFast (by decide +kernel)
private theorem t421778_421779 : SumOk 7800981 128189 2793 193 192 113366 := Fast.checkedFast (by decide +kernel)
private theorem t421779_421780 : SumOk 7800981 128189 2793 385 192 74024 := Fast.checkedFast (by decide +kernel)
private theorem t421778_421780 : SumOk 7800981 128189 2793 193 384 187390 := join (v:=7800981) (i:=128189) (s:=2793) (a:=193) (n:=192) (m:=192) (z:=113366) (w:=74024) t421778_421779 t421779_421780
private theorem t421777_421780 : SumOk 7800981 128189 2793 1 576 80119 := join (v:=7800981) (i:=128189) (s:=2793) (a:=1) (n:=192) (m:=384) (z:=(-107271)) (w:=187390) t421777_421778 t421778_421780
private theorem t421780_421781 : SumOk 7800981 128189 2793 577 192 (-78617) := Fast.checkedFast (by decide +kernel)
private theorem t421781_421782 : SumOk 7800981 128189 2793 769 192 36550 := Fast.checkedFast (by decide +kernel)
private theorem t421780_421782 : SumOk 7800981 128189 2793 577 384 (-42067) := join (v:=7800981) (i:=128189) (s:=2793) (a:=577) (n:=192) (m:=192) (z:=(-78617)) (w:=36550) t421780_421781 t421781_421782
private theorem t421782_421783 : SumOk 7800981 128189 2793 961 192 (-52186) := Fast.checkedFast (by decide +kernel)
private theorem t421783_421784 : SumOk 7800981 128189 2793 1153 192 22992 := Fast.checkedFast (by decide +kernel)
private theorem t421782_421784 : SumOk 7800981 128189 2793 961 384 (-29194) := join (v:=7800981) (i:=128189) (s:=2793) (a:=961) (n:=192) (m:=192) (z:=(-52186)) (w:=22992) t421782_421783 t421783_421784
private theorem t421780_421784 : SumOk 7800981 128189 2793 577 768 (-71261) := join (v:=7800981) (i:=128189) (s:=2793) (a:=577) (n:=384) (m:=384) (z:=(-42067)) (w:=(-29194)) t421780_421782 t421782_421784
private theorem t421777_421784 : SumOk 7800981 128189 2793 1 1344 8858 := join (v:=7800981) (i:=128189) (s:=2793) (a:=1) (n:=576) (m:=768) (z:=80119) (w:=(-71261)) t421777_421780 t421780_421784
private theorem t421784_421785 : SumOk 7800981 128189 2793 1345 192 (-897) := Fast.checkedFast (by decide +kernel)
private theorem t421785_421786 : SumOk 7800981 128189 2793 1537 192 (-13735) := Fast.checkedFast (by decide +kernel)
private theorem t421784_421786 : SumOk 7800981 128189 2793 1345 384 (-14632) := join (v:=7800981) (i:=128189) (s:=2793) (a:=1345) (n:=192) (m:=192) (z:=(-897)) (w:=(-13735)) t421784_421785 t421785_421786
private theorem t421786_421787 : SumOk 7800981 128189 2793 1729 192 2376 := Fast.checkedFast (by decide +kernel)
private theorem t421787_421788 : SumOk 7800981 128189 2793 1921 192 5366 := Fast.checkedFast (by decide +kernel)
private theorem t421786_421788 : SumOk 7800981 128189 2793 1729 384 7742 := join (v:=7800981) (i:=128189) (s:=2793) (a:=1729) (n:=192) (m:=192) (z:=2376) (w:=5366) t421786_421787 t421787_421788
private theorem t421784_421788 : SumOk 7800981 128189 2793 1345 768 (-6890) := join (v:=7800981) (i:=128189) (s:=2793) (a:=1345) (n:=384) (m:=384) (z:=(-14632)) (w:=7742) t421784_421786 t421786_421788
private theorem t421788_421789 : SumOk 7800981 128189 2793 2113 192 305 := Fast.checkedFast (by decide +kernel)
private theorem t421789_421790 : SumOk 7800981 128189 2793 2305 192 1096 := Fast.checkedFast (by decide +kernel)
private theorem t421788_421790 : SumOk 7800981 128189 2793 2113 384 1401 := join (v:=7800981) (i:=128189) (s:=2793) (a:=2113) (n:=192) (m:=192) (z:=305) (w:=1096) t421788_421789 t421789_421790
private theorem t421790_421791 : SumOk 7800981 128189 2793 2497 192 294 := Fast.checkedFast (by decide +kernel)
private theorem t421791_421792 : SumOk 7800981 128189 2793 2689 105 (-3662) := Fast.checkedFast (by decide +kernel)
private theorem t421790_421792 : SumOk 7800981 128189 2793 2497 297 (-3368) := join (v:=7800981) (i:=128189) (s:=2793) (a:=2497) (n:=192) (m:=105) (z:=294) (w:=(-3662)) t421790_421791 t421791_421792
private theorem t421788_421792 : SumOk 7800981 128189 2793 2113 681 (-1967) := join (v:=7800981) (i:=128189) (s:=2793) (a:=2113) (n:=384) (m:=297) (z:=1401) (w:=(-3368)) t421788_421790 t421790_421792
private theorem t421784_421792 : SumOk 7800981 128189 2793 1345 1449 (-8857) := join (v:=7800981) (i:=128189) (s:=2793) (a:=1345) (n:=768) (m:=681) (z:=(-6890)) (w:=(-1967)) t421784_421788 t421788_421792
private theorem t421777_421792 : SumOk 7800981 128189 2793 1 2793 1 := join (v:=7800981) (i:=128189) (s:=2793) (a:=1) (n:=1344) (m:=1449) (z:=8858) (w:=(-8857)) t421777_421784 t421784_421792
public theorem p10 : SumOk 7800981 128189 2793 1 2793 1 := t421777_421792
private theorem t421792_421793 : SumOk 7800251 128201 2792 1 192 (-107262) := Fast.checkedFast (by decide +kernel)
private theorem t421793_421794 : SumOk 7800251 128201 2792 193 192 113337 := Fast.checkedFast (by decide +kernel)
private theorem t421794_421795 : SumOk 7800251 128201 2792 385 192 74029 := Fast.checkedFast (by decide +kernel)
private theorem t421793_421795 : SumOk 7800251 128201 2792 193 384 187366 := join (v:=7800251) (i:=128201) (s:=2792) (a:=193) (n:=192) (m:=192) (z:=113337) (w:=74029) t421793_421794 t421794_421795
private theorem t421792_421795 : SumOk 7800251 128201 2792 1 576 80104 := join (v:=7800251) (i:=128201) (s:=2792) (a:=1) (n:=192) (m:=384) (z:=(-107262)) (w:=187366) t421792_421793 t421793_421795
private theorem t421795_421796 : SumOk 7800251 128201 2792 577 192 (-78616) := Fast.checkedFast (by decide +kernel)
private theorem t421796_421797 : SumOk 7800251 128201 2792 769 192 36561 := Fast.checkedFast (by decide +kernel)
private theorem t421795_421797 : SumOk 7800251 128201 2792 577 384 (-42055) := join (v:=7800251) (i:=128201) (s:=2792) (a:=577) (n:=192) (m:=192) (z:=(-78616)) (w:=36561) t421795_421796 t421796_421797
private theorem t421797_421798 : SumOk 7800251 128201 2792 961 192 (-52187) := Fast.checkedFast (by decide +kernel)
private theorem t421798_421799 : SumOk 7800251 128201 2792 1153 192 22998 := Fast.checkedFast (by decide +kernel)
private theorem t421797_421799 : SumOk 7800251 128201 2792 961 384 (-29189) := join (v:=7800251) (i:=128201) (s:=2792) (a:=961) (n:=192) (m:=192) (z:=(-52187)) (w:=22998) t421797_421798 t421798_421799
private theorem t421795_421799 : SumOk 7800251 128201 2792 577 768 (-71244) := join (v:=7800251) (i:=128201) (s:=2792) (a:=577) (n:=384) (m:=384) (z:=(-42055)) (w:=(-29189)) t421795_421797 t421797_421799
private theorem t421792_421799 : SumOk 7800251 128201 2792 1 1344 8860 := join (v:=7800251) (i:=128201) (s:=2792) (a:=1) (n:=576) (m:=768) (z:=80104) (w:=(-71244)) t421792_421795 t421795_421799
private theorem t421799_421800 : SumOk 7800251 128201 2792 1345 192 (-901) := Fast.checkedFast (by decide +kernel)
private theorem t421800_421801 : SumOk 7800251 128201 2792 1537 192 (-13743) := Fast.checkedFast (by decide +kernel)
private theorem t421799_421801 : SumOk 7800251 128201 2792 1345 384 (-14644) := join (v:=7800251) (i:=128201) (s:=2792) (a:=1345) (n:=192) (m:=192) (z:=(-901)) (w:=(-13743)) t421799_421800 t421800_421801
private theorem t421801_421802 : SumOk 7800251 128201 2792 1729 192 2367 := Fast.checkedFast (by decide +kernel)
private theorem t421802_421803 : SumOk 7800251 128201 2792 1921 192 5368 := Fast.checkedFast (by decide +kernel)
private theorem t421801_421803 : SumOk 7800251 128201 2792 1729 384 7735 := join (v:=7800251) (i:=128201) (s:=2792) (a:=1729) (n:=192) (m:=192) (z:=2367) (w:=5368) t421801_421802 t421802_421803
private theorem t421799_421803 : SumOk 7800251 128201 2792 1345 768 (-6909) := join (v:=7800251) (i:=128201) (s:=2792) (a:=1345) (n:=384) (m:=384) (z:=(-14644)) (w:=7735) t421799_421801 t421801_421803
private theorem t421803_421804 : SumOk 7800251 128201 2792 2113 192 322 := Fast.checkedFast (by decide +kernel)
private theorem t421804_421805 : SumOk 7800251 128201 2792 2305 192 1087 := Fast.checkedFast (by decide +kernel)
private theorem t421803_421805 : SumOk 7800251 128201 2792 2113 384 1409 := join (v:=7800251) (i:=128201) (s:=2792) (a:=2113) (n:=192) (m:=192) (z:=322) (w:=1087) t421803_421804 t421804_421805
private theorem t421805_421806 : SumOk 7800251 128201 2792 2497 192 293 := Fast.checkedFast (by decide +kernel)
private theorem t421806_421807 : SumOk 7800251 128201 2792 2689 104 (-3652) := Fast.checkedFast (by decide +kernel)
private theorem t421805_421807 : SumOk 7800251 128201 2792 2497 296 (-3359) := join (v:=7800251) (i:=128201) (s:=2792) (a:=2497) (n:=192) (m:=104) (z:=293) (w:=(-3652)) t421805_421806 t421806_421807
private theorem t421803_421807 : SumOk 7800251 128201 2792 2113 680 (-1950) := join (v:=7800251) (i:=128201) (s:=2792) (a:=2113) (n:=384) (m:=296) (z:=1409) (w:=(-3359)) t421803_421805 t421805_421807
private theorem t421799_421807 : SumOk 7800251 128201 2792 1345 1448 (-8859) := join (v:=7800251) (i:=128201) (s:=2792) (a:=1345) (n:=768) (m:=680) (z:=(-6909)) (w:=(-1950)) t421799_421803 t421803_421807
private theorem t421792_421807 : SumOk 7800251 128201 2792 1 2792 1 := join (v:=7800251) (i:=128201) (s:=2792) (a:=1) (n:=1344) (m:=1448) (z:=8860) (w:=(-8859)) t421792_421799 t421799_421807
public theorem p11 : SumOk 7800251 128201 2792 1 2792 1 := t421792_421807
private theorem t421807_421808 : SumOk 7800129 128203 2792 1 192 (-107253) := Fast.checkedFast (by decide +kernel)
private theorem t421808_421809 : SumOk 7800129 128203 2792 193 192 113332 := Fast.checkedFast (by decide +kernel)
private theorem t421809_421810 : SumOk 7800129 128203 2792 385 192 74025 := Fast.checkedFast (by decide +kernel)
private theorem t421808_421810 : SumOk 7800129 128203 2792 193 384 187357 := join (v:=7800129) (i:=128203) (s:=2792) (a:=193) (n:=192) (m:=192) (z:=113332) (w:=74025) t421808_421809 t421809_421810
private theorem t421807_421810 : SumOk 7800129 128203 2792 1 576 80104 := join (v:=7800129) (i:=128203) (s:=2792) (a:=1) (n:=192) (m:=384) (z:=(-107253)) (w:=187357) t421807_421808 t421808_421810
private theorem t421810_421811 : SumOk 7800129 128203 2792 577 192 (-78621) := Fast.checkedFast (by decide +kernel)
private theorem t421811_421812 : SumOk 7800129 128203 2792 769 192 36558 := Fast.checkedFast (by decide +kernel)
private theorem t421810_421812 : SumOk 7800129 128203 2792 577 384 (-42063) := join (v:=7800129) (i:=128203) (s:=2792) (a:=577) (n:=192) (m:=192) (z:=(-78621)) (w:=36558) t421810_421811 t421811_421812
private theorem t421812_421813 : SumOk 7800129 128203 2792 961 192 (-52185) := Fast.checkedFast (by decide +kernel)
private theorem t421813_421814 : SumOk 7800129 128203 2792 1153 192 22998 := Fast.checkedFast (by decide +kernel)
private theorem t421812_421814 : SumOk 7800129 128203 2792 961 384 (-29187) := join (v:=7800129) (i:=128203) (s:=2792) (a:=961) (n:=192) (m:=192) (z:=(-52185)) (w:=22998) t421812_421813 t421813_421814
private theorem t421810_421814 : SumOk 7800129 128203 2792 577 768 (-71250) := join (v:=7800129) (i:=128203) (s:=2792) (a:=577) (n:=384) (m:=384) (z:=(-42063)) (w:=(-29187)) t421810_421812 t421812_421814
private theorem t421807_421814 : SumOk 7800129 128203 2792 1 1344 8854 := join (v:=7800129) (i:=128203) (s:=2792) (a:=1) (n:=576) (m:=768) (z:=80104) (w:=(-71250)) t421807_421810 t421810_421814
private theorem t421814_421815 : SumOk 7800129 128203 2792 1345 192 (-897) := Fast.checkedFast (by decide +kernel)
private theorem t421815_421816 : SumOk 7800129 128203 2792 1537 192 (-13746) := Fast.checkedFast (by decide +kernel)
private theorem t421814_421816 : SumOk 7800129 128203 2792 1345 384 (-14643) := join (v:=7800129) (i:=128203) (s:=2792) (a:=1345) (n:=192) (m:=192) (z:=(-897)) (w:=(-13746)) t421814_421815 t421815_421816
private theorem t421816_421817 : SumOk 7800129 128203 2792 1729 192 2364 := Fast.checkedFast (by decide +kernel)
private theorem t421817_421818 : SumOk 7800129 128203 2792 1921 192 5372 := Fast.checkedFast (by decide +kernel)
private theorem t421816_421818 : SumOk 7800129 128203 2792 1729 384 7736 := join (v:=7800129) (i:=128203) (s:=2792) (a:=1729) (n:=192) (m:=192) (z:=2364) (w:=5372) t421816_421817 t421817_421818
private theorem t421814_421818 : SumOk 7800129 128203 2792 1345 768 (-6907) := join (v:=7800129) (i:=128203) (s:=2792) (a:=1345) (n:=384) (m:=384) (z:=(-14643)) (w:=7736) t421814_421816 t421816_421818
private theorem t421818_421819 : SumOk 7800129 128203 2792 2113 192 325 := Fast.checkedFast (by decide +kernel)
private theorem t421819_421820 : SumOk 7800129 128203 2792 2305 192 1090 := Fast.checkedFast (by decide +kernel)
private theorem t421818_421820 : SumOk 7800129 128203 2792 2113 384 1415 := join (v:=7800129) (i:=128203) (s:=2792) (a:=2113) (n:=192) (m:=192) (z:=325) (w:=1090) t421818_421819 t421819_421820
private theorem t421820_421821 : SumOk 7800129 128203 2792 2497 192 290 := Fast.checkedFast (by decide +kernel)
private theorem t421821_421822 : SumOk 7800129 128203 2792 2689 104 (-3651) := Fast.checkedFast (by decide +kernel)
private theorem t421820_421822 : SumOk 7800129 128203 2792 2497 296 (-3361) := join (v:=7800129) (i:=128203) (s:=2792) (a:=2497) (n:=192) (m:=104) (z:=290) (w:=(-3651)) t421820_421821 t421821_421822
private theorem t421818_421822 : SumOk 7800129 128203 2792 2113 680 (-1946) := join (v:=7800129) (i:=128203) (s:=2792) (a:=2113) (n:=384) (m:=296) (z:=1415) (w:=(-3361)) t421818_421820 t421820_421822
private theorem t421814_421822 : SumOk 7800129 128203 2792 1345 1448 (-8853) := join (v:=7800129) (i:=128203) (s:=2792) (a:=1345) (n:=768) (m:=680) (z:=(-6907)) (w:=(-1946)) t421814_421818 t421818_421822
private theorem t421807_421822 : SumOk 7800129 128203 2792 1 2792 1 := join (v:=7800129) (i:=128203) (s:=2792) (a:=1) (n:=1344) (m:=1448) (z:=8854) (w:=(-8853)) t421807_421814 t421814_421822
public theorem p12 : SumOk 7800129 128203 2792 1 2792 1 := t421807_421822
private theorem t421822_421823 : SumOk 7799521 128213 2792 1 192 (-107248) := Fast.checkedFast (by decide +kernel)
private theorem t421823_421824 : SumOk 7799521 128213 2792 193 192 113314 := Fast.checkedFast (by decide +kernel)
private theorem t421824_421825 : SumOk 7799521 128213 2792 385 192 74025 := Fast.checkedFast (by decide +kernel)
private theorem t421823_421825 : SumOk 7799521 128213 2792 193 384 187339 := join (v:=7799521) (i:=128213) (s:=2792) (a:=193) (n:=192) (m:=192) (z:=113314) (w:=74025) t421823_421824 t421824_421825
private theorem t421822_421825 : SumOk 7799521 128213 2792 1 576 80091 := join (v:=7799521) (i:=128213) (s:=2792) (a:=1) (n:=192) (m:=384) (z:=(-107248)) (w:=187339) t421822_421823 t421823_421825
private theorem t421825_421826 : SumOk 7799521 128213 2792 577 192 (-78605) := Fast.checkedFast (by decide +kernel)
private theorem t421826_421827 : SumOk 7799521 128213 2792 769 192 36564 := Fast.checkedFast (by decide +kernel)
private theorem t421825_421827 : SumOk 7799521 128213 2792 577 384 (-42041) := join (v:=7799521) (i:=128213) (s:=2792) (a:=577) (n:=192) (m:=192) (z:=(-78605)) (w:=36564) t421825_421826 t421826_421827
private theorem t421827_421828 : SumOk 7799521 128213 2792 961 192 (-52185) := Fast.checkedFast (by decide +kernel)
private theorem t421828_421829 : SumOk 7799521 128213 2792 1153 192 22992 := Fast.checkedFast (by decide +kernel)
private theorem t421827_421829 : SumOk 7799521 128213 2792 961 384 (-29193) := join (v:=7799521) (i:=128213) (s:=2792) (a:=961) (n:=192) (m:=192) (z:=(-52185)) (w:=22992) t421827_421828 t421828_421829
private theorem t421825_421829 : SumOk 7799521 128213 2792 577 768 (-71234) := join (v:=7799521) (i:=128213) (s:=2792) (a:=577) (n:=384) (m:=384) (z:=(-42041)) (w:=(-29193)) t421825_421827 t421827_421829
private theorem t421822_421829 : SumOk 7799521 128213 2792 1 1344 8857 := join (v:=7799521) (i:=128213) (s:=2792) (a:=1) (n:=576) (m:=768) (z:=80091) (w:=(-71234)) t421822_421825 t421825_421829
private theorem t421829_421830 : SumOk 7799521 128213 2792 1345 192 (-908) := Fast.checkedFast (by decide +kernel)
private theorem t421830_421831 : SumOk 7799521 128213 2792 1537 192 (-13744) := Fast.checkedFast (by decide +kernel)
private theorem t421829_421831 : SumOk 7799521 128213 2792 1345 384 (-14652) := join (v:=7799521) (i:=128213) (s:=2792) (a:=1345) (n:=192) (m:=192) (z:=(-908)) (w:=(-13744)) t421829_421830 t421830_421831
private theorem t421831_421832 : SumOk 7799521 128213 2792 1729 192 2359 := Fast.checkedFast (by decide +kernel)
private theorem t421832_421833 : SumOk 7799521 128213 2792 1921 192 5373 := Fast.checkedFast (by decide +kernel)
private theorem t421831_421833 : SumOk 7799521 128213 2792 1729 384 7732 := join (v:=7799521) (i:=128213) (s:=2792) (a:=1729) (n:=192) (m:=192) (z:=2359) (w:=5373) t421831_421832 t421832_421833
private theorem t421829_421833 : SumOk 7799521 128213 2792 1345 768 (-6920) := join (v:=7799521) (i:=128213) (s:=2792) (a:=1345) (n:=384) (m:=384) (z:=(-14652)) (w:=7732) t421829_421831 t421831_421833
private theorem t421833_421834 : SumOk 7799521 128213 2792 2113 192 325 := Fast.checkedFast (by decide +kernel)
private theorem t421834_421835 : SumOk 7799521 128213 2792 2305 192 1092 := Fast.checkedFast (by decide +kernel)
private theorem t421833_421835 : SumOk 7799521 128213 2792 2113 384 1417 := join (v:=7799521) (i:=128213) (s:=2792) (a:=2113) (n:=192) (m:=192) (z:=325) (w:=1092) t421833_421834 t421834_421835
private theorem t421835_421836 : SumOk 7799521 128213 2792 2497 192 292 := Fast.checkedFast (by decide +kernel)
private theorem t421836_421837 : SumOk 7799521 128213 2792 2689 104 (-3645) := Fast.checkedFast (by decide +kernel)
private theorem t421835_421837 : SumOk 7799521 128213 2792 2497 296 (-3353) := join (v:=7799521) (i:=128213) (s:=2792) (a:=2497) (n:=192) (m:=104) (z:=292) (w:=(-3645)) t421835_421836 t421836_421837
private theorem t421833_421837 : SumOk 7799521 128213 2792 2113 680 (-1936) := join (v:=7799521) (i:=128213) (s:=2792) (a:=2113) (n:=384) (m:=296) (z:=1417) (w:=(-3353)) t421833_421835 t421835_421837
private theorem t421829_421837 : SumOk 7799521 128213 2792 1345 1448 (-8856) := join (v:=7799521) (i:=128213) (s:=2792) (a:=1345) (n:=768) (m:=680) (z:=(-6920)) (w:=(-1936)) t421829_421833 t421833_421837
private theorem t421822_421837 : SumOk 7799521 128213 2792 1 2792 1 := join (v:=7799521) (i:=128213) (s:=2792) (a:=1) (n:=1344) (m:=1448) (z:=8857) (w:=(-8856)) t421822_421829 t421829_421837
public theorem p13 : SumOk 7799521 128213 2792 1 2792 1 := t421822_421837
private theorem t421837_421838 : SumOk 7799034 128221 2792 1 192 (-107246) := Fast.checkedFast (by decide +kernel)
private theorem t421838_421839 : SumOk 7799034 128221 2792 193 192 113330 := Fast.checkedFast (by decide +kernel)
private theorem t421839_421840 : SumOk 7799034 128221 2792 385 192 74010 := Fast.checkedFast (by decide +kernel)
private theorem t421838_421840 : SumOk 7799034 128221 2792 193 384 187340 := join (v:=7799034) (i:=128221) (s:=2792) (a:=193) (n:=192) (m:=192) (z:=113330) (w:=74010) t421838_421839 t421839_421840
private theorem t421837_421840 : SumOk 7799034 128221 2792 1 576 80094 := join (v:=7799034) (i:=128221) (s:=2792) (a:=1) (n:=192) (m:=384) (z:=(-107246)) (w:=187340) t421837_421838 t421838_421840
private theorem t421840_421841 : SumOk 7799034 128221 2792 577 192 (-78596) := Fast.checkedFast (by decide +kernel)
private theorem t421841_421842 : SumOk 7799034 128221 2792 769 192 36554 := Fast.checkedFast (by decide +kernel)
private theorem t421840_421842 : SumOk 7799034 128221 2792 577 384 (-42042) := join (v:=7799034) (i:=128221) (s:=2792) (a:=577) (n:=192) (m:=192) (z:=(-78596)) (w:=36554) t421840_421841 t421841_421842
private theorem t421842_421843 : SumOk 7799034 128221 2792 961 192 (-52178) := Fast.checkedFast (by decide +kernel)
private theorem t421843_421844 : SumOk 7799034 128221 2792 1153 192 22999 := Fast.checkedFast (by decide +kernel)
private theorem t421842_421844 : SumOk 7799034 128221 2792 961 384 (-29179) := join (v:=7799034) (i:=128221) (s:=2792) (a:=961) (n:=192) (m:=192) (z:=(-52178)) (w:=22999) t421842_421843 t421843_421844
private theorem t421840_421844 : SumOk 7799034 128221 2792 577 768 (-71221) := join (v:=7799034) (i:=128221) (s:=2792) (a:=577) (n:=384) (m:=384) (z:=(-42042)) (w:=(-29179)) t421840_421842 t421842_421844
private theorem t421837_421844 : SumOk 7799034 128221 2792 1 1344 8873 := join (v:=7799034) (i:=128221) (s:=2792) (a:=1) (n:=576) (m:=768) (z:=80094) (w:=(-71221)) t421837_421840 t421840_421844
private theorem t421844_421845 : SumOk 7799034 128221 2792 1345 192 (-917) := Fast.checkedFast (by decide +kernel)
private theorem t421845_421846 : SumOk 7799034 128221 2792 1537 192 (-13745) := Fast.checkedFast (by decide +kernel)
private theorem t421844_421846 : SumOk 7799034 128221 2792 1345 384 (-14662) := join (v:=7799034) (i:=128221) (s:=2792) (a:=1345) (n:=192) (m:=192) (z:=(-917)) (w:=(-13745)) t421844_421845 t421845_421846
private theorem t421846_421847 : SumOk 7799034 128221 2792 1729 192 2361 := Fast.checkedFast (by decide +kernel)
private theorem t421847_421848 : SumOk 7799034 128221 2792 1921 192 5364 := Fast.checkedFast (by decide +kernel)
private theorem t421846_421848 : SumOk 7799034 128221 2792 1729 384 7725 := join (v:=7799034) (i:=128221) (s:=2792) (a:=1729) (n:=192) (m:=192) (z:=2361) (w:=5364) t421846_421847 t421847_421848
private theorem t421844_421848 : SumOk 7799034 128221 2792 1345 768 (-6937) := join (v:=7799034) (i:=128221) (s:=2792) (a:=1345) (n:=384) (m:=384) (z:=(-14662)) (w:=7725) t421844_421846 t421846_421848
private theorem t421848_421849 : SumOk 7799034 128221 2792 2113 192 328 := Fast.checkedFast (by decide +kernel)
private theorem t421849_421850 : SumOk 7799034 128221 2792 2305 192 1087 := Fast.checkedFast (by decide +kernel)
private theorem t421848_421850 : SumOk 7799034 128221 2792 2113 384 1415 := join (v:=7799034) (i:=128221) (s:=2792) (a:=2113) (n:=192) (m:=192) (z:=328) (w:=1087) t421848_421849 t421849_421850
private theorem t421850_421851 : SumOk 7799034 128221 2792 2497 192 287 := Fast.checkedFast (by decide +kernel)
private theorem t421851_421852 : SumOk 7799034 128221 2792 2689 104 (-3637) := Fast.checkedFast (by decide +kernel)
private theorem t421850_421852 : SumOk 7799034 128221 2792 2497 296 (-3350) := join (v:=7799034) (i:=128221) (s:=2792) (a:=2497) (n:=192) (m:=104) (z:=287) (w:=(-3637)) t421850_421851 t421851_421852
private theorem t421848_421852 : SumOk 7799034 128221 2792 2113 680 (-1935) := join (v:=7799034) (i:=128221) (s:=2792) (a:=2113) (n:=384) (m:=296) (z:=1415) (w:=(-3350)) t421848_421850 t421850_421852
private theorem t421844_421852 : SumOk 7799034 128221 2792 1345 1448 (-8872) := join (v:=7799034) (i:=128221) (s:=2792) (a:=1345) (n:=768) (m:=680) (z:=(-6937)) (w:=(-1935)) t421844_421848 t421848_421852
private theorem t421837_421852 : SumOk 7799034 128221 2792 1 2792 1 := join (v:=7799034) (i:=128221) (s:=2792) (a:=1) (n:=1344) (m:=1448) (z:=8873) (w:=(-8872)) t421837_421844 t421844_421852
public theorem p14 : SumOk 7799034 128221 2792 1 2792 1 := t421837_421852
private theorem t421852_421853 : SumOk 7798061 128237 2792 1 192 (-107228) := Fast.checkedFast (by decide +kernel)
private theorem t421853_421854 : SumOk 7798061 128237 2792 193 192 113319 := Fast.checkedFast (by decide +kernel)
private theorem t421854_421855 : SumOk 7798061 128237 2792 385 192 74016 := Fast.checkedFast (by decide +kernel)
private theorem t421853_421855 : SumOk 7798061 128237 2792 193 384 187335 := join (v:=7798061) (i:=128237) (s:=2792) (a:=193) (n:=192) (m:=192) (z:=113319) (w:=74016) t421853_421854 t421854_421855
private theorem t421852_421855 : SumOk 7798061 128237 2792 1 576 80107 := join (v:=7798061) (i:=128237) (s:=2792) (a:=1) (n:=192) (m:=384) (z:=(-107228)) (w:=187335) t421852_421853 t421853_421855
private theorem t421855_421856 : SumOk 7798061 128237 2792 577 192 (-78605) := Fast.checkedFast (by decide +kernel)
private theorem t421856_421857 : SumOk 7798061 128237 2792 769 192 36547 := Fast.checkedFast (by decide +kernel)
private theorem t421855_421857 : SumOk 7798061 128237 2792 577 384 (-42058) := join (v:=7798061) (i:=128237) (s:=2792) (a:=577) (n:=192) (m:=192) (z:=(-78605)) (w:=36547) t421855_421856 t421856_421857
private theorem t421857_421858 : SumOk 7798061 128237 2792 961 192 (-52177) := Fast.checkedFast (by decide +kernel)
private theorem t421858_421859 : SumOk 7798061 128237 2792 1153 192 22983 := Fast.checkedFast (by decide +kernel)
private theorem t421857_421859 : SumOk 7798061 128237 2792 961 384 (-29194) := join (v:=7798061) (i:=128237) (s:=2792) (a:=961) (n:=192) (m:=192) (z:=(-52177)) (w:=22983) t421857_421858 t421858_421859
private theorem t421855_421859 : SumOk 7798061 128237 2792 577 768 (-71252) := join (v:=7798061) (i:=128237) (s:=2792) (a:=577) (n:=384) (m:=384) (z:=(-42058)) (w:=(-29194)) t421855_421857 t421857_421859
private theorem t421852_421859 : SumOk 7798061 128237 2792 1 1344 8855 := join (v:=7798061) (i:=128237) (s:=2792) (a:=1) (n:=576) (m:=768) (z:=80107) (w:=(-71252)) t421852_421855 t421855_421859
private theorem t421859_421860 : SumOk 7798061 128237 2792 1345 192 (-915) := Fast.checkedFast (by decide +kernel)
private theorem t421860_421861 : SumOk 7798061 128237 2792 1537 192 (-13722) := Fast.checkedFast (by decide +kernel)
private theorem t421859_421861 : SumOk 7798061 128237 2792 1345 384 (-14637) := join (v:=7798061) (i:=128237) (s:=2792) (a:=1345) (n:=192) (m:=192) (z:=(-915)) (w:=(-13722)) t421859_421860 t421860_421861
private theorem t421861_421862 : SumOk 7798061 128237 2792 1729 192 2369 := Fast.checkedFast (by decide +kernel)
private theorem t421862_421863 : SumOk 7798061 128237 2792 1921 192 5363 := Fast.checkedFast (by decide +kernel)
private theorem t421861_421863 : SumOk 7798061 128237 2792 1729 384 7732 := join (v:=7798061) (i:=128237) (s:=2792) (a:=1729) (n:=192) (m:=192) (z:=2369) (w:=5363) t421861_421862 t421862_421863
private theorem t421859_421863 : SumOk 7798061 128237 2792 1345 768 (-6905) := join (v:=7798061) (i:=128237) (s:=2792) (a:=1345) (n:=384) (m:=384) (z:=(-14637)) (w:=7732) t421859_421861 t421861_421863
private theorem t421863_421864 : SumOk 7798061 128237 2792 2113 192 328 := Fast.checkedFast (by decide +kernel)
private theorem t421864_421865 : SumOk 7798061 128237 2792 2305 192 1092 := Fast.checkedFast (by decide +kernel)
private theorem t421863_421865 : SumOk 7798061 128237 2792 2113 384 1420 := join (v:=7798061) (i:=128237) (s:=2792) (a:=2113) (n:=192) (m:=192) (z:=328) (w:=1092) t421863_421864 t421864_421865
private theorem t421865_421866 : SumOk 7798061 128237 2792 2497 192 272 := Fast.checkedFast (by decide +kernel)
private theorem t421866_421867 : SumOk 7798061 128237 2792 2689 104 (-3641) := Fast.checkedFast (by decide +kernel)
private theorem t421865_421867 : SumOk 7798061 128237 2792 2497 296 (-3369) := join (v:=7798061) (i:=128237) (s:=2792) (a:=2497) (n:=192) (m:=104) (z:=272) (w:=(-3641)) t421865_421866 t421866_421867
private theorem t421863_421867 : SumOk 7798061 128237 2792 2113 680 (-1949) := join (v:=7798061) (i:=128237) (s:=2792) (a:=2113) (n:=384) (m:=296) (z:=1420) (w:=(-3369)) t421863_421865 t421865_421867
private theorem t421859_421867 : SumOk 7798061 128237 2792 1345 1448 (-8854) := join (v:=7798061) (i:=128237) (s:=2792) (a:=1345) (n:=768) (m:=680) (z:=(-6905)) (w:=(-1949)) t421859_421863 t421863_421867
private theorem t421852_421867 : SumOk 7798061 128237 2792 1 2792 1 := join (v:=7798061) (i:=128237) (s:=2792) (a:=1) (n:=1344) (m:=1448) (z:=8855) (w:=(-8854)) t421852_421859 t421859_421867
public theorem p15 : SumOk 7798061 128237 2792 1 2792 1 := t421852_421867
private theorem t421867_421868 : SumOk 7797939 128239 2792 1 192 (-107238) := Fast.checkedFast (by decide +kernel)
private theorem t421868_421869 : SumOk 7797939 128239 2792 193 192 113306 := Fast.checkedFast (by decide +kernel)
private theorem t421869_421870 : SumOk 7797939 128239 2792 385 192 74024 := Fast.checkedFast (by decide +kernel)
private theorem t421868_421870 : SumOk 7797939 128239 2792 193 384 187330 := join (v:=7797939) (i:=128239) (s:=2792) (a:=193) (n:=192) (m:=192) (z:=113306) (w:=74024) t421868_421869 t421869_421870
private theorem t421867_421870 : SumOk 7797939 128239 2792 1 576 80092 := join (v:=7797939) (i:=128239) (s:=2792) (a:=1) (n:=192) (m:=384) (z:=(-107238)) (w:=187330) t421867_421868 t421868_421870
private theorem t421870_421871 : SumOk 7797939 128239 2792 577 192 (-78590) := Fast.checkedFast (by decide +kernel)
private theorem t421871_421872 : SumOk 7797939 128239 2792 769 192 36544 := Fast.checkedFast (by decide +kernel)
private theorem t421870_421872 : SumOk 7797939 128239 2792 577 384 (-42046) := join (v:=7797939) (i:=128239) (s:=2792) (a:=577) (n:=192) (m:=192) (z:=(-78590)) (w:=36544) t421870_421871 t421871_421872
private theorem t421872_421873 : SumOk 7797939 128239 2792 961 192 (-52174) := Fast.checkedFast (by decide +kernel)
private theorem t421873_421874 : SumOk 7797939 128239 2792 1153 192 22979 := Fast.checkedFast (by decide +kernel)
private theorem t421872_421874 : SumOk 7797939 128239 2792 961 384 (-29195) := join (v:=7797939) (i:=128239) (s:=2792) (a:=961) (n:=192) (m:=192) (z:=(-52174)) (w:=22979) t421872_421873 t421873_421874
private theorem t421870_421874 : SumOk 7797939 128239 2792 577 768 (-71241) := join (v:=7797939) (i:=128239) (s:=2792) (a:=577) (n:=384) (m:=384) (z:=(-42046)) (w:=(-29195)) t421870_421872 t421872_421874
private theorem t421867_421874 : SumOk 7797939 128239 2792 1 1344 8851 := join (v:=7797939) (i:=128239) (s:=2792) (a:=1) (n:=576) (m:=768) (z:=80092) (w:=(-71241)) t421867_421870 t421870_421874
private theorem t421874_421875 : SumOk 7797939 128239 2792 1345 192 (-917) := Fast.checkedFast (by decide +kernel)
private theorem t421875_421876 : SumOk 7797939 128239 2792 1537 192 (-13720) := Fast.checkedFast (by decide +kernel)
private theorem t421874_421876 : SumOk 7797939 128239 2792 1345 384 (-14637) := join (v:=7797939) (i:=128239) (s:=2792) (a:=1345) (n:=192) (m:=192) (z:=(-917)) (w:=(-13720)) t421874_421875 t421875_421876
private theorem t421876_421877 : SumOk 7797939 128239 2792 1729 192 2366 := Fast.checkedFast (by decide +kernel)
private theorem t421877_421878 : SumOk 7797939 128239 2792 1921 192 5370 := Fast.checkedFast (by decide +kernel)
private theorem t421876_421878 : SumOk 7797939 128239 2792 1729 384 7736 := join (v:=7797939) (i:=128239) (s:=2792) (a:=1729) (n:=192) (m:=192) (z:=2366) (w:=5370) t421876_421877 t421877_421878
private theorem t421874_421878 : SumOk 7797939 128239 2792 1345 768 (-6901) := join (v:=7797939) (i:=128239) (s:=2792) (a:=1345) (n:=384) (m:=384) (z:=(-14637)) (w:=7736) t421874_421876 t421876_421878
private theorem t421878_421879 : SumOk 7797939 128239 2792 2113 192 324 := Fast.checkedFast (by decide +kernel)
private theorem t421879_421880 : SumOk 7797939 128239 2792 2305 192 1088 := Fast.checkedFast (by decide +kernel)
private theorem t421878_421880 : SumOk 7797939 128239 2792 2113 384 1412 := join (v:=7797939) (i:=128239) (s:=2792) (a:=2113) (n:=192) (m:=192) (z:=324) (w:=1088) t421878_421879 t421879_421880
private theorem t421880_421881 : SumOk 7797939 128239 2792 2497 192 275 := Fast.checkedFast (by decide +kernel)
private theorem t421881_421882 : SumOk 7797939 128239 2792 2689 104 (-3636) := Fast.checkedFast (by decide +kernel)
private theorem t421880_421882 : SumOk 7797939 128239 2792 2497 296 (-3361) := join (v:=7797939) (i:=128239) (s:=2792) (a:=2497) (n:=192) (m:=104) (z:=275) (w:=(-3636)) t421880_421881 t421881_421882
private theorem t421878_421882 : SumOk 7797939 128239 2792 2113 680 (-1949) := join (v:=7797939) (i:=128239) (s:=2792) (a:=2113) (n:=384) (m:=296) (z:=1412) (w:=(-3361)) t421878_421880 t421880_421882
private theorem t421874_421882 : SumOk 7797939 128239 2792 1345 1448 (-8850) := join (v:=7797939) (i:=128239) (s:=2792) (a:=1345) (n:=768) (m:=680) (z:=(-6901)) (w:=(-1949)) t421874_421878 t421878_421882
private theorem t421867_421882 : SumOk 7797939 128239 2792 1 2792 1 := join (v:=7797939) (i:=128239) (s:=2792) (a:=1) (n:=1344) (m:=1448) (z:=8851) (w:=(-8850)) t421867_421874 t421874_421882
public theorem p16 : SumOk 7797939 128239 2792 1 2792 1 := t421867_421882
private theorem t421882_421883 : SumOk 7796845 128257 2792 1 192 (-107217) := Fast.checkedFast (by decide +kernel)
private theorem t421883_421884 : SumOk 7796845 128257 2792 193 192 113265 := Fast.checkedFast (by decide +kernel)
private theorem t421884_421885 : SumOk 7796845 128257 2792 385 192 74013 := Fast.checkedFast (by decide +kernel)
private theorem t421883_421885 : SumOk 7796845 128257 2792 193 384 187278 := join (v:=7796845) (i:=128257) (s:=2792) (a:=193) (n:=192) (m:=192) (z:=113265) (w:=74013) t421883_421884 t421884_421885
private theorem t421882_421885 : SumOk 7796845 128257 2792 1 576 80061 := join (v:=7796845) (i:=128257) (s:=2792) (a:=1) (n:=192) (m:=384) (z:=(-107217)) (w:=187278) t421882_421883 t421883_421885
private theorem t421885_421886 : SumOk 7796845 128257 2792 577 192 (-78562) := Fast.checkedFast (by decide +kernel)
private theorem t421886_421887 : SumOk 7796845 128257 2792 769 192 36544 := Fast.checkedFast (by decide +kernel)
private theorem t421885_421887 : SumOk 7796845 128257 2792 577 384 (-42018) := join (v:=7796845) (i:=128257) (s:=2792) (a:=577) (n:=192) (m:=192) (z:=(-78562)) (w:=36544) t421885_421886 t421886_421887
private theorem t421887_421888 : SumOk 7796845 128257 2792 961 192 (-52180) := Fast.checkedFast (by decide +kernel)
private theorem t421888_421889 : SumOk 7796845 128257 2792 1153 192 22979 := Fast.checkedFast (by decide +kernel)
private theorem t421887_421889 : SumOk 7796845 128257 2792 961 384 (-29201) := join (v:=7796845) (i:=128257) (s:=2792) (a:=961) (n:=192) (m:=192) (z:=(-52180)) (w:=22979) t421887_421888 t421888_421889
private theorem t421885_421889 : SumOk 7796845 128257 2792 577 768 (-71219) := join (v:=7796845) (i:=128257) (s:=2792) (a:=577) (n:=384) (m:=384) (z:=(-42018)) (w:=(-29201)) t421885_421887 t421887_421889
private theorem t421882_421889 : SumOk 7796845 128257 2792 1 1344 8842 := join (v:=7796845) (i:=128257) (s:=2792) (a:=1) (n:=576) (m:=768) (z:=80061) (w:=(-71219)) t421882_421885 t421885_421889
private theorem t421889_421890 : SumOk 7796845 128257 2792 1345 192 (-908) := Fast.checkedFast (by decide +kernel)
private theorem t421890_421891 : SumOk 7796845 128257 2792 1537 192 (-13722) := Fast.checkedFast (by decide +kernel)
private theorem t421889_421891 : SumOk 7796845 128257 2792 1345 384 (-14630) := join (v:=7796845) (i:=128257) (s:=2792) (a:=1345) (n:=192) (m:=192) (z:=(-908)) (w:=(-13722)) t421889_421890 t421890_421891
private theorem t421891_421892 : SumOk 7796845 128257 2792 1729 192 2362 := Fast.checkedFast (by decide +kernel)
private theorem t421892_421893 : SumOk 7796845 128257 2792 1921 192 5363 := Fast.checkedFast (by decide +kernel)
private theorem t421891_421893 : SumOk 7796845 128257 2792 1729 384 7725 := join (v:=7796845) (i:=128257) (s:=2792) (a:=1729) (n:=192) (m:=192) (z:=2362) (w:=5363) t421891_421892 t421892_421893
private theorem t421889_421893 : SumOk 7796845 128257 2792 1345 768 (-6905) := join (v:=7796845) (i:=128257) (s:=2792) (a:=1345) (n:=384) (m:=384) (z:=(-14630)) (w:=7725) t421889_421891 t421891_421893
private theorem t421893_421894 : SumOk 7796845 128257 2792 2113 192 342 := Fast.checkedFast (by decide +kernel)
private theorem t421894_421895 : SumOk 7796845 128257 2792 2305 192 1086 := Fast.checkedFast (by decide +kernel)
private theorem t421893_421895 : SumOk 7796845 128257 2792 2113 384 1428 := join (v:=7796845) (i:=128257) (s:=2792) (a:=2113) (n:=192) (m:=192) (z:=342) (w:=1086) t421893_421894 t421894_421895
private theorem t421895_421896 : SumOk 7796845 128257 2792 2497 192 264 := Fast.checkedFast (by decide +kernel)
private theorem t421896_421897 : SumOk 7796845 128257 2792 2689 104 (-3628) := Fast.checkedFast (by decide +kernel)
private theorem t421895_421897 : SumOk 7796845 128257 2792 2497 296 (-3364) := join (v:=7796845) (i:=128257) (s:=2792) (a:=2497) (n:=192) (m:=104) (z:=264) (w:=(-3628)) t421895_421896 t421896_421897
private theorem t421893_421897 : SumOk 7796845 128257 2792 2113 680 (-1936) := join (v:=7796845) (i:=128257) (s:=2792) (a:=2113) (n:=384) (m:=296) (z:=1428) (w:=(-3364)) t421893_421895 t421895_421897
private theorem t421889_421897 : SumOk 7796845 128257 2792 1345 1448 (-8841) := join (v:=7796845) (i:=128257) (s:=2792) (a:=1345) (n:=768) (m:=680) (z:=(-6905)) (w:=(-1936)) t421889_421893 t421893_421897
private theorem t421882_421897 : SumOk 7796845 128257 2792 1 2792 1 := join (v:=7796845) (i:=128257) (s:=2792) (a:=1) (n:=1344) (m:=1448) (z:=8842) (w:=(-8841)) t421882_421889 t421889_421897
public theorem p17 : SumOk 7796845 128257 2792 1 2792 1 := t421882_421897
private theorem t421897_421898 : SumOk 7795872 128273 2792 1 192 (-107208) := Fast.checkedFast (by decide +kernel)
private theorem t421898_421899 : SumOk 7795872 128273 2792 193 192 113270 := Fast.checkedFast (by decide +kernel)
private theorem t421899_421900 : SumOk 7795872 128273 2792 385 192 73970 := Fast.checkedFast (by decide +kernel)
private theorem t421898_421900 : SumOk 7795872 128273 2792 193 384 187240 := join (v:=7795872) (i:=128273) (s:=2792) (a:=193) (n:=192) (m:=192) (z:=113270) (w:=73970) t421898_421899 t421899_421900
private theorem t421897_421900 : SumOk 7795872 128273 2792 1 576 80032 := join (v:=7795872) (i:=128273) (s:=2792) (a:=1) (n:=192) (m:=384) (z:=(-107208)) (w:=187240) t421897_421898 t421898_421900
private theorem t421900_421901 : SumOk 7795872 128273 2792 577 192 (-78548) := Fast.checkedFast (by decide +kernel)
private theorem t421901_421902 : SumOk 7795872 128273 2792 769 192 36556 := Fast.checkedFast (by decide +kernel)
private theorem t421900_421902 : SumOk 7795872 128273 2792 577 384 (-41992) := join (v:=7795872) (i:=128273) (s:=2792) (a:=577) (n:=192) (m:=192) (z:=(-78548)) (w:=36556) t421900_421901 t421901_421902
private theorem t421902_421903 : SumOk 7795872 128273 2792 961 192 (-52169) := Fast.checkedFast (by decide +kernel)
private theorem t421903_421904 : SumOk 7795872 128273 2792 1153 192 22971 := Fast.checkedFast (by decide +kernel)
private theorem t421902_421904 : SumOk 7795872 128273 2792 961 384 (-29198) := join (v:=7795872) (i:=128273) (s:=2792) (a:=961) (n:=192) (m:=192) (z:=(-52169)) (w:=22971) t421902_421903 t421903_421904
private theorem t421900_421904 : SumOk 7795872 128273 2792 577 768 (-71190) := join (v:=7795872) (i:=128273) (s:=2792) (a:=577) (n:=384) (m:=384) (z:=(-41992)) (w:=(-29198)) t421900_421902 t421902_421904
private theorem t421897_421904 : SumOk 7795872 128273 2792 1 1344 8842 := join (v:=7795872) (i:=128273) (s:=2792) (a:=1) (n:=576) (m:=768) (z:=80032) (w:=(-71190)) t421897_421900 t421900_421904
private theorem t421904_421905 : SumOk 7795872 128273 2792 1345 192 (-908) := Fast.checkedFast (by decide +kernel)
private theorem t421905_421906 : SumOk 7795872 128273 2792 1537 192 (-13728) := Fast.checkedFast (by decide +kernel)
private theorem t421904_421906 : SumOk 7795872 128273 2792 1345 384 (-14636) := join (v:=7795872) (i:=128273) (s:=2792) (a:=1345) (n:=192) (m:=192) (z:=(-908)) (w:=(-13728)) t421904_421905 t421905_421906
private theorem t421906_421907 : SumOk 7795872 128273 2792 1729 192 2354 := Fast.checkedFast (by decide +kernel)
private theorem t421907_421908 : SumOk 7795872 128273 2792 1921 192 5369 := Fast.checkedFast (by decide +kernel)
private theorem t421906_421908 : SumOk 7795872 128273 2792 1729 384 7723 := join (v:=7795872) (i:=128273) (s:=2792) (a:=1729) (n:=192) (m:=192) (z:=2354) (w:=5369) t421906_421907 t421907_421908
private theorem t421904_421908 : SumOk 7795872 128273 2792 1345 768 (-6913) := join (v:=7795872) (i:=128273) (s:=2792) (a:=1345) (n:=384) (m:=384) (z:=(-14636)) (w:=7723) t421904_421906 t421906_421908
private theorem t421908_421909 : SumOk 7795872 128273 2792 2113 192 351 := Fast.checkedFast (by decide +kernel)
private theorem t421909_421910 : SumOk 7795872 128273 2792 2305 192 1085 := Fast.checkedFast (by decide +kernel)
private theorem t421908_421910 : SumOk 7795872 128273 2792 2113 384 1436 := join (v:=7795872) (i:=128273) (s:=2792) (a:=2113) (n:=192) (m:=192) (z:=351) (w:=1085) t421908_421909 t421909_421910
private theorem t421910_421911 : SumOk 7795872 128273 2792 2497 192 258 := Fast.checkedFast (by decide +kernel)
private theorem t421911_421912 : SumOk 7795872 128273 2792 2689 104 (-3622) := Fast.checkedFast (by decide +kernel)
private theorem t421910_421912 : SumOk 7795872 128273 2792 2497 296 (-3364) := join (v:=7795872) (i:=128273) (s:=2792) (a:=2497) (n:=192) (m:=104) (z:=258) (w:=(-3622)) t421910_421911 t421911_421912
private theorem t421908_421912 : SumOk 7795872 128273 2792 2113 680 (-1928) := join (v:=7795872) (i:=128273) (s:=2792) (a:=2113) (n:=384) (m:=296) (z:=1436) (w:=(-3364)) t421908_421910 t421910_421912
private theorem t421904_421912 : SumOk 7795872 128273 2792 1345 1448 (-8841) := join (v:=7795872) (i:=128273) (s:=2792) (a:=1345) (n:=768) (m:=680) (z:=(-6913)) (w:=(-1928)) t421904_421908 t421908_421912
private theorem t421897_421912 : SumOk 7795872 128273 2792 1 2792 1 := join (v:=7795872) (i:=128273) (s:=2792) (a:=1) (n:=1344) (m:=1448) (z:=8842) (w:=(-8841)) t421897_421904 t421904_421912
public theorem p18 : SumOk 7795872 128273 2792 1 2792 1 := t421897_421912
private theorem t421912_421913 : SumOk 7795022 128287 2791 1 192 (-107216) := Fast.checkedFast (by decide +kernel)
private theorem t421913_421914 : SumOk 7795022 128287 2791 193 192 113280 := Fast.checkedFast (by decide +kernel)
private theorem t421914_421915 : SumOk 7795022 128287 2791 385 192 73960 := Fast.checkedFast (by decide +kernel)
private theorem t421913_421915 : SumOk 7795022 128287 2791 193 384 187240 := join (v:=7795022) (i:=128287) (s:=2791) (a:=193) (n:=192) (m:=192) (z:=113280) (w:=73960) t421913_421914 t421914_421915
private theorem t421912_421915 : SumOk 7795022 128287 2791 1 576 80024 := join (v:=7795022) (i:=128287) (s:=2791) (a:=1) (n:=192) (m:=384) (z:=(-107216)) (w:=187240) t421912_421913 t421913_421915
private theorem t421915_421916 : SumOk 7795022 128287 2791 577 192 (-78537) := Fast.checkedFast (by decide +kernel)
private theorem t421916_421917 : SumOk 7795022 128287 2791 769 192 36547 := Fast.checkedFast (by decide +kernel)
private theorem t421915_421917 : SumOk 7795022 128287 2791 577 384 (-41990) := join (v:=7795022) (i:=128287) (s:=2791) (a:=577) (n:=192) (m:=192) (z:=(-78537)) (w:=36547) t421915_421916 t421916_421917
private theorem t421917_421918 : SumOk 7795022 128287 2791 961 192 (-52158) := Fast.checkedFast (by decide +kernel)
private theorem t421918_421919 : SumOk 7795022 128287 2791 1153 192 22992 := Fast.checkedFast (by decide +kernel)
private theorem t421917_421919 : SumOk 7795022 128287 2791 961 384 (-29166) := join (v:=7795022) (i:=128287) (s:=2791) (a:=961) (n:=192) (m:=192) (z:=(-52158)) (w:=22992) t421917_421918 t421918_421919
private theorem t421915_421919 : SumOk 7795022 128287 2791 577 768 (-71156) := join (v:=7795022) (i:=128287) (s:=2791) (a:=577) (n:=384) (m:=384) (z:=(-41990)) (w:=(-29166)) t421915_421917 t421917_421919
private theorem t421912_421919 : SumOk 7795022 128287 2791 1 1344 8868 := join (v:=7795022) (i:=128287) (s:=2791) (a:=1) (n:=576) (m:=768) (z:=80024) (w:=(-71156)) t421912_421915 t421915_421919
private theorem t421919_421920 : SumOk 7795022 128287 2791 1345 192 (-909) := Fast.checkedFast (by decide +kernel)
private theorem t421920_421921 : SumOk 7795022 128287 2791 1537 192 (-13730) := Fast.checkedFast (by decide +kernel)
private theorem t421919_421921 : SumOk 7795022 128287 2791 1345 384 (-14639) := join (v:=7795022) (i:=128287) (s:=2791) (a:=1345) (n:=192) (m:=192) (z:=(-909)) (w:=(-13730)) t421919_421920 t421920_421921
private theorem t421921_421922 : SumOk 7795022 128287 2791 1729 192 2346 := Fast.checkedFast (by decide +kernel)
private theorem t421922_421923 : SumOk 7795022 128287 2791 1921 192 5363 := Fast.checkedFast (by decide +kernel)
private theorem t421921_421923 : SumOk 7795022 128287 2791 1729 384 7709 := join (v:=7795022) (i:=128287) (s:=2791) (a:=1729) (n:=192) (m:=192) (z:=2346) (w:=5363) t421921_421922 t421922_421923
private theorem t421919_421923 : SumOk 7795022 128287 2791 1345 768 (-6930) := join (v:=7795022) (i:=128287) (s:=2791) (a:=1345) (n:=384) (m:=384) (z:=(-14639)) (w:=7709) t421919_421921 t421921_421923
private theorem t421923_421924 : SumOk 7795022 128287 2791 2113 192 349 := Fast.checkedFast (by decide +kernel)
private theorem t421924_421925 : SumOk 7795022 128287 2791 2305 192 1080 := Fast.checkedFast (by decide +kernel)
private theorem t421923_421925 : SumOk 7795022 128287 2791 2113 384 1429 := join (v:=7795022) (i:=128287) (s:=2791) (a:=2113) (n:=192) (m:=192) (z:=349) (w:=1080) t421923_421924 t421924_421925
private theorem t421925_421926 : SumOk 7795022 128287 2791 2497 192 250 := Fast.checkedFast (by decide +kernel)
private theorem t421926_421927 : SumOk 7795022 128287 2791 2689 103 (-3616) := Fast.checkedFast (by decide +kernel)
private theorem t421925_421927 : SumOk 7795022 128287 2791 2497 295 (-3366) := join (v:=7795022) (i:=128287) (s:=2791) (a:=2497) (n:=192) (m:=103) (z:=250) (w:=(-3616)) t421925_421926 t421926_421927
private theorem t421923_421927 : SumOk 7795022 128287 2791 2113 679 (-1937) := join (v:=7795022) (i:=128287) (s:=2791) (a:=2113) (n:=384) (m:=295) (z:=1429) (w:=(-3366)) t421923_421925 t421925_421927
private theorem t421919_421927 : SumOk 7795022 128287 2791 1345 1447 (-8867) := join (v:=7795022) (i:=128287) (s:=2791) (a:=1345) (n:=768) (m:=679) (z:=(-6930)) (w:=(-1937)) t421919_421923 t421923_421927
private theorem t421912_421927 : SumOk 7795022 128287 2791 1 2791 1 := join (v:=7795022) (i:=128287) (s:=2791) (a:=1) (n:=1344) (m:=1447) (z:=8868) (w:=(-8867)) t421912_421919 t421919_421927
public theorem p19 : SumOk 7795022 128287 2791 1 2791 1 := t421912_421927
private theorem t421927_421928 : SumOk 7794779 128291 2791 1 192 (-107229) := Fast.checkedFast (by decide +kernel)
private theorem t421928_421929 : SumOk 7794779 128291 2791 193 192 113296 := Fast.checkedFast (by decide +kernel)
private theorem t421929_421930 : SumOk 7794779 128291 2791 385 192 73956 := Fast.checkedFast (by decide +kernel)
private theorem t421928_421930 : SumOk 7794779 128291 2791 193 384 187252 := join (v:=7794779) (i:=128291) (s:=2791) (a:=193) (n:=192) (m:=192) (z:=113296) (w:=73956) t421928_421929 t421929_421930
private theorem t421927_421930 : SumOk 7794779 128291 2791 1 576 80023 := join (v:=7794779) (i:=128291) (s:=2791) (a:=1) (n:=192) (m:=384) (z:=(-107229)) (w:=187252) t421927_421928 t421928_421930
private theorem t421930_421931 : SumOk 7794779 128291 2791 577 192 (-78531) := Fast.checkedFast (by decide +kernel)
private theorem t421931_421932 : SumOk 7794779 128291 2791 769 192 36548 := Fast.checkedFast (by decide +kernel)
private theorem t421930_421932 : SumOk 7794779 128291 2791 577 384 (-41983) := join (v:=7794779) (i:=128291) (s:=2791) (a:=577) (n:=192) (m:=192) (z:=(-78531)) (w:=36548) t421930_421931 t421931_421932
private theorem t421932_421933 : SumOk 7794779 128291 2791 961 192 (-52163) := Fast.checkedFast (by decide +kernel)
private theorem t421933_421934 : SumOk 7794779 128291 2791 1153 192 22992 := Fast.checkedFast (by decide +kernel)
private theorem t421932_421934 : SumOk 7794779 128291 2791 961 384 (-29171) := join (v:=7794779) (i:=128291) (s:=2791) (a:=961) (n:=192) (m:=192) (z:=(-52163)) (w:=22992) t421932_421933 t421933_421934
private theorem t421930_421934 : SumOk 7794779 128291 2791 577 768 (-71154) := join (v:=7794779) (i:=128291) (s:=2791) (a:=577) (n:=384) (m:=384) (z:=(-41983)) (w:=(-29171)) t421930_421932 t421932_421934
private theorem t421927_421934 : SumOk 7794779 128291 2791 1 1344 8869 := join (v:=7794779) (i:=128291) (s:=2791) (a:=1) (n:=576) (m:=768) (z:=80023) (w:=(-71154)) t421927_421930 t421930_421934
private theorem t421934_421935 : SumOk 7794779 128291 2791 1345 192 (-913) := Fast.checkedFast (by decide +kernel)
private theorem t421935_421936 : SumOk 7794779 128291 2791 1537 192 (-13732) := Fast.checkedFast (by decide +kernel)
private theorem t421934_421936 : SumOk 7794779 128291 2791 1345 384 (-14645) := join (v:=7794779) (i:=128291) (s:=2791) (a:=1345) (n:=192) (m:=192) (z:=(-913)) (w:=(-13732)) t421934_421935 t421935_421936
private theorem t421936_421937 : SumOk 7794779 128291 2791 1729 192 2347 := Fast.checkedFast (by decide +kernel)
private theorem t421937_421938 : SumOk 7794779 128291 2791 1921 192 5363 := Fast.checkedFast (by decide +kernel)
private theorem t421936_421938 : SumOk 7794779 128291 2791 1729 384 7710 := join (v:=7794779) (i:=128291) (s:=2791) (a:=1729) (n:=192) (m:=192) (z:=2347) (w:=5363) t421936_421937 t421937_421938
private theorem t421934_421938 : SumOk 7794779 128291 2791 1345 768 (-6935) := join (v:=7794779) (i:=128291) (s:=2791) (a:=1345) (n:=384) (m:=384) (z:=(-14645)) (w:=7710) t421934_421936 t421936_421938
private theorem t421938_421939 : SumOk 7794779 128291 2791 2113 192 348 := Fast.checkedFast (by decide +kernel)
private theorem t421939_421940 : SumOk 7794779 128291 2791 2305 192 1091 := Fast.checkedFast (by decide +kernel)
private theorem t421938_421940 : SumOk 7794779 128291 2791 2113 384 1439 := join (v:=7794779) (i:=128291) (s:=2791) (a:=2113) (n:=192) (m:=192) (z:=348) (w:=1091) t421938_421939 t421939_421940
private theorem t421940_421941 : SumOk 7794779 128291 2791 2497 192 244 := Fast.checkedFast (by decide +kernel)
private theorem t421941_421942 : SumOk 7794779 128291 2791 2689 103 (-3616) := Fast.checkedFast (by decide +kernel)
private theorem t421940_421942 : SumOk 7794779 128291 2791 2497 295 (-3372) := join (v:=7794779) (i:=128291) (s:=2791) (a:=2497) (n:=192) (m:=103) (z:=244) (w:=(-3616)) t421940_421941 t421941_421942
private theorem t421938_421942 : SumOk 7794779 128291 2791 2113 679 (-1933) := join (v:=7794779) (i:=128291) (s:=2791) (a:=2113) (n:=384) (m:=295) (z:=1439) (w:=(-3372)) t421938_421940 t421940_421942
private theorem t421934_421942 : SumOk 7794779 128291 2791 1345 1447 (-8868) := join (v:=7794779) (i:=128291) (s:=2791) (a:=1345) (n:=768) (m:=679) (z:=(-6935)) (w:=(-1933)) t421934_421938 t421938_421942
private theorem t421927_421942 : SumOk 7794779 128291 2791 1 2791 1 := join (v:=7794779) (i:=128291) (s:=2791) (a:=1) (n:=1344) (m:=1447) (z:=8869) (w:=(-8868)) t421927_421934 t421934_421942
public theorem p20 : SumOk 7794779 128291 2791 1 2791 1 := t421927_421942
private theorem t421942_421943 : SumOk 7793564 128311 2791 1 192 (-107191) := Fast.checkedFast (by decide +kernel)
private theorem t421943_421944 : SumOk 7793564 128311 2791 193 192 113268 := Fast.checkedFast (by decide +kernel)
private theorem t421944_421945 : SumOk 7793564 128311 2791 385 192 73951 := Fast.checkedFast (by decide +kernel)
private theorem t421943_421945 : SumOk 7793564 128311 2791 193 384 187219 := join (v:=7793564) (i:=128311) (s:=2791) (a:=193) (n:=192) (m:=192) (z:=113268) (w:=73951) t421943_421944 t421944_421945
private theorem t421942_421945 : SumOk 7793564 128311 2791 1 576 80028 := join (v:=7793564) (i:=128311) (s:=2791) (a:=1) (n:=192) (m:=384) (z:=(-107191)) (w:=187219) t421942_421943 t421943_421945
private theorem t421945_421946 : SumOk 7793564 128311 2791 577 192 (-78533) := Fast.checkedFast (by decide +kernel)
private theorem t421946_421947 : SumOk 7793564 128311 2791 769 192 36540 := Fast.checkedFast (by decide +kernel)
private theorem t421945_421947 : SumOk 7793564 128311 2791 577 384 (-41993) := join (v:=7793564) (i:=128311) (s:=2791) (a:=577) (n:=192) (m:=192) (z:=(-78533)) (w:=36540) t421945_421946 t421946_421947
private theorem t421947_421948 : SumOk 7793564 128311 2791 961 192 (-52169) := Fast.checkedFast (by decide +kernel)
private theorem t421948_421949 : SumOk 7793564 128311 2791 1153 192 22982 := Fast.checkedFast (by decide +kernel)
private theorem t421947_421949 : SumOk 7793564 128311 2791 961 384 (-29187) := join (v:=7793564) (i:=128311) (s:=2791) (a:=961) (n:=192) (m:=192) (z:=(-52169)) (w:=22982) t421947_421948 t421948_421949
private theorem t421945_421949 : SumOk 7793564 128311 2791 577 768 (-71180) := join (v:=7793564) (i:=128311) (s:=2791) (a:=577) (n:=384) (m:=384) (z:=(-41993)) (w:=(-29187)) t421945_421947 t421947_421949
private theorem t421942_421949 : SumOk 7793564 128311 2791 1 1344 8848 := join (v:=7793564) (i:=128311) (s:=2791) (a:=1) (n:=576) (m:=768) (z:=80028) (w:=(-71180)) t421942_421945 t421945_421949
private theorem t421949_421950 : SumOk 7793564 128311 2791 1345 192 (-922) := Fast.checkedFast (by decide +kernel)
private theorem t421950_421951 : SumOk 7793564 128311 2791 1537 192 (-13723) := Fast.checkedFast (by decide +kernel)
private theorem t421949_421951 : SumOk 7793564 128311 2791 1345 384 (-14645) := join (v:=7793564) (i:=128311) (s:=2791) (a:=1345) (n:=192) (m:=192) (z:=(-922)) (w:=(-13723)) t421949_421950 t421950_421951
private theorem t421951_421952 : SumOk 7793564 128311 2791 1729 192 2353 := Fast.checkedFast (by decide +kernel)
private theorem t421952_421953 : SumOk 7793564 128311 2791 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t421951_421953 : SumOk 7793564 128311 2791 1729 384 7720 := join (v:=7793564) (i:=128311) (s:=2791) (a:=1729) (n:=192) (m:=192) (z:=2353) (w:=5367) t421951_421952 t421952_421953
private theorem t421949_421953 : SumOk 7793564 128311 2791 1345 768 (-6925) := join (v:=7793564) (i:=128311) (s:=2791) (a:=1345) (n:=384) (m:=384) (z:=(-14645)) (w:=7720) t421949_421951 t421951_421953
private theorem t421953_421954 : SumOk 7793564 128311 2791 2113 192 365 := Fast.checkedFast (by decide +kernel)
private theorem t421954_421955 : SumOk 7793564 128311 2791 2305 192 1079 := Fast.checkedFast (by decide +kernel)
private theorem t421953_421955 : SumOk 7793564 128311 2791 2113 384 1444 := join (v:=7793564) (i:=128311) (s:=2791) (a:=2113) (n:=192) (m:=192) (z:=365) (w:=1079) t421953_421954 t421954_421955
private theorem t421955_421956 : SumOk 7793564 128311 2791 2497 192 237 := Fast.checkedFast (by decide +kernel)
private theorem t421956_421957 : SumOk 7793564 128311 2791 2689 103 (-3603) := Fast.checkedFast (by decide +kernel)
private theorem t421955_421957 : SumOk 7793564 128311 2791 2497 295 (-3366) := join (v:=7793564) (i:=128311) (s:=2791) (a:=2497) (n:=192) (m:=103) (z:=237) (w:=(-3603)) t421955_421956 t421956_421957
private theorem t421953_421957 : SumOk 7793564 128311 2791 2113 679 (-1922) := join (v:=7793564) (i:=128311) (s:=2791) (a:=2113) (n:=384) (m:=295) (z:=1444) (w:=(-3366)) t421953_421955 t421955_421957
private theorem t421949_421957 : SumOk 7793564 128311 2791 1345 1447 (-8847) := join (v:=7793564) (i:=128311) (s:=2791) (a:=1345) (n:=768) (m:=679) (z:=(-6925)) (w:=(-1922)) t421949_421953 t421953_421957
private theorem t421942_421957 : SumOk 7793564 128311 2791 1 2791 1 := join (v:=7793564) (i:=128311) (s:=2791) (a:=1) (n:=1344) (m:=1447) (z:=8848) (w:=(-8847)) t421942_421949 t421949_421957
public theorem p21 : SumOk 7793564 128311 2791 1 2791 1 := t421942_421957
private theorem t421957_421958 : SumOk 7792956 128321 2791 1 192 (-107147) := Fast.checkedFast (by decide +kernel)
private theorem t421958_421959 : SumOk 7792956 128321 2791 193 192 113256 := Fast.checkedFast (by decide +kernel)
private theorem t421959_421960 : SumOk 7792956 128321 2791 385 192 73913 := Fast.checkedFast (by decide +kernel)
private theorem t421958_421960 : SumOk 7792956 128321 2791 193 384 187169 := join (v:=7792956) (i:=128321) (s:=2791) (a:=193) (n:=192) (m:=192) (z:=113256) (w:=73913) t421958_421959 t421959_421960
private theorem t421957_421960 : SumOk 7792956 128321 2791 1 576 80022 := join (v:=7792956) (i:=128321) (s:=2791) (a:=1) (n:=192) (m:=384) (z:=(-107147)) (w:=187169) t421957_421958 t421958_421960
private theorem t421960_421961 : SumOk 7792956 128321 2791 577 192 (-78541) := Fast.checkedFast (by decide +kernel)
private theorem t421961_421962 : SumOk 7792956 128321 2791 769 192 36525 := Fast.checkedFast (by decide +kernel)
private theorem t421960_421962 : SumOk 7792956 128321 2791 577 384 (-42016) := join (v:=7792956) (i:=128321) (s:=2791) (a:=577) (n:=192) (m:=192) (z:=(-78541)) (w:=36525) t421960_421961 t421961_421962
private theorem t421962_421963 : SumOk 7792956 128321 2791 961 192 (-52149) := Fast.checkedFast (by decide +kernel)
private theorem t421963_421964 : SumOk 7792956 128321 2791 1153 192 22990 := Fast.checkedFast (by decide +kernel)
private theorem t421962_421964 : SumOk 7792956 128321 2791 961 384 (-29159) := join (v:=7792956) (i:=128321) (s:=2791) (a:=961) (n:=192) (m:=192) (z:=(-52149)) (w:=22990) t421962_421963 t421963_421964
private theorem t421960_421964 : SumOk 7792956 128321 2791 577 768 (-71175) := join (v:=7792956) (i:=128321) (s:=2791) (a:=577) (n:=384) (m:=384) (z:=(-42016)) (w:=(-29159)) t421960_421962 t421962_421964
private theorem t421957_421964 : SumOk 7792956 128321 2791 1 1344 8847 := join (v:=7792956) (i:=128321) (s:=2791) (a:=1) (n:=576) (m:=768) (z:=80022) (w:=(-71175)) t421957_421960 t421960_421964
private theorem t421964_421965 : SumOk 7792956 128321 2791 1345 192 (-919) := Fast.checkedFast (by decide +kernel)
private theorem t421965_421966 : SumOk 7792956 128321 2791 1537 192 (-13710) := Fast.checkedFast (by decide +kernel)
private theorem t421964_421966 : SumOk 7792956 128321 2791 1345 384 (-14629) := join (v:=7792956) (i:=128321) (s:=2791) (a:=1345) (n:=192) (m:=192) (z:=(-919)) (w:=(-13710)) t421964_421965 t421965_421966
private theorem t421966_421967 : SumOk 7792956 128321 2791 1729 192 2352 := Fast.checkedFast (by decide +kernel)
private theorem t421967_421968 : SumOk 7792956 128321 2791 1921 192 5363 := Fast.checkedFast (by decide +kernel)
private theorem t421966_421968 : SumOk 7792956 128321 2791 1729 384 7715 := join (v:=7792956) (i:=128321) (s:=2791) (a:=1729) (n:=192) (m:=192) (z:=2352) (w:=5363) t421966_421967 t421967_421968
private theorem t421964_421968 : SumOk 7792956 128321 2791 1345 768 (-6914) := join (v:=7792956) (i:=128321) (s:=2791) (a:=1345) (n:=384) (m:=384) (z:=(-14629)) (w:=7715) t421964_421966 t421966_421968
private theorem t421968_421969 : SumOk 7792956 128321 2791 2113 192 365 := Fast.checkedFast (by decide +kernel)
private theorem t421969_421970 : SumOk 7792956 128321 2791 2305 192 1070 := Fast.checkedFast (by decide +kernel)
private theorem t421968_421970 : SumOk 7792956 128321 2791 2113 384 1435 := join (v:=7792956) (i:=128321) (s:=2791) (a:=2113) (n:=192) (m:=192) (z:=365) (w:=1070) t421968_421969 t421969_421970
private theorem t421970_421971 : SumOk 7792956 128321 2791 2497 192 239 := Fast.checkedFast (by decide +kernel)
private theorem t421971_421972 : SumOk 7792956 128321 2791 2689 103 (-3606) := Fast.checkedFast (by decide +kernel)
private theorem t421970_421972 : SumOk 7792956 128321 2791 2497 295 (-3367) := join (v:=7792956) (i:=128321) (s:=2791) (a:=2497) (n:=192) (m:=103) (z:=239) (w:=(-3606)) t421970_421971 t421971_421972
private theorem t421968_421972 : SumOk 7792956 128321 2791 2113 679 (-1932) := join (v:=7792956) (i:=128321) (s:=2791) (a:=2113) (n:=384) (m:=295) (z:=1435) (w:=(-3367)) t421968_421970 t421970_421972
private theorem t421964_421972 : SumOk 7792956 128321 2791 1345 1447 (-8846) := join (v:=7792956) (i:=128321) (s:=2791) (a:=1345) (n:=768) (m:=679) (z:=(-6914)) (w:=(-1932)) t421964_421968 t421968_421972
private theorem t421957_421972 : SumOk 7792956 128321 2791 1 2791 1 := join (v:=7792956) (i:=128321) (s:=2791) (a:=1) (n:=1344) (m:=1447) (z:=8847) (w:=(-8846)) t421957_421964 t421964_421972
public theorem p22 : SumOk 7792956 128321 2791 1 2791 1 := t421957_421972
private theorem t421972_421973 : SumOk 7792592 128327 2791 1 192 (-107135) := Fast.checkedFast (by decide +kernel)
private theorem t421973_421974 : SumOk 7792592 128327 2791 193 192 113245 := Fast.checkedFast (by decide +kernel)
private theorem t421974_421975 : SumOk 7792592 128327 2791 385 192 73915 := Fast.checkedFast (by decide +kernel)
private theorem t421973_421975 : SumOk 7792592 128327 2791 193 384 187160 := join (v:=7792592) (i:=128327) (s:=2791) (a:=193) (n:=192) (m:=192) (z:=113245) (w:=73915) t421973_421974 t421974_421975
private theorem t421972_421975 : SumOk 7792592 128327 2791 1 576 80025 := join (v:=7792592) (i:=128327) (s:=2791) (a:=1) (n:=192) (m:=384) (z:=(-107135)) (w:=187160) t421972_421973 t421973_421975
private theorem t421975_421976 : SumOk 7792592 128327 2791 577 192 (-78535) := Fast.checkedFast (by decide +kernel)
private theorem t421976_421977 : SumOk 7792592 128327 2791 769 192 36526 := Fast.checkedFast (by decide +kernel)
private theorem t421975_421977 : SumOk 7792592 128327 2791 577 384 (-42009) := join (v:=7792592) (i:=128327) (s:=2791) (a:=577) (n:=192) (m:=192) (z:=(-78535)) (w:=36526) t421975_421976 t421976_421977
private theorem t421977_421978 : SumOk 7792592 128327 2791 961 192 (-52152) := Fast.checkedFast (by decide +kernel)
private theorem t421978_421979 : SumOk 7792592 128327 2791 1153 192 22979 := Fast.checkedFast (by decide +kernel)
private theorem t421977_421979 : SumOk 7792592 128327 2791 961 384 (-29173) := join (v:=7792592) (i:=128327) (s:=2791) (a:=961) (n:=192) (m:=192) (z:=(-52152)) (w:=22979) t421977_421978 t421978_421979
private theorem t421975_421979 : SumOk 7792592 128327 2791 577 768 (-71182) := join (v:=7792592) (i:=128327) (s:=2791) (a:=577) (n:=384) (m:=384) (z:=(-42009)) (w:=(-29173)) t421975_421977 t421977_421979
private theorem t421972_421979 : SumOk 7792592 128327 2791 1 1344 8843 := join (v:=7792592) (i:=128327) (s:=2791) (a:=1) (n:=576) (m:=768) (z:=80025) (w:=(-71182)) t421972_421975 t421975_421979
private theorem t421979_421980 : SumOk 7792592 128327 2791 1345 192 (-918) := Fast.checkedFast (by decide +kernel)
private theorem t421980_421981 : SumOk 7792592 128327 2791 1537 192 (-13711) := Fast.checkedFast (by decide +kernel)
private theorem t421979_421981 : SumOk 7792592 128327 2791 1345 384 (-14629) := join (v:=7792592) (i:=128327) (s:=2791) (a:=1345) (n:=192) (m:=192) (z:=(-918)) (w:=(-13711)) t421979_421980 t421980_421981
private theorem t421981_421982 : SumOk 7792592 128327 2791 1729 192 2354 := Fast.checkedFast (by decide +kernel)
private theorem t421982_421983 : SumOk 7792592 128327 2791 1921 192 5364 := Fast.checkedFast (by decide +kernel)
private theorem t421981_421983 : SumOk 7792592 128327 2791 1729 384 7718 := join (v:=7792592) (i:=128327) (s:=2791) (a:=1729) (n:=192) (m:=192) (z:=2354) (w:=5364) t421981_421982 t421982_421983
private theorem t421979_421983 : SumOk 7792592 128327 2791 1345 768 (-6911) := join (v:=7792592) (i:=128327) (s:=2791) (a:=1345) (n:=384) (m:=384) (z:=(-14629)) (w:=7718) t421979_421981 t421981_421983
private theorem t421983_421984 : SumOk 7792592 128327 2791 2113 192 365 := Fast.checkedFast (by decide +kernel)
private theorem t421984_421985 : SumOk 7792592 128327 2791 2305 192 1073 := Fast.checkedFast (by decide +kernel)
private theorem t421983_421985 : SumOk 7792592 128327 2791 2113 384 1438 := join (v:=7792592) (i:=128327) (s:=2791) (a:=2113) (n:=192) (m:=192) (z:=365) (w:=1073) t421983_421984 t421984_421985
private theorem t421985_421986 : SumOk 7792592 128327 2791 2497 192 231 := Fast.checkedFast (by decide +kernel)
private theorem t421986_421987 : SumOk 7792592 128327 2791 2689 103 (-3600) := Fast.checkedFast (by decide +kernel)
private theorem t421985_421987 : SumOk 7792592 128327 2791 2497 295 (-3369) := join (v:=7792592) (i:=128327) (s:=2791) (a:=2497) (n:=192) (m:=103) (z:=231) (w:=(-3600)) t421985_421986 t421986_421987
private theorem t421983_421987 : SumOk 7792592 128327 2791 2113 679 (-1931) := join (v:=7792592) (i:=128327) (s:=2791) (a:=2113) (n:=384) (m:=295) (z:=1438) (w:=(-3369)) t421983_421985 t421985_421987
private theorem t421979_421987 : SumOk 7792592 128327 2791 1345 1447 (-8842) := join (v:=7792592) (i:=128327) (s:=2791) (a:=1345) (n:=768) (m:=679) (z:=(-6911)) (w:=(-1931)) t421979_421983 t421983_421987
private theorem t421972_421987 : SumOk 7792592 128327 2791 1 2791 1 := join (v:=7792592) (i:=128327) (s:=2791) (a:=1) (n:=1344) (m:=1447) (z:=8843) (w:=(-8842)) t421972_421979 t421979_421987
public theorem p23 : SumOk 7792592 128327 2791 1 2791 1 := t421972_421987
private theorem t421987_421988 : SumOk 7791863 128339 2791 1 192 (-107156) := Fast.checkedFast (by decide +kernel)
private theorem t421988_421989 : SumOk 7791863 128339 2791 193 192 113242 := Fast.checkedFast (by decide +kernel)
private theorem t421989_421990 : SumOk 7791863 128339 2791 385 192 73909 := Fast.checkedFast (by decide +kernel)
private theorem t421988_421990 : SumOk 7791863 128339 2791 193 384 187151 := join (v:=7791863) (i:=128339) (s:=2791) (a:=193) (n:=192) (m:=192) (z:=113242) (w:=73909) t421988_421989 t421989_421990
private theorem t421987_421990 : SumOk 7791863 128339 2791 1 576 79995 := join (v:=7791863) (i:=128339) (s:=2791) (a:=1) (n:=192) (m:=384) (z:=(-107156)) (w:=187151) t421987_421988 t421988_421990
private theorem t421990_421991 : SumOk 7791863 128339 2791 577 192 (-78520) := Fast.checkedFast (by decide +kernel)
private theorem t421991_421992 : SumOk 7791863 128339 2791 769 192 36540 := Fast.checkedFast (by decide +kernel)
private theorem t421990_421992 : SumOk 7791863 128339 2791 577 384 (-41980) := join (v:=7791863) (i:=128339) (s:=2791) (a:=577) (n:=192) (m:=192) (z:=(-78520)) (w:=36540) t421990_421991 t421991_421992
private theorem t421992_421993 : SumOk 7791863 128339 2791 961 192 (-52146) := Fast.checkedFast (by decide +kernel)
private theorem t421993_421994 : SumOk 7791863 128339 2791 1153 192 22983 := Fast.checkedFast (by decide +kernel)
private theorem t421992_421994 : SumOk 7791863 128339 2791 961 384 (-29163) := join (v:=7791863) (i:=128339) (s:=2791) (a:=961) (n:=192) (m:=192) (z:=(-52146)) (w:=22983) t421992_421993 t421993_421994
private theorem t421990_421994 : SumOk 7791863 128339 2791 577 768 (-71143) := join (v:=7791863) (i:=128339) (s:=2791) (a:=577) (n:=384) (m:=384) (z:=(-41980)) (w:=(-29163)) t421990_421992 t421992_421994
private theorem t421987_421994 : SumOk 7791863 128339 2791 1 1344 8852 := join (v:=7791863) (i:=128339) (s:=2791) (a:=1) (n:=576) (m:=768) (z:=79995) (w:=(-71143)) t421987_421990 t421990_421994
private theorem t421994_421995 : SumOk 7791863 128339 2791 1345 192 (-915) := Fast.checkedFast (by decide +kernel)
private theorem t421995_421996 : SumOk 7791863 128339 2791 1537 192 (-13716) := Fast.checkedFast (by decide +kernel)
private theorem t421994_421996 : SumOk 7791863 128339 2791 1345 384 (-14631) := join (v:=7791863) (i:=128339) (s:=2791) (a:=1345) (n:=192) (m:=192) (z:=(-915)) (w:=(-13716)) t421994_421995 t421995_421996
private theorem t421996_421997 : SumOk 7791863 128339 2791 1729 192 2342 := Fast.checkedFast (by decide +kernel)
private theorem t421997_421998 : SumOk 7791863 128339 2791 1921 192 5366 := Fast.checkedFast (by decide +kernel)
private theorem t421996_421998 : SumOk 7791863 128339 2791 1729 384 7708 := join (v:=7791863) (i:=128339) (s:=2791) (a:=1729) (n:=192) (m:=192) (z:=2342) (w:=5366) t421996_421997 t421997_421998
private theorem t421994_421998 : SumOk 7791863 128339 2791 1345 768 (-6923) := join (v:=7791863) (i:=128339) (s:=2791) (a:=1345) (n:=384) (m:=384) (z:=(-14631)) (w:=7708) t421994_421996 t421996_421998
private theorem t421998_421999 : SumOk 7791863 128339 2791 2113 192 378 := Fast.checkedFast (by decide +kernel)
private theorem t421999_422000 : SumOk 7791863 128339 2791 2305 192 1070 := Fast.checkedFast (by decide +kernel)
private theorem t421998_422000 : SumOk 7791863 128339 2791 2113 384 1448 := join (v:=7791863) (i:=128339) (s:=2791) (a:=2113) (n:=192) (m:=192) (z:=378) (w:=1070) t421998_421999 t421999_422000
private theorem t422000_422001 : SumOk 7791863 128339 2791 2497 192 218 := Fast.checkedFast (by decide +kernel)
private theorem t422001_422002 : SumOk 7791863 128339 2791 2689 103 (-3594) := Fast.checkedFast (by decide +kernel)
private theorem t422000_422002 : SumOk 7791863 128339 2791 2497 295 (-3376) := join (v:=7791863) (i:=128339) (s:=2791) (a:=2497) (n:=192) (m:=103) (z:=218) (w:=(-3594)) t422000_422001 t422001_422002
private theorem t421998_422002 : SumOk 7791863 128339 2791 2113 679 (-1928) := join (v:=7791863) (i:=128339) (s:=2791) (a:=2113) (n:=384) (m:=295) (z:=1448) (w:=(-3376)) t421998_422000 t422000_422002
private theorem t421994_422002 : SumOk 7791863 128339 2791 1345 1447 (-8851) := join (v:=7791863) (i:=128339) (s:=2791) (a:=1345) (n:=768) (m:=679) (z:=(-6923)) (w:=(-1928)) t421994_421998 t421998_422002
private theorem t421987_422002 : SumOk 7791863 128339 2791 1 2791 1 := join (v:=7791863) (i:=128339) (s:=2791) (a:=1) (n:=1344) (m:=1447) (z:=8852) (w:=(-8851)) t421987_421994 t421994_422002
public theorem p24 : SumOk 7791863 128339 2791 1 2791 1 := t421987_422002
private theorem t422002_422003 : SumOk 7791742 128341 2791 1 192 (-107145) := Fast.checkedFast (by decide +kernel)
private theorem t422003_422004 : SumOk 7791742 128341 2791 193 192 113233 := Fast.checkedFast (by decide +kernel)
private theorem t422004_422005 : SumOk 7791742 128341 2791 385 192 73912 := Fast.checkedFast (by decide +kernel)
private theorem t422003_422005 : SumOk 7791742 128341 2791 193 384 187145 := join (v:=7791742) (i:=128341) (s:=2791) (a:=193) (n:=192) (m:=192) (z:=113233) (w:=73912) t422003_422004 t422004_422005
private theorem t422002_422005 : SumOk 7791742 128341 2791 1 576 80000 := join (v:=7791742) (i:=128341) (s:=2791) (a:=1) (n:=192) (m:=384) (z:=(-107145)) (w:=187145) t422002_422003 t422003_422005
private theorem t422005_422006 : SumOk 7791742 128341 2791 577 192 (-78515) := Fast.checkedFast (by decide +kernel)
private theorem t422006_422007 : SumOk 7791742 128341 2791 769 192 36536 := Fast.checkedFast (by decide +kernel)
private theorem t422005_422007 : SumOk 7791742 128341 2791 577 384 (-41979) := join (v:=7791742) (i:=128341) (s:=2791) (a:=577) (n:=192) (m:=192) (z:=(-78515)) (w:=36536) t422005_422006 t422006_422007
private theorem t422007_422008 : SumOk 7791742 128341 2791 961 192 (-52146) := Fast.checkedFast (by decide +kernel)
private theorem t422008_422009 : SumOk 7791742 128341 2791 1153 192 22985 := Fast.checkedFast (by decide +kernel)
private theorem t422007_422009 : SumOk 7791742 128341 2791 961 384 (-29161) := join (v:=7791742) (i:=128341) (s:=2791) (a:=961) (n:=192) (m:=192) (z:=(-52146)) (w:=22985) t422007_422008 t422008_422009
private theorem t422005_422009 : SumOk 7791742 128341 2791 577 768 (-71140) := join (v:=7791742) (i:=128341) (s:=2791) (a:=577) (n:=384) (m:=384) (z:=(-41979)) (w:=(-29161)) t422005_422007 t422007_422009
private theorem t422002_422009 : SumOk 7791742 128341 2791 1 1344 8860 := join (v:=7791742) (i:=128341) (s:=2791) (a:=1) (n:=576) (m:=768) (z:=80000) (w:=(-71140)) t422002_422005 t422005_422009
private theorem t422009_422010 : SumOk 7791742 128341 2791 1345 192 (-917) := Fast.checkedFast (by decide +kernel)
private theorem t422010_422011 : SumOk 7791742 128341 2791 1537 192 (-13716) := Fast.checkedFast (by decide +kernel)
private theorem t422011_422012 : SumOk 7791742 128341 2791 1729 192 2340 := Fast.checkedFast (by decide +kernel)
private theorem t422010_422012 : SumOk 7791742 128341 2791 1537 384 (-11376) := join (v:=7791742) (i:=128341) (s:=2791) (a:=1537) (n:=192) (m:=192) (z:=(-13716)) (w:=2340) t422010_422011 t422011_422012
private theorem t422009_422012 : SumOk 7791742 128341 2791 1345 576 (-12293) := join (v:=7791742) (i:=128341) (s:=2791) (a:=1345) (n:=192) (m:=384) (z:=(-917)) (w:=(-11376)) t422009_422010 t422010_422012
private theorem t422012_422013 : SumOk 7791742 128341 2791 1921 192 5364 := Fast.checkedFast (by decide +kernel)
private theorem t422013_422014 : SumOk 7791742 128341 2791 2113 192 376 := Fast.checkedFast (by decide +kernel)
private theorem t422012_422014 : SumOk 7791742 128341 2791 1921 384 5740 := join (v:=7791742) (i:=128341) (s:=2791) (a:=1921) (n:=192) (m:=192) (z:=5364) (w:=376) t422012_422013 t422013_422014
private theorem t422014_422015 : SumOk 7791742 128341 2791 2305 192 1067 := Fast.checkedFast (by decide +kernel)
private theorem t422015_422016 : SumOk 7791742 128341 2791 2497 192 219 := Fast.checkedFast (by decide +kernel)
private theorem t422014_422016 : SumOk 7791742 128341 2791 2305 384 1286 := join (v:=7791742) (i:=128341) (s:=2791) (a:=2305) (n:=192) (m:=192) (z:=1067) (w:=219) t422014_422015 t422015_422016
private theorem t422012_422016 : SumOk 7791742 128341 2791 1921 768 7026 := join (v:=7791742) (i:=128341) (s:=2791) (a:=1921) (n:=384) (m:=384) (z:=5740) (w:=1286) t422012_422014 t422014_422016
private theorem t422009_422016 : SumOk 7791742 128341 2791 1345 1344 (-5267) := join (v:=7791742) (i:=128341) (s:=2791) (a:=1345) (n:=576) (m:=768) (z:=(-12293)) (w:=7026) t422009_422012 t422012_422016
private theorem t422002_422016 : SumOk 7791742 128341 2791 1 2688 3593 := join (v:=7791742) (i:=128341) (s:=2791) (a:=1) (n:=1344) (m:=1344) (z:=8860) (w:=(-5267)) t422002_422009 t422009_422016
public theorem p25 : SumOk 7791742 128341 2791 1 2688 3593 := t422002_422016
end ButheNumeric.SparseBlock1098
