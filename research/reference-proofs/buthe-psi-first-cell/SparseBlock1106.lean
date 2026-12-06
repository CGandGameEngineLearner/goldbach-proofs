module
public import FastNumeric
namespace ButheNumeric.SparseBlock1106
private theorem t424704_424705 : SumOk 7670535 130369 2769 385 192 72433 := Fast.checkedFast (by decide +kernel)
private theorem t424705_424706 : SumOk 7670535 130369 2769 577 192 (-77304) := Fast.checkedFast (by decide +kernel)
private theorem t424706_424707 : SumOk 7670535 130369 2769 769 192 36161 := Fast.checkedFast (by decide +kernel)
private theorem t424705_424707 : SumOk 7670535 130369 2769 577 384 (-41143) := join (v:=7670535) (i:=130369) (s:=2769) (a:=577) (n:=192) (m:=192) (z:=(-77304)) (w:=36161) t424705_424706 t424706_424707
private theorem t424704_424707 : SumOk 7670535 130369 2769 385 576 31290 := join (v:=7670535) (i:=130369) (s:=2769) (a:=385) (n:=192) (m:=384) (z:=72433) (w:=(-41143)) t424704_424705 t424705_424707
private theorem t424707_424708 : SumOk 7670535 130369 2769 961 192 (-51494) := Fast.checkedFast (by decide +kernel)
private theorem t424708_424709 : SumOk 7670535 130369 2769 1153 192 22868 := Fast.checkedFast (by decide +kernel)
private theorem t424709_424710 : SumOk 7670535 130369 2769 1345 192 (-1006) := Fast.checkedFast (by decide +kernel)
private theorem t424708_424710 : SumOk 7670535 130369 2769 1153 384 21862 := join (v:=7670535) (i:=130369) (s:=2769) (a:=1153) (n:=192) (m:=192) (z:=22868) (w:=(-1006)) t424708_424709 t424709_424710
private theorem t424707_424710 : SumOk 7670535 130369 2769 961 576 (-29632) := join (v:=7670535) (i:=130369) (s:=2769) (a:=961) (n:=192) (m:=384) (z:=(-51494)) (w:=21862) t424707_424708 t424708_424710
private theorem t424704_424710 : SumOk 7670535 130369 2769 385 1152 1658 := join (v:=7670535) (i:=130369) (s:=2769) (a:=385) (n:=576) (m:=576) (z:=31290) (w:=(-29632)) t424704_424707 t424707_424710
private theorem t424710_424711 : SumOk 7670535 130369 2769 1537 192 (-13512) := Fast.checkedFast (by decide +kernel)
private theorem t424711_424712 : SumOk 7670535 130369 2769 1729 192 2050 := Fast.checkedFast (by decide +kernel)
private theorem t424712_424713 : SumOk 7670535 130369 2769 1921 192 5357 := Fast.checkedFast (by decide +kernel)
private theorem t424711_424713 : SumOk 7670535 130369 2769 1729 384 7407 := join (v:=7670535) (i:=130369) (s:=2769) (a:=1729) (n:=192) (m:=192) (z:=2050) (w:=5357) t424711_424712 t424712_424713
private theorem t424710_424713 : SumOk 7670535 130369 2769 1537 576 (-6105) := join (v:=7670535) (i:=130369) (s:=2769) (a:=1537) (n:=192) (m:=384) (z:=(-13512)) (w:=7407) t424710_424711 t424711_424713
private theorem t424713_424714 : SumOk 7670535 130369 2769 2113 192 1177 := Fast.checkedFast (by decide +kernel)
private theorem t424714_424715 : SumOk 7670535 130369 2769 2305 192 536 := Fast.checkedFast (by decide +kernel)
private theorem t424713_424715 : SumOk 7670535 130369 2769 2113 384 1713 := join (v:=7670535) (i:=130369) (s:=2769) (a:=2113) (n:=192) (m:=192) (z:=1177) (w:=536) t424713_424714 t424714_424715
private theorem t424715_424716 : SumOk 7670535 130369 2769 2497 192 (-732) := Fast.checkedFast (by decide +kernel)
private theorem t424716_424717 : SumOk 7670535 130369 2769 2689 81 (-2691) := Fast.checkedFast (by decide +kernel)
private theorem t424715_424717 : SumOk 7670535 130369 2769 2497 273 (-3423) := join (v:=7670535) (i:=130369) (s:=2769) (a:=2497) (n:=192) (m:=81) (z:=(-732)) (w:=(-2691)) t424715_424716 t424716_424717
private theorem t424713_424717 : SumOk 7670535 130369 2769 2113 657 (-1710) := join (v:=7670535) (i:=130369) (s:=2769) (a:=2113) (n:=384) (m:=273) (z:=1713) (w:=(-3423)) t424713_424715 t424715_424717
private theorem t424710_424717 : SumOk 7670535 130369 2769 1537 1233 (-7815) := join (v:=7670535) (i:=130369) (s:=2769) (a:=1537) (n:=576) (m:=657) (z:=(-6105)) (w:=(-1710)) t424710_424713 t424713_424717
private theorem t424704_424717 : SumOk 7670535 130369 2769 385 2385 (-6157) := join (v:=7670535) (i:=130369) (s:=2769) (a:=385) (n:=1152) (m:=1233) (z:=1658) (w:=(-7815)) t424704_424710 t424710_424717
public theorem p0 : SumOk 7670535 130369 2769 385 2385 (-6157) := t424704_424717
private theorem t424717_424718 : SumOk 7669946 130379 2769 1 192 (-105415) := Fast.checkedFast (by decide +kernel)
private theorem t424718_424719 : SumOk 7669946 130379 2769 193 192 111579 := Fast.checkedFast (by decide +kernel)
private theorem t424719_424720 : SumOk 7669946 130379 2769 385 192 72431 := Fast.checkedFast (by decide +kernel)
private theorem t424718_424720 : SumOk 7669946 130379 2769 193 384 184010 := join (v:=7669946) (i:=130379) (s:=2769) (a:=193) (n:=192) (m:=192) (z:=111579) (w:=72431) t424718_424719 t424719_424720
private theorem t424717_424720 : SumOk 7669946 130379 2769 1 576 78595 := join (v:=7669946) (i:=130379) (s:=2769) (a:=1) (n:=192) (m:=384) (z:=(-105415)) (w:=184010) t424717_424718 t424718_424720
private theorem t424720_424721 : SumOk 7669946 130379 2769 577 192 (-77307) := Fast.checkedFast (by decide +kernel)
private theorem t424721_424722 : SumOk 7669946 130379 2769 769 192 36159 := Fast.checkedFast (by decide +kernel)
private theorem t424720_424722 : SumOk 7669946 130379 2769 577 384 (-41148) := join (v:=7669946) (i:=130379) (s:=2769) (a:=577) (n:=192) (m:=192) (z:=(-77307)) (w:=36159) t424720_424721 t424721_424722
private theorem t424722_424723 : SumOk 7669946 130379 2769 961 192 (-51491) := Fast.checkedFast (by decide +kernel)
private theorem t424723_424724 : SumOk 7669946 130379 2769 1153 192 22866 := Fast.checkedFast (by decide +kernel)
private theorem t424722_424724 : SumOk 7669946 130379 2769 961 384 (-28625) := join (v:=7669946) (i:=130379) (s:=2769) (a:=961) (n:=192) (m:=192) (z:=(-51491)) (w:=22866) t424722_424723 t424723_424724
private theorem t424720_424724 : SumOk 7669946 130379 2769 577 768 (-69773) := join (v:=7669946) (i:=130379) (s:=2769) (a:=577) (n:=384) (m:=384) (z:=(-41148)) (w:=(-28625)) t424720_424722 t424722_424724
private theorem t424717_424724 : SumOk 7669946 130379 2769 1 1344 8822 := join (v:=7669946) (i:=130379) (s:=2769) (a:=1) (n:=576) (m:=768) (z:=78595) (w:=(-69773)) t424717_424720 t424720_424724
private theorem t424724_424725 : SumOk 7669946 130379 2769 1345 192 (-1013) := Fast.checkedFast (by decide +kernel)
private theorem t424725_424726 : SumOk 7669946 130379 2769 1537 192 (-13513) := Fast.checkedFast (by decide +kernel)
private theorem t424724_424726 : SumOk 7669946 130379 2769 1345 384 (-14526) := join (v:=7669946) (i:=130379) (s:=2769) (a:=1345) (n:=192) (m:=192) (z:=(-1013)) (w:=(-13513)) t424724_424725 t424725_424726
private theorem t424726_424727 : SumOk 7669946 130379 2769 1729 192 2052 := Fast.checkedFast (by decide +kernel)
private theorem t424727_424728 : SumOk 7669946 130379 2769 1921 192 5351 := Fast.checkedFast (by decide +kernel)
private theorem t424726_424728 : SumOk 7669946 130379 2769 1729 384 7403 := join (v:=7669946) (i:=130379) (s:=2769) (a:=1729) (n:=192) (m:=192) (z:=2052) (w:=5351) t424726_424727 t424727_424728
private theorem t424724_424728 : SumOk 7669946 130379 2769 1345 768 (-7123) := join (v:=7669946) (i:=130379) (s:=2769) (a:=1345) (n:=384) (m:=384) (z:=(-14526)) (w:=7403) t424724_424726 t424726_424728
private theorem t424728_424729 : SumOk 7669946 130379 2769 2113 192 1181 := Fast.checkedFast (by decide +kernel)
private theorem t424729_424730 : SumOk 7669946 130379 2769 2305 192 545 := Fast.checkedFast (by decide +kernel)
private theorem t424728_424730 : SumOk 7669946 130379 2769 2113 384 1726 := join (v:=7669946) (i:=130379) (s:=2769) (a:=2113) (n:=192) (m:=192) (z:=1181) (w:=545) t424728_424729 t424729_424730
private theorem t424730_424731 : SumOk 7669946 130379 2769 2497 192 (-740) := Fast.checkedFast (by decide +kernel)
private theorem t424731_424732 : SumOk 7669946 130379 2769 2689 81 (-2684) := Fast.checkedFast (by decide +kernel)
private theorem t424730_424732 : SumOk 7669946 130379 2769 2497 273 (-3424) := join (v:=7669946) (i:=130379) (s:=2769) (a:=2497) (n:=192) (m:=81) (z:=(-740)) (w:=(-2684)) t424730_424731 t424731_424732
private theorem t424728_424732 : SumOk 7669946 130379 2769 2113 657 (-1698) := join (v:=7669946) (i:=130379) (s:=2769) (a:=2113) (n:=384) (m:=273) (z:=1726) (w:=(-3424)) t424728_424730 t424730_424732
private theorem t424724_424732 : SumOk 7669946 130379 2769 1345 1425 (-8821) := join (v:=7669946) (i:=130379) (s:=2769) (a:=1345) (n:=768) (m:=657) (z:=(-7123)) (w:=(-1698)) t424724_424728 t424728_424732
private theorem t424717_424732 : SumOk 7669946 130379 2769 1 2769 1 := join (v:=7669946) (i:=130379) (s:=2769) (a:=1) (n:=1344) (m:=1425) (z:=8822) (w:=(-8821)) t424717_424724 t424724_424732
public theorem p1 : SumOk 7669946 130379 2769 1 2769 1 := t424717_424732
private theorem t424732_424733 : SumOk 7668770 130399 2769 1 192 (-105397) := Fast.checkedFast (by decide +kernel)
private theorem t424733_424734 : SumOk 7668770 130399 2769 193 192 111594 := Fast.checkedFast (by decide +kernel)
private theorem t424734_424735 : SumOk 7668770 130399 2769 385 192 72409 := Fast.checkedFast (by decide +kernel)
private theorem t424733_424735 : SumOk 7668770 130399 2769 193 384 184003 := join (v:=7668770) (i:=130399) (s:=2769) (a:=193) (n:=192) (m:=192) (z:=111594) (w:=72409) t424733_424734 t424734_424735
private theorem t424732_424735 : SumOk 7668770 130399 2769 1 576 78606 := join (v:=7668770) (i:=130399) (s:=2769) (a:=1) (n:=192) (m:=384) (z:=(-105397)) (w:=184003) t424732_424733 t424733_424735
private theorem t424735_424736 : SumOk 7668770 130399 2769 577 192 (-77295) := Fast.checkedFast (by decide +kernel)
private theorem t424736_424737 : SumOk 7668770 130399 2769 769 192 36143 := Fast.checkedFast (by decide +kernel)
private theorem t424735_424737 : SumOk 7668770 130399 2769 577 384 (-41152) := join (v:=7668770) (i:=130399) (s:=2769) (a:=577) (n:=192) (m:=192) (z:=(-77295)) (w:=36143) t424735_424736 t424736_424737
private theorem t424737_424738 : SumOk 7668770 130399 2769 961 192 (-51505) := Fast.checkedFast (by decide +kernel)
private theorem t424738_424739 : SumOk 7668770 130399 2769 1153 192 22861 := Fast.checkedFast (by decide +kernel)
private theorem t424737_424739 : SumOk 7668770 130399 2769 961 384 (-28644) := join (v:=7668770) (i:=130399) (s:=2769) (a:=961) (n:=192) (m:=192) (z:=(-51505)) (w:=22861) t424737_424738 t424738_424739
private theorem t424735_424739 : SumOk 7668770 130399 2769 577 768 (-69796) := join (v:=7668770) (i:=130399) (s:=2769) (a:=577) (n:=384) (m:=384) (z:=(-41152)) (w:=(-28644)) t424735_424737 t424737_424739
private theorem t424732_424739 : SumOk 7668770 130399 2769 1 1344 8810 := join (v:=7668770) (i:=130399) (s:=2769) (a:=1) (n:=576) (m:=768) (z:=78606) (w:=(-69796)) t424732_424735 t424735_424739
private theorem t424739_424740 : SumOk 7668770 130399 2769 1345 192 (-1024) := Fast.checkedFast (by decide +kernel)
private theorem t424740_424741 : SumOk 7668770 130399 2769 1537 192 (-13502) := Fast.checkedFast (by decide +kernel)
private theorem t424739_424741 : SumOk 7668770 130399 2769 1345 384 (-14526) := join (v:=7668770) (i:=130399) (s:=2769) (a:=1345) (n:=192) (m:=192) (z:=(-1024)) (w:=(-13502)) t424739_424740 t424740_424741
private theorem t424741_424742 : SumOk 7668770 130399 2769 1729 192 2039 := Fast.checkedFast (by decide +kernel)
private theorem t424742_424743 : SumOk 7668770 130399 2769 1921 192 5359 := Fast.checkedFast (by decide +kernel)
private theorem t424741_424743 : SumOk 7668770 130399 2769 1729 384 7398 := join (v:=7668770) (i:=130399) (s:=2769) (a:=1729) (n:=192) (m:=192) (z:=2039) (w:=5359) t424741_424742 t424742_424743
private theorem t424739_424743 : SumOk 7668770 130399 2769 1345 768 (-7128) := join (v:=7668770) (i:=130399) (s:=2769) (a:=1345) (n:=384) (m:=384) (z:=(-14526)) (w:=7398) t424739_424741 t424741_424743
private theorem t424743_424744 : SumOk 7668770 130399 2769 2113 192 1195 := Fast.checkedFast (by decide +kernel)
private theorem t424744_424745 : SumOk 7668770 130399 2769 2305 192 543 := Fast.checkedFast (by decide +kernel)
private theorem t424743_424745 : SumOk 7668770 130399 2769 2113 384 1738 := join (v:=7668770) (i:=130399) (s:=2769) (a:=2113) (n:=192) (m:=192) (z:=1195) (w:=543) t424743_424744 t424744_424745
private theorem t424745_424746 : SumOk 7668770 130399 2769 2497 192 (-757) := Fast.checkedFast (by decide +kernel)
private theorem t424746_424747 : SumOk 7668770 130399 2769 2689 81 (-2662) := Fast.checkedFast (by decide +kernel)
private theorem t424745_424747 : SumOk 7668770 130399 2769 2497 273 (-3419) := join (v:=7668770) (i:=130399) (s:=2769) (a:=2497) (n:=192) (m:=81) (z:=(-757)) (w:=(-2662)) t424745_424746 t424746_424747
private theorem t424743_424747 : SumOk 7668770 130399 2769 2113 657 (-1681) := join (v:=7668770) (i:=130399) (s:=2769) (a:=2113) (n:=384) (m:=273) (z:=1738) (w:=(-3419)) t424743_424745 t424745_424747
private theorem t424739_424747 : SumOk 7668770 130399 2769 1345 1425 (-8809) := join (v:=7668770) (i:=130399) (s:=2769) (a:=1345) (n:=768) (m:=657) (z:=(-7128)) (w:=(-1681)) t424739_424743 t424743_424747
private theorem t424732_424747 : SumOk 7668770 130399 2769 1 2769 1 := join (v:=7668770) (i:=130399) (s:=2769) (a:=1) (n:=1344) (m:=1425) (z:=8810) (w:=(-8809)) t424732_424739 t424739_424747
public theorem p2 : SumOk 7668770 130399 2769 1 2769 1 := t424732_424747
private theorem t424747_424748 : SumOk 7668182 130409 2769 1 192 (-105394) := Fast.checkedFast (by decide +kernel)
private theorem t424748_424749 : SumOk 7668182 130409 2769 193 192 111582 := Fast.checkedFast (by decide +kernel)
private theorem t424749_424750 : SumOk 7668182 130409 2769 385 192 72385 := Fast.checkedFast (by decide +kernel)
private theorem t424748_424750 : SumOk 7668182 130409 2769 193 384 183967 := join (v:=7668182) (i:=130409) (s:=2769) (a:=193) (n:=192) (m:=192) (z:=111582) (w:=72385) t424748_424749 t424749_424750
private theorem t424747_424750 : SumOk 7668182 130409 2769 1 576 78573 := join (v:=7668182) (i:=130409) (s:=2769) (a:=1) (n:=192) (m:=384) (z:=(-105394)) (w:=183967) t424747_424748 t424748_424750
private theorem t424750_424751 : SumOk 7668182 130409 2769 577 192 (-77295) := Fast.checkedFast (by decide +kernel)
private theorem t424751_424752 : SumOk 7668182 130409 2769 769 192 36150 := Fast.checkedFast (by decide +kernel)
private theorem t424750_424752 : SumOk 7668182 130409 2769 577 384 (-41145) := join (v:=7668182) (i:=130409) (s:=2769) (a:=577) (n:=192) (m:=192) (z:=(-77295)) (w:=36150) t424750_424751 t424751_424752
private theorem t424752_424753 : SumOk 7668182 130409 2769 961 192 (-51494) := Fast.checkedFast (by decide +kernel)
private theorem t424753_424754 : SumOk 7668182 130409 2769 1153 192 22869 := Fast.checkedFast (by decide +kernel)
private theorem t424752_424754 : SumOk 7668182 130409 2769 961 384 (-28625) := join (v:=7668182) (i:=130409) (s:=2769) (a:=961) (n:=192) (m:=192) (z:=(-51494)) (w:=22869) t424752_424753 t424753_424754
private theorem t424750_424754 : SumOk 7668182 130409 2769 577 768 (-69770) := join (v:=7668182) (i:=130409) (s:=2769) (a:=577) (n:=384) (m:=384) (z:=(-41145)) (w:=(-28625)) t424750_424752 t424752_424754
private theorem t424747_424754 : SumOk 7668182 130409 2769 1 1344 8803 := join (v:=7668182) (i:=130409) (s:=2769) (a:=1) (n:=576) (m:=768) (z:=78573) (w:=(-69770)) t424747_424750 t424750_424754
private theorem t424754_424755 : SumOk 7668182 130409 2769 1345 192 (-1018) := Fast.checkedFast (by decide +kernel)
private theorem t424755_424756 : SumOk 7668182 130409 2769 1537 192 (-13504) := Fast.checkedFast (by decide +kernel)
private theorem t424754_424756 : SumOk 7668182 130409 2769 1345 384 (-14522) := join (v:=7668182) (i:=130409) (s:=2769) (a:=1345) (n:=192) (m:=192) (z:=(-1018)) (w:=(-13504)) t424754_424755 t424755_424756
private theorem t424756_424757 : SumOk 7668182 130409 2769 1729 192 2050 := Fast.checkedFast (by decide +kernel)
private theorem t424757_424758 : SumOk 7668182 130409 2769 1921 192 5355 := Fast.checkedFast (by decide +kernel)
private theorem t424756_424758 : SumOk 7668182 130409 2769 1729 384 7405 := join (v:=7668182) (i:=130409) (s:=2769) (a:=1729) (n:=192) (m:=192) (z:=2050) (w:=5355) t424756_424757 t424757_424758
private theorem t424754_424758 : SumOk 7668182 130409 2769 1345 768 (-7117) := join (v:=7668182) (i:=130409) (s:=2769) (a:=1345) (n:=384) (m:=384) (z:=(-14522)) (w:=7405) t424754_424756 t424756_424758
private theorem t424758_424759 : SumOk 7668182 130409 2769 2113 192 1193 := Fast.checkedFast (by decide +kernel)
private theorem t424759_424760 : SumOk 7668182 130409 2769 2305 192 535 := Fast.checkedFast (by decide +kernel)
private theorem t424758_424760 : SumOk 7668182 130409 2769 2113 384 1728 := join (v:=7668182) (i:=130409) (s:=2769) (a:=2113) (n:=192) (m:=192) (z:=1193) (w:=535) t424758_424759 t424759_424760
private theorem t424760_424761 : SumOk 7668182 130409 2769 2497 192 (-754) := Fast.checkedFast (by decide +kernel)
private theorem t424761_424762 : SumOk 7668182 130409 2769 2689 81 (-2659) := Fast.checkedFast (by decide +kernel)
private theorem t424760_424762 : SumOk 7668182 130409 2769 2497 273 (-3413) := join (v:=7668182) (i:=130409) (s:=2769) (a:=2497) (n:=192) (m:=81) (z:=(-754)) (w:=(-2659)) t424760_424761 t424761_424762
private theorem t424758_424762 : SumOk 7668182 130409 2769 2113 657 (-1685) := join (v:=7668182) (i:=130409) (s:=2769) (a:=2113) (n:=384) (m:=273) (z:=1728) (w:=(-3413)) t424758_424760 t424760_424762
private theorem t424754_424762 : SumOk 7668182 130409 2769 1345 1425 (-8802) := join (v:=7668182) (i:=130409) (s:=2769) (a:=1345) (n:=768) (m:=657) (z:=(-7117)) (w:=(-1685)) t424754_424758 t424758_424762
private theorem t424747_424762 : SumOk 7668182 130409 2769 1 2769 1 := join (v:=7668182) (i:=130409) (s:=2769) (a:=1) (n:=1344) (m:=1425) (z:=8803) (w:=(-8802)) t424747_424754 t424754_424762
public theorem p3 : SumOk 7668182 130409 2769 1 2769 1 := t424747_424762
private theorem t424762_424763 : SumOk 7668064 130411 2769 1 192 (-105391) := Fast.checkedFast (by decide +kernel)
private theorem t424763_424764 : SumOk 7668064 130411 2769 193 192 111582 := Fast.checkedFast (by decide +kernel)
private theorem t424764_424765 : SumOk 7668064 130411 2769 385 192 72383 := Fast.checkedFast (by decide +kernel)
private theorem t424763_424765 : SumOk 7668064 130411 2769 193 384 183965 := join (v:=7668064) (i:=130411) (s:=2769) (a:=193) (n:=192) (m:=192) (z:=111582) (w:=72383) t424763_424764 t424764_424765
private theorem t424762_424765 : SumOk 7668064 130411 2769 1 576 78574 := join (v:=7668064) (i:=130411) (s:=2769) (a:=1) (n:=192) (m:=384) (z:=(-105391)) (w:=183965) t424762_424763 t424763_424765
private theorem t424765_424766 : SumOk 7668064 130411 2769 577 192 (-77288) := Fast.checkedFast (by decide +kernel)
private theorem t424766_424767 : SumOk 7668064 130411 2769 769 192 36150 := Fast.checkedFast (by decide +kernel)
private theorem t424765_424767 : SumOk 7668064 130411 2769 577 384 (-41138) := join (v:=7668064) (i:=130411) (s:=2769) (a:=577) (n:=192) (m:=192) (z:=(-77288)) (w:=36150) t424765_424766 t424766_424767
private theorem t424767_424768 : SumOk 7668064 130411 2769 961 192 (-51492) := Fast.checkedFast (by decide +kernel)
private theorem t424768_424769 : SumOk 7668064 130411 2769 1153 192 22874 := Fast.checkedFast (by decide +kernel)
private theorem t424767_424769 : SumOk 7668064 130411 2769 961 384 (-28618) := join (v:=7668064) (i:=130411) (s:=2769) (a:=961) (n:=192) (m:=192) (z:=(-51492)) (w:=22874) t424767_424768 t424768_424769
private theorem t424765_424769 : SumOk 7668064 130411 2769 577 768 (-69756) := join (v:=7668064) (i:=130411) (s:=2769) (a:=577) (n:=384) (m:=384) (z:=(-41138)) (w:=(-28618)) t424765_424767 t424767_424769
private theorem t424762_424769 : SumOk 7668064 130411 2769 1 1344 8818 := join (v:=7668064) (i:=130411) (s:=2769) (a:=1) (n:=576) (m:=768) (z:=78574) (w:=(-69756)) t424762_424765 t424765_424769
private theorem t424769_424770 : SumOk 7668064 130411 2769 1345 192 (-1015) := Fast.checkedFast (by decide +kernel)
private theorem t424770_424771 : SumOk 7668064 130411 2769 1537 192 (-13506) := Fast.checkedFast (by decide +kernel)
private theorem t424769_424771 : SumOk 7668064 130411 2769 1345 384 (-14521) := join (v:=7668064) (i:=130411) (s:=2769) (a:=1345) (n:=192) (m:=192) (z:=(-1015)) (w:=(-13506)) t424769_424770 t424770_424771
private theorem t424771_424772 : SumOk 7668064 130411 2769 1729 192 2051 := Fast.checkedFast (by decide +kernel)
private theorem t424772_424773 : SumOk 7668064 130411 2769 1921 192 5356 := Fast.checkedFast (by decide +kernel)
private theorem t424771_424773 : SumOk 7668064 130411 2769 1729 384 7407 := join (v:=7668064) (i:=130411) (s:=2769) (a:=1729) (n:=192) (m:=192) (z:=2051) (w:=5356) t424771_424772 t424772_424773
private theorem t424769_424773 : SumOk 7668064 130411 2769 1345 768 (-7114) := join (v:=7668064) (i:=130411) (s:=2769) (a:=1345) (n:=384) (m:=384) (z:=(-14521)) (w:=7407) t424769_424771 t424771_424773
private theorem t424773_424774 : SumOk 7668064 130411 2769 2113 192 1192 := Fast.checkedFast (by decide +kernel)
private theorem t424774_424775 : SumOk 7668064 130411 2769 2305 192 529 := Fast.checkedFast (by decide +kernel)
private theorem t424773_424775 : SumOk 7668064 130411 2769 2113 384 1721 := join (v:=7668064) (i:=130411) (s:=2769) (a:=2113) (n:=192) (m:=192) (z:=1192) (w:=529) t424773_424774 t424774_424775
private theorem t424775_424776 : SumOk 7668064 130411 2769 2497 192 (-762) := Fast.checkedFast (by decide +kernel)
private theorem t424776_424777 : SumOk 7668064 130411 2769 2689 81 (-2662) := Fast.checkedFast (by decide +kernel)
private theorem t424775_424777 : SumOk 7668064 130411 2769 2497 273 (-3424) := join (v:=7668064) (i:=130411) (s:=2769) (a:=2497) (n:=192) (m:=81) (z:=(-762)) (w:=(-2662)) t424775_424776 t424776_424777
private theorem t424773_424777 : SumOk 7668064 130411 2769 2113 657 (-1703) := join (v:=7668064) (i:=130411) (s:=2769) (a:=2113) (n:=384) (m:=273) (z:=1721) (w:=(-3424)) t424773_424775 t424775_424777
private theorem t424769_424777 : SumOk 7668064 130411 2769 1345 1425 (-8817) := join (v:=7668064) (i:=130411) (s:=2769) (a:=1345) (n:=768) (m:=657) (z:=(-7114)) (w:=(-1703)) t424769_424773 t424773_424777
private theorem t424762_424777 : SumOk 7668064 130411 2769 1 2769 1 := join (v:=7668064) (i:=130411) (s:=2769) (a:=1) (n:=1344) (m:=1425) (z:=8818) (w:=(-8817)) t424762_424769 t424769_424777
public theorem p4 : SumOk 7668064 130411 2769 1 2769 1 := t424762_424777
private theorem t424777_424778 : SumOk 7667359 130423 2768 1 192 (-105364) := Fast.checkedFast (by decide +kernel)
private theorem t424778_424779 : SumOk 7667359 130423 2768 193 192 111562 := Fast.checkedFast (by decide +kernel)
private theorem t424779_424780 : SumOk 7667359 130423 2768 385 192 72385 := Fast.checkedFast (by decide +kernel)
private theorem t424778_424780 : SumOk 7667359 130423 2768 193 384 183947 := join (v:=7667359) (i:=130423) (s:=2768) (a:=193) (n:=192) (m:=192) (z:=111562) (w:=72385) t424778_424779 t424779_424780
private theorem t424777_424780 : SumOk 7667359 130423 2768 1 576 78583 := join (v:=7667359) (i:=130423) (s:=2768) (a:=1) (n:=192) (m:=384) (z:=(-105364)) (w:=183947) t424777_424778 t424778_424780
private theorem t424780_424781 : SumOk 7667359 130423 2768 577 192 (-77291) := Fast.checkedFast (by decide +kernel)
private theorem t424781_424782 : SumOk 7667359 130423 2768 769 192 36164 := Fast.checkedFast (by decide +kernel)
private theorem t424780_424782 : SumOk 7667359 130423 2768 577 384 (-41127) := join (v:=7667359) (i:=130423) (s:=2768) (a:=577) (n:=192) (m:=192) (z:=(-77291)) (w:=36164) t424780_424781 t424781_424782
private theorem t424782_424783 : SumOk 7667359 130423 2768 961 192 (-51505) := Fast.checkedFast (by decide +kernel)
private theorem t424783_424784 : SumOk 7667359 130423 2768 1153 192 22873 := Fast.checkedFast (by decide +kernel)
private theorem t424782_424784 : SumOk 7667359 130423 2768 961 384 (-28632) := join (v:=7667359) (i:=130423) (s:=2768) (a:=961) (n:=192) (m:=192) (z:=(-51505)) (w:=22873) t424782_424783 t424783_424784
private theorem t424780_424784 : SumOk 7667359 130423 2768 577 768 (-69759) := join (v:=7667359) (i:=130423) (s:=2768) (a:=577) (n:=384) (m:=384) (z:=(-41127)) (w:=(-28632)) t424780_424782 t424782_424784
private theorem t424777_424784 : SumOk 7667359 130423 2768 1 1344 8824 := join (v:=7667359) (i:=130423) (s:=2768) (a:=1) (n:=576) (m:=768) (z:=78583) (w:=(-69759)) t424777_424780 t424780_424784
private theorem t424784_424785 : SumOk 7667359 130423 2768 1345 192 (-1026) := Fast.checkedFast (by decide +kernel)
private theorem t424785_424786 : SumOk 7667359 130423 2768 1537 192 (-13522) := Fast.checkedFast (by decide +kernel)
private theorem t424784_424786 : SumOk 7667359 130423 2768 1345 384 (-14548) := join (v:=7667359) (i:=130423) (s:=2768) (a:=1345) (n:=192) (m:=192) (z:=(-1026)) (w:=(-13522)) t424784_424785 t424785_424786
private theorem t424786_424787 : SumOk 7667359 130423 2768 1729 192 2051 := Fast.checkedFast (by decide +kernel)
private theorem t424787_424788 : SumOk 7667359 130423 2768 1921 192 5366 := Fast.checkedFast (by decide +kernel)
private theorem t424786_424788 : SumOk 7667359 130423 2768 1729 384 7417 := join (v:=7667359) (i:=130423) (s:=2768) (a:=1729) (n:=192) (m:=192) (z:=2051) (w:=5366) t424786_424787 t424787_424788
private theorem t424784_424788 : SumOk 7667359 130423 2768 1345 768 (-7131) := join (v:=7667359) (i:=130423) (s:=2768) (a:=1345) (n:=384) (m:=384) (z:=(-14548)) (w:=7417) t424784_424786 t424786_424788
private theorem t424788_424789 : SumOk 7667359 130423 2768 2113 192 1203 := Fast.checkedFast (by decide +kernel)
private theorem t424789_424790 : SumOk 7667359 130423 2768 2305 192 516 := Fast.checkedFast (by decide +kernel)
private theorem t424788_424790 : SumOk 7667359 130423 2768 2113 384 1719 := join (v:=7667359) (i:=130423) (s:=2768) (a:=2113) (n:=192) (m:=192) (z:=1203) (w:=516) t424788_424789 t424789_424790
private theorem t424790_424791 : SumOk 7667359 130423 2768 2497 192 (-753) := Fast.checkedFast (by decide +kernel)
private theorem t424791_424792 : SumOk 7667359 130423 2768 2689 80 (-2658) := Fast.checkedFast (by decide +kernel)
private theorem t424790_424792 : SumOk 7667359 130423 2768 2497 272 (-3411) := join (v:=7667359) (i:=130423) (s:=2768) (a:=2497) (n:=192) (m:=80) (z:=(-753)) (w:=(-2658)) t424790_424791 t424791_424792
private theorem t424788_424792 : SumOk 7667359 130423 2768 2113 656 (-1692) := join (v:=7667359) (i:=130423) (s:=2768) (a:=2113) (n:=384) (m:=272) (z:=1719) (w:=(-3411)) t424788_424790 t424790_424792
private theorem t424784_424792 : SumOk 7667359 130423 2768 1345 1424 (-8823) := join (v:=7667359) (i:=130423) (s:=2768) (a:=1345) (n:=768) (m:=656) (z:=(-7131)) (w:=(-1692)) t424784_424788 t424788_424792
private theorem t424777_424792 : SumOk 7667359 130423 2768 1 2768 1 := join (v:=7667359) (i:=130423) (s:=2768) (a:=1) (n:=1344) (m:=1424) (z:=8824) (w:=(-8823)) t424777_424784 t424784_424792
public theorem p5 : SumOk 7667359 130423 2768 1 2768 1 := t424777_424792
private theorem t424792_424793 : SumOk 7666418 130439 2768 1 192 (-105364) := Fast.checkedFast (by decide +kernel)
private theorem t424793_424794 : SumOk 7666418 130439 2768 193 192 111540 := Fast.checkedFast (by decide +kernel)
private theorem t424794_424795 : SumOk 7666418 130439 2768 385 192 72366 := Fast.checkedFast (by decide +kernel)
private theorem t424793_424795 : SumOk 7666418 130439 2768 193 384 183906 := join (v:=7666418) (i:=130439) (s:=2768) (a:=193) (n:=192) (m:=192) (z:=111540) (w:=72366) t424793_424794 t424794_424795
private theorem t424792_424795 : SumOk 7666418 130439 2768 1 576 78542 := join (v:=7666418) (i:=130439) (s:=2768) (a:=1) (n:=192) (m:=384) (z:=(-105364)) (w:=183906) t424792_424793 t424793_424795
private theorem t424795_424796 : SumOk 7666418 130439 2768 577 192 (-77287) := Fast.checkedFast (by decide +kernel)
private theorem t424796_424797 : SumOk 7666418 130439 2768 769 192 36153 := Fast.checkedFast (by decide +kernel)
private theorem t424795_424797 : SumOk 7666418 130439 2768 577 384 (-41134) := join (v:=7666418) (i:=130439) (s:=2768) (a:=577) (n:=192) (m:=192) (z:=(-77287)) (w:=36153) t424795_424796 t424796_424797
private theorem t424797_424798 : SumOk 7666418 130439 2768 961 192 (-51487) := Fast.checkedFast (by decide +kernel)
private theorem t424798_424799 : SumOk 7666418 130439 2768 1153 192 22878 := Fast.checkedFast (by decide +kernel)
private theorem t424797_424799 : SumOk 7666418 130439 2768 961 384 (-28609) := join (v:=7666418) (i:=130439) (s:=2768) (a:=961) (n:=192) (m:=192) (z:=(-51487)) (w:=22878) t424797_424798 t424798_424799
private theorem t424795_424799 : SumOk 7666418 130439 2768 577 768 (-69743) := join (v:=7666418) (i:=130439) (s:=2768) (a:=577) (n:=384) (m:=384) (z:=(-41134)) (w:=(-28609)) t424795_424797 t424797_424799
private theorem t424792_424799 : SumOk 7666418 130439 2768 1 1344 8799 := join (v:=7666418) (i:=130439) (s:=2768) (a:=1) (n:=576) (m:=768) (z:=78542) (w:=(-69743)) t424792_424795 t424795_424799
private theorem t424799_424800 : SumOk 7666418 130439 2768 1345 192 (-1015) := Fast.checkedFast (by decide +kernel)
private theorem t424800_424801 : SumOk 7666418 130439 2768 1537 192 (-13515) := Fast.checkedFast (by decide +kernel)
private theorem t424799_424801 : SumOk 7666418 130439 2768 1345 384 (-14530) := join (v:=7666418) (i:=130439) (s:=2768) (a:=1345) (n:=192) (m:=192) (z:=(-1015)) (w:=(-13515)) t424799_424800 t424800_424801
private theorem t424801_424802 : SumOk 7666418 130439 2768 1729 192 2047 := Fast.checkedFast (by decide +kernel)
private theorem t424802_424803 : SumOk 7666418 130439 2768 1921 192 5360 := Fast.checkedFast (by decide +kernel)
private theorem t424801_424803 : SumOk 7666418 130439 2768 1729 384 7407 := join (v:=7666418) (i:=130439) (s:=2768) (a:=1729) (n:=192) (m:=192) (z:=2047) (w:=5360) t424801_424802 t424802_424803
private theorem t424799_424803 : SumOk 7666418 130439 2768 1345 768 (-7123) := join (v:=7666418) (i:=130439) (s:=2768) (a:=1345) (n:=384) (m:=384) (z:=(-14530)) (w:=7407) t424799_424801 t424801_424803
private theorem t424803_424804 : SumOk 7666418 130439 2768 2113 192 1217 := Fast.checkedFast (by decide +kernel)
private theorem t424804_424805 : SumOk 7666418 130439 2768 2305 192 523 := Fast.checkedFast (by decide +kernel)
private theorem t424803_424805 : SumOk 7666418 130439 2768 2113 384 1740 := join (v:=7666418) (i:=130439) (s:=2768) (a:=2113) (n:=192) (m:=192) (z:=1217) (w:=523) t424803_424804 t424804_424805
private theorem t424805_424806 : SumOk 7666418 130439 2768 2497 192 (-773) := Fast.checkedFast (by decide +kernel)
private theorem t424806_424807 : SumOk 7666418 130439 2768 2689 80 (-2642) := Fast.checkedFast (by decide +kernel)
private theorem t424805_424807 : SumOk 7666418 130439 2768 2497 272 (-3415) := join (v:=7666418) (i:=130439) (s:=2768) (a:=2497) (n:=192) (m:=80) (z:=(-773)) (w:=(-2642)) t424805_424806 t424806_424807
private theorem t424803_424807 : SumOk 7666418 130439 2768 2113 656 (-1675) := join (v:=7666418) (i:=130439) (s:=2768) (a:=2113) (n:=384) (m:=272) (z:=1740) (w:=(-3415)) t424803_424805 t424805_424807
private theorem t424799_424807 : SumOk 7666418 130439 2768 1345 1424 (-8798) := join (v:=7666418) (i:=130439) (s:=2768) (a:=1345) (n:=768) (m:=656) (z:=(-7123)) (w:=(-1675)) t424799_424803 t424803_424807
private theorem t424792_424807 : SumOk 7666418 130439 2768 1 2768 1 := join (v:=7666418) (i:=130439) (s:=2768) (a:=1) (n:=1344) (m:=1424) (z:=8799) (w:=(-8798)) t424792_424799 t424799_424807
public theorem p6 : SumOk 7666418 130439 2768 1 2768 1 := t424792_424807
private theorem t424807_424808 : SumOk 7665948 130447 2768 1 192 (-105378) := Fast.checkedFast (by decide +kernel)
private theorem t424808_424809 : SumOk 7665948 130447 2768 193 192 111552 := Fast.checkedFast (by decide +kernel)
private theorem t424809_424810 : SumOk 7665948 130447 2768 385 192 72374 := Fast.checkedFast (by decide +kernel)
private theorem t424808_424810 : SumOk 7665948 130447 2768 193 384 183926 := join (v:=7665948) (i:=130447) (s:=2768) (a:=193) (n:=192) (m:=192) (z:=111552) (w:=72374) t424808_424809 t424809_424810
private theorem t424807_424810 : SumOk 7665948 130447 2768 1 576 78548 := join (v:=7665948) (i:=130447) (s:=2768) (a:=1) (n:=192) (m:=384) (z:=(-105378)) (w:=183926) t424807_424808 t424808_424810
private theorem t424810_424811 : SumOk 7665948 130447 2768 577 192 (-77274) := Fast.checkedFast (by decide +kernel)
private theorem t424811_424812 : SumOk 7665948 130447 2768 769 192 36154 := Fast.checkedFast (by decide +kernel)
private theorem t424810_424812 : SumOk 7665948 130447 2768 577 384 (-41120) := join (v:=7665948) (i:=130447) (s:=2768) (a:=577) (n:=192) (m:=192) (z:=(-77274)) (w:=36154) t424810_424811 t424811_424812
private theorem t424812_424813 : SumOk 7665948 130447 2768 961 192 (-51474) := Fast.checkedFast (by decide +kernel)
private theorem t424813_424814 : SumOk 7665948 130447 2768 1153 192 22873 := Fast.checkedFast (by decide +kernel)
private theorem t424812_424814 : SumOk 7665948 130447 2768 961 384 (-28601) := join (v:=7665948) (i:=130447) (s:=2768) (a:=961) (n:=192) (m:=192) (z:=(-51474)) (w:=22873) t424812_424813 t424813_424814
private theorem t424810_424814 : SumOk 7665948 130447 2768 577 768 (-69721) := join (v:=7665948) (i:=130447) (s:=2768) (a:=577) (n:=384) (m:=384) (z:=(-41120)) (w:=(-28601)) t424810_424812 t424812_424814
private theorem t424807_424814 : SumOk 7665948 130447 2768 1 1344 8827 := join (v:=7665948) (i:=130447) (s:=2768) (a:=1) (n:=576) (m:=768) (z:=78548) (w:=(-69721)) t424807_424810 t424810_424814
private theorem t424814_424815 : SumOk 7665948 130447 2768 1345 192 (-1024) := Fast.checkedFast (by decide +kernel)
private theorem t424815_424816 : SumOk 7665948 130447 2768 1537 192 (-13520) := Fast.checkedFast (by decide +kernel)
private theorem t424814_424816 : SumOk 7665948 130447 2768 1345 384 (-14544) := join (v:=7665948) (i:=130447) (s:=2768) (a:=1345) (n:=192) (m:=192) (z:=(-1024)) (w:=(-13520)) t424814_424815 t424815_424816
private theorem t424816_424817 : SumOk 7665948 130447 2768 1729 192 2051 := Fast.checkedFast (by decide +kernel)
private theorem t424817_424818 : SumOk 7665948 130447 2768 1921 192 5353 := Fast.checkedFast (by decide +kernel)
private theorem t424816_424818 : SumOk 7665948 130447 2768 1729 384 7404 := join (v:=7665948) (i:=130447) (s:=2768) (a:=1729) (n:=192) (m:=192) (z:=2051) (w:=5353) t424816_424817 t424817_424818
private theorem t424814_424818 : SumOk 7665948 130447 2768 1345 768 (-7140) := join (v:=7665948) (i:=130447) (s:=2768) (a:=1345) (n:=384) (m:=384) (z:=(-14544)) (w:=7404) t424814_424816 t424816_424818
private theorem t424818_424819 : SumOk 7665948 130447 2768 2113 192 1213 := Fast.checkedFast (by decide +kernel)
private theorem t424819_424820 : SumOk 7665948 130447 2768 2305 192 520 := Fast.checkedFast (by decide +kernel)
private theorem t424818_424820 : SumOk 7665948 130447 2768 2113 384 1733 := join (v:=7665948) (i:=130447) (s:=2768) (a:=2113) (n:=192) (m:=192) (z:=1213) (w:=520) t424818_424819 t424819_424820
private theorem t424820_424821 : SumOk 7665948 130447 2768 2497 192 (-780) := Fast.checkedFast (by decide +kernel)
private theorem t424821_424822 : SumOk 7665948 130447 2768 2689 80 (-2639) := Fast.checkedFast (by decide +kernel)
private theorem t424820_424822 : SumOk 7665948 130447 2768 2497 272 (-3419) := join (v:=7665948) (i:=130447) (s:=2768) (a:=2497) (n:=192) (m:=80) (z:=(-780)) (w:=(-2639)) t424820_424821 t424821_424822
private theorem t424818_424822 : SumOk 7665948 130447 2768 2113 656 (-1686) := join (v:=7665948) (i:=130447) (s:=2768) (a:=2113) (n:=384) (m:=272) (z:=1733) (w:=(-3419)) t424818_424820 t424820_424822
private theorem t424814_424822 : SumOk 7665948 130447 2768 1345 1424 (-8826) := join (v:=7665948) (i:=130447) (s:=2768) (a:=1345) (n:=768) (m:=656) (z:=(-7140)) (w:=(-1686)) t424814_424818 t424818_424822
private theorem t424807_424822 : SumOk 7665948 130447 2768 1 2768 1 := join (v:=7665948) (i:=130447) (s:=2768) (a:=1) (n:=1344) (m:=1424) (z:=8827) (w:=(-8826)) t424807_424814 t424814_424822
public theorem p7 : SumOk 7665948 130447 2768 1 2768 1 := t424807_424822
private theorem t424822_424823 : SumOk 7665361 130457 2768 1 192 (-105362) := Fast.checkedFast (by decide +kernel)
private theorem t424823_424824 : SumOk 7665361 130457 2768 193 192 111529 := Fast.checkedFast (by decide +kernel)
private theorem t424824_424825 : SumOk 7665361 130457 2768 385 192 72349 := Fast.checkedFast (by decide +kernel)
private theorem t424823_424825 : SumOk 7665361 130457 2768 193 384 183878 := join (v:=7665361) (i:=130457) (s:=2768) (a:=193) (n:=192) (m:=192) (z:=111529) (w:=72349) t424823_424824 t424824_424825
private theorem t424822_424825 : SumOk 7665361 130457 2768 1 576 78516 := join (v:=7665361) (i:=130457) (s:=2768) (a:=1) (n:=192) (m:=384) (z:=(-105362)) (w:=183878) t424822_424823 t424823_424825
private theorem t424825_424826 : SumOk 7665361 130457 2768 577 192 (-77252) := Fast.checkedFast (by decide +kernel)
private theorem t424826_424827 : SumOk 7665361 130457 2768 769 192 36153 := Fast.checkedFast (by decide +kernel)
private theorem t424825_424827 : SumOk 7665361 130457 2768 577 384 (-41099) := join (v:=7665361) (i:=130457) (s:=2768) (a:=577) (n:=192) (m:=192) (z:=(-77252)) (w:=36153) t424825_424826 t424826_424827
private theorem t424827_424828 : SumOk 7665361 130457 2768 961 192 (-51458) := Fast.checkedFast (by decide +kernel)
private theorem t424828_424829 : SumOk 7665361 130457 2768 1153 192 22868 := Fast.checkedFast (by decide +kernel)
private theorem t424827_424829 : SumOk 7665361 130457 2768 961 384 (-28590) := join (v:=7665361) (i:=130457) (s:=2768) (a:=961) (n:=192) (m:=192) (z:=(-51458)) (w:=22868) t424827_424828 t424828_424829
private theorem t424825_424829 : SumOk 7665361 130457 2768 577 768 (-69689) := join (v:=7665361) (i:=130457) (s:=2768) (a:=577) (n:=384) (m:=384) (z:=(-41099)) (w:=(-28590)) t424825_424827 t424827_424829
private theorem t424822_424829 : SumOk 7665361 130457 2768 1 1344 8827 := join (v:=7665361) (i:=130457) (s:=2768) (a:=1) (n:=576) (m:=768) (z:=78516) (w:=(-69689)) t424822_424825 t424825_424829
private theorem t424829_424830 : SumOk 7665361 130457 2768 1345 192 (-1022) := Fast.checkedFast (by decide +kernel)
private theorem t424830_424831 : SumOk 7665361 130457 2768 1537 192 (-13510) := Fast.checkedFast (by decide +kernel)
private theorem t424829_424831 : SumOk 7665361 130457 2768 1345 384 (-14532) := join (v:=7665361) (i:=130457) (s:=2768) (a:=1345) (n:=192) (m:=192) (z:=(-1022)) (w:=(-13510)) t424829_424830 t424830_424831
private theorem t424831_424832 : SumOk 7665361 130457 2768 1729 192 2043 := Fast.checkedFast (by decide +kernel)
private theorem t424832_424833 : SumOk 7665361 130457 2768 1921 192 5362 := Fast.checkedFast (by decide +kernel)
private theorem t424831_424833 : SumOk 7665361 130457 2768 1729 384 7405 := join (v:=7665361) (i:=130457) (s:=2768) (a:=1729) (n:=192) (m:=192) (z:=2043) (w:=5362) t424831_424832 t424832_424833
private theorem t424829_424833 : SumOk 7665361 130457 2768 1345 768 (-7127) := join (v:=7665361) (i:=130457) (s:=2768) (a:=1345) (n:=384) (m:=384) (z:=(-14532)) (w:=7405) t424829_424831 t424831_424833
private theorem t424833_424834 : SumOk 7665361 130457 2768 2113 192 1210 := Fast.checkedFast (by decide +kernel)
private theorem t424834_424835 : SumOk 7665361 130457 2768 2305 192 511 := Fast.checkedFast (by decide +kernel)
private theorem t424833_424835 : SumOk 7665361 130457 2768 2113 384 1721 := join (v:=7665361) (i:=130457) (s:=2768) (a:=2113) (n:=192) (m:=192) (z:=1210) (w:=511) t424833_424834 t424834_424835
private theorem t424835_424836 : SumOk 7665361 130457 2768 2497 192 (-784) := Fast.checkedFast (by decide +kernel)
private theorem t424836_424837 : SumOk 7665361 130457 2768 2689 80 (-2636) := Fast.checkedFast (by decide +kernel)
private theorem t424835_424837 : SumOk 7665361 130457 2768 2497 272 (-3420) := join (v:=7665361) (i:=130457) (s:=2768) (a:=2497) (n:=192) (m:=80) (z:=(-784)) (w:=(-2636)) t424835_424836 t424836_424837
private theorem t424833_424837 : SumOk 7665361 130457 2768 2113 656 (-1699) := join (v:=7665361) (i:=130457) (s:=2768) (a:=2113) (n:=384) (m:=272) (z:=1721) (w:=(-3420)) t424833_424835 t424835_424837
private theorem t424829_424837 : SumOk 7665361 130457 2768 1345 1424 (-8826) := join (v:=7665361) (i:=130457) (s:=2768) (a:=1345) (n:=768) (m:=656) (z:=(-7127)) (w:=(-1699)) t424829_424833 t424833_424837
private theorem t424822_424837 : SumOk 7665361 130457 2768 1 2768 1 := join (v:=7665361) (i:=130457) (s:=2768) (a:=1) (n:=1344) (m:=1424) (z:=8827) (w:=(-8826)) t424822_424829 t424829_424837
public theorem p8 : SumOk 7665361 130457 2768 1 2768 1 := t424822_424837
private theorem t424837_424838 : SumOk 7664655 130469 2768 1 192 (-105359) := Fast.checkedFast (by decide +kernel)
private theorem t424838_424839 : SumOk 7664655 130469 2768 193 192 111536 := Fast.checkedFast (by decide +kernel)
private theorem t424839_424840 : SumOk 7664655 130469 2768 385 192 72319 := Fast.checkedFast (by decide +kernel)
private theorem t424838_424840 : SumOk 7664655 130469 2768 193 384 183855 := join (v:=7664655) (i:=130469) (s:=2768) (a:=193) (n:=192) (m:=192) (z:=111536) (w:=72319) t424838_424839 t424839_424840
private theorem t424837_424840 : SumOk 7664655 130469 2768 1 576 78496 := join (v:=7664655) (i:=130469) (s:=2768) (a:=1) (n:=192) (m:=384) (z:=(-105359)) (w:=183855) t424837_424838 t424838_424840
private theorem t424840_424841 : SumOk 7664655 130469 2768 577 192 (-77248) := Fast.checkedFast (by decide +kernel)
private theorem t424841_424842 : SumOk 7664655 130469 2768 769 192 36152 := Fast.checkedFast (by decide +kernel)
private theorem t424840_424842 : SumOk 7664655 130469 2768 577 384 (-41096) := join (v:=7664655) (i:=130469) (s:=2768) (a:=577) (n:=192) (m:=192) (z:=(-77248)) (w:=36152) t424840_424841 t424841_424842
private theorem t424842_424843 : SumOk 7664655 130469 2768 961 192 (-51458) := Fast.checkedFast (by decide +kernel)
private theorem t424843_424844 : SumOk 7664655 130469 2768 1153 192 22856 := Fast.checkedFast (by decide +kernel)
private theorem t424842_424844 : SumOk 7664655 130469 2768 961 384 (-28602) := join (v:=7664655) (i:=130469) (s:=2768) (a:=961) (n:=192) (m:=192) (z:=(-51458)) (w:=22856) t424842_424843 t424843_424844
private theorem t424840_424844 : SumOk 7664655 130469 2768 577 768 (-69698) := join (v:=7664655) (i:=130469) (s:=2768) (a:=577) (n:=384) (m:=384) (z:=(-41096)) (w:=(-28602)) t424840_424842 t424842_424844
private theorem t424837_424844 : SumOk 7664655 130469 2768 1 1344 8798 := join (v:=7664655) (i:=130469) (s:=2768) (a:=1) (n:=576) (m:=768) (z:=78496) (w:=(-69698)) t424837_424840 t424840_424844
private theorem t424844_424845 : SumOk 7664655 130469 2768 1345 192 (-1007) := Fast.checkedFast (by decide +kernel)
private theorem t424845_424846 : SumOk 7664655 130469 2768 1537 192 (-13506) := Fast.checkedFast (by decide +kernel)
private theorem t424844_424846 : SumOk 7664655 130469 2768 1345 384 (-14513) := join (v:=7664655) (i:=130469) (s:=2768) (a:=1345) (n:=192) (m:=192) (z:=(-1007)) (w:=(-13506)) t424844_424845 t424845_424846
private theorem t424846_424847 : SumOk 7664655 130469 2768 1729 192 2036 := Fast.checkedFast (by decide +kernel)
private theorem t424847_424848 : SumOk 7664655 130469 2768 1921 192 5365 := Fast.checkedFast (by decide +kernel)
private theorem t424846_424848 : SumOk 7664655 130469 2768 1729 384 7401 := join (v:=7664655) (i:=130469) (s:=2768) (a:=1729) (n:=192) (m:=192) (z:=2036) (w:=5365) t424846_424847 t424847_424848
private theorem t424844_424848 : SumOk 7664655 130469 2768 1345 768 (-7112) := join (v:=7664655) (i:=130469) (s:=2768) (a:=1345) (n:=384) (m:=384) (z:=(-14513)) (w:=7401) t424844_424846 t424846_424848
private theorem t424848_424849 : SumOk 7664655 130469 2768 2113 192 1222 := Fast.checkedFast (by decide +kernel)
private theorem t424849_424850 : SumOk 7664655 130469 2768 2305 192 506 := Fast.checkedFast (by decide +kernel)
private theorem t424848_424850 : SumOk 7664655 130469 2768 2113 384 1728 := join (v:=7664655) (i:=130469) (s:=2768) (a:=2113) (n:=192) (m:=192) (z:=1222) (w:=506) t424848_424849 t424849_424850
private theorem t424850_424851 : SumOk 7664655 130469 2768 2497 192 (-777) := Fast.checkedFast (by decide +kernel)
private theorem t424851_424852 : SumOk 7664655 130469 2768 2689 80 (-2636) := Fast.checkedFast (by decide +kernel)
private theorem t424850_424852 : SumOk 7664655 130469 2768 2497 272 (-3413) := join (v:=7664655) (i:=130469) (s:=2768) (a:=2497) (n:=192) (m:=80) (z:=(-777)) (w:=(-2636)) t424850_424851 t424851_424852
private theorem t424848_424852 : SumOk 7664655 130469 2768 2113 656 (-1685) := join (v:=7664655) (i:=130469) (s:=2768) (a:=2113) (n:=384) (m:=272) (z:=1728) (w:=(-3413)) t424848_424850 t424850_424852
private theorem t424844_424852 : SumOk 7664655 130469 2768 1345 1424 (-8797) := join (v:=7664655) (i:=130469) (s:=2768) (a:=1345) (n:=768) (m:=656) (z:=(-7112)) (w:=(-1685)) t424844_424848 t424848_424852
private theorem t424837_424852 : SumOk 7664655 130469 2768 1 2768 1 := join (v:=7664655) (i:=130469) (s:=2768) (a:=1) (n:=1344) (m:=1424) (z:=8798) (w:=(-8797)) t424837_424844 t424844_424852
public theorem p9 : SumOk 7664655 130469 2768 1 2768 1 := t424837_424852
private theorem t424852_424853 : SumOk 7664186 130477 2768 1 192 (-105340) := Fast.checkedFast (by decide +kernel)
private theorem t424853_424854 : SumOk 7664186 130477 2768 193 192 111521 := Fast.checkedFast (by decide +kernel)
private theorem t424854_424855 : SumOk 7664186 130477 2768 385 192 72313 := Fast.checkedFast (by decide +kernel)
private theorem t424853_424855 : SumOk 7664186 130477 2768 193 384 183834 := join (v:=7664186) (i:=130477) (s:=2768) (a:=193) (n:=192) (m:=192) (z:=111521) (w:=72313) t424853_424854 t424854_424855
private theorem t424852_424855 : SumOk 7664186 130477 2768 1 576 78494 := join (v:=7664186) (i:=130477) (s:=2768) (a:=1) (n:=192) (m:=384) (z:=(-105340)) (w:=183834) t424852_424853 t424853_424855
private theorem t424855_424856 : SumOk 7664186 130477 2768 577 192 (-77239) := Fast.checkedFast (by decide +kernel)
private theorem t424856_424857 : SumOk 7664186 130477 2768 769 192 36161 := Fast.checkedFast (by decide +kernel)
private theorem t424855_424857 : SumOk 7664186 130477 2768 577 384 (-41078) := join (v:=7664186) (i:=130477) (s:=2768) (a:=577) (n:=192) (m:=192) (z:=(-77239)) (w:=36161) t424855_424856 t424856_424857
private theorem t424857_424858 : SumOk 7664186 130477 2768 961 192 (-51449) := Fast.checkedFast (by decide +kernel)
private theorem t424858_424859 : SumOk 7664186 130477 2768 1153 192 22857 := Fast.checkedFast (by decide +kernel)
private theorem t424857_424859 : SumOk 7664186 130477 2768 961 384 (-28592) := join (v:=7664186) (i:=130477) (s:=2768) (a:=961) (n:=192) (m:=192) (z:=(-51449)) (w:=22857) t424857_424858 t424858_424859
private theorem t424855_424859 : SumOk 7664186 130477 2768 577 768 (-69670) := join (v:=7664186) (i:=130477) (s:=2768) (a:=577) (n:=384) (m:=384) (z:=(-41078)) (w:=(-28592)) t424855_424857 t424857_424859
private theorem t424852_424859 : SumOk 7664186 130477 2768 1 1344 8824 := join (v:=7664186) (i:=130477) (s:=2768) (a:=1) (n:=576) (m:=768) (z:=78494) (w:=(-69670)) t424852_424855 t424855_424859
private theorem t424859_424860 : SumOk 7664186 130477 2768 1345 192 (-1025) := Fast.checkedFast (by decide +kernel)
private theorem t424860_424861 : SumOk 7664186 130477 2768 1537 192 (-13510) := Fast.checkedFast (by decide +kernel)
private theorem t424859_424861 : SumOk 7664186 130477 2768 1345 384 (-14535) := join (v:=7664186) (i:=130477) (s:=2768) (a:=1345) (n:=192) (m:=192) (z:=(-1025)) (w:=(-13510)) t424859_424860 t424860_424861
private theorem t424861_424862 : SumOk 7664186 130477 2768 1729 192 2042 := Fast.checkedFast (by decide +kernel)
private theorem t424862_424863 : SumOk 7664186 130477 2768 1921 192 5354 := Fast.checkedFast (by decide +kernel)
private theorem t424861_424863 : SumOk 7664186 130477 2768 1729 384 7396 := join (v:=7664186) (i:=130477) (s:=2768) (a:=1729) (n:=192) (m:=192) (z:=2042) (w:=5354) t424861_424862 t424862_424863
private theorem t424859_424863 : SumOk 7664186 130477 2768 1345 768 (-7139) := join (v:=7664186) (i:=130477) (s:=2768) (a:=1345) (n:=384) (m:=384) (z:=(-14535)) (w:=7396) t424859_424861 t424861_424863
private theorem t424863_424864 : SumOk 7664186 130477 2768 2113 192 1230 := Fast.checkedFast (by decide +kernel)
private theorem t424864_424865 : SumOk 7664186 130477 2768 2305 192 499 := Fast.checkedFast (by decide +kernel)
private theorem t424863_424865 : SumOk 7664186 130477 2768 2113 384 1729 := join (v:=7664186) (i:=130477) (s:=2768) (a:=2113) (n:=192) (m:=192) (z:=1230) (w:=499) t424863_424864 t424864_424865
private theorem t424865_424866 : SumOk 7664186 130477 2768 2497 192 (-786) := Fast.checkedFast (by decide +kernel)
private theorem t424866_424867 : SumOk 7664186 130477 2768 2689 80 (-2627) := Fast.checkedFast (by decide +kernel)
private theorem t424865_424867 : SumOk 7664186 130477 2768 2497 272 (-3413) := join (v:=7664186) (i:=130477) (s:=2768) (a:=2497) (n:=192) (m:=80) (z:=(-786)) (w:=(-2627)) t424865_424866 t424866_424867
private theorem t424863_424867 : SumOk 7664186 130477 2768 2113 656 (-1684) := join (v:=7664186) (i:=130477) (s:=2768) (a:=2113) (n:=384) (m:=272) (z:=1729) (w:=(-3413)) t424863_424865 t424865_424867
private theorem t424859_424867 : SumOk 7664186 130477 2768 1345 1424 (-8823) := join (v:=7664186) (i:=130477) (s:=2768) (a:=1345) (n:=768) (m:=656) (z:=(-7139)) (w:=(-1684)) t424859_424863 t424863_424867
private theorem t424852_424867 : SumOk 7664186 130477 2768 1 2768 1 := join (v:=7664186) (i:=130477) (s:=2768) (a:=1) (n:=1344) (m:=1424) (z:=8824) (w:=(-8823)) t424852_424859 t424859_424867
public theorem p10 : SumOk 7664186 130477 2768 1 2768 1 := t424852_424867
private theorem t424867_424868 : SumOk 7663833 130483 2768 1 192 (-105335) := Fast.checkedFast (by decide +kernel)
private theorem t424868_424869 : SumOk 7663833 130483 2768 193 192 111498 := Fast.checkedFast (by decide +kernel)
private theorem t424869_424870 : SumOk 7663833 130483 2768 385 192 72323 := Fast.checkedFast (by decide +kernel)
private theorem t424868_424870 : SumOk 7663833 130483 2768 193 384 183821 := join (v:=7663833) (i:=130483) (s:=2768) (a:=193) (n:=192) (m:=192) (z:=111498) (w:=72323) t424868_424869 t424869_424870
private theorem t424867_424870 : SumOk 7663833 130483 2768 1 576 78486 := join (v:=7663833) (i:=130483) (s:=2768) (a:=1) (n:=192) (m:=384) (z:=(-105335)) (w:=183821) t424867_424868 t424868_424870
private theorem t424870_424871 : SumOk 7663833 130483 2768 577 192 (-77232) := Fast.checkedFast (by decide +kernel)
private theorem t424871_424872 : SumOk 7663833 130483 2768 769 192 36145 := Fast.checkedFast (by decide +kernel)
private theorem t424870_424872 : SumOk 7663833 130483 2768 577 384 (-41087) := join (v:=7663833) (i:=130483) (s:=2768) (a:=577) (n:=192) (m:=192) (z:=(-77232)) (w:=36145) t424870_424871 t424871_424872
private theorem t424872_424873 : SumOk 7663833 130483 2768 961 192 (-51442) := Fast.checkedFast (by decide +kernel)
private theorem t424873_424874 : SumOk 7663833 130483 2768 1153 192 22852 := Fast.checkedFast (by decide +kernel)
private theorem t424872_424874 : SumOk 7663833 130483 2768 961 384 (-28590) := join (v:=7663833) (i:=130483) (s:=2768) (a:=961) (n:=192) (m:=192) (z:=(-51442)) (w:=22852) t424872_424873 t424873_424874
private theorem t424870_424874 : SumOk 7663833 130483 2768 577 768 (-69677) := join (v:=7663833) (i:=130483) (s:=2768) (a:=577) (n:=384) (m:=384) (z:=(-41087)) (w:=(-28590)) t424870_424872 t424872_424874
private theorem t424867_424874 : SumOk 7663833 130483 2768 1 1344 8809 := join (v:=7663833) (i:=130483) (s:=2768) (a:=1) (n:=576) (m:=768) (z:=78486) (w:=(-69677)) t424867_424870 t424870_424874
private theorem t424874_424875 : SumOk 7663833 130483 2768 1345 192 (-1023) := Fast.checkedFast (by decide +kernel)
private theorem t424875_424876 : SumOk 7663833 130483 2768 1537 192 (-13502) := Fast.checkedFast (by decide +kernel)
private theorem t424874_424876 : SumOk 7663833 130483 2768 1345 384 (-14525) := join (v:=7663833) (i:=130483) (s:=2768) (a:=1345) (n:=192) (m:=192) (z:=(-1023)) (w:=(-13502)) t424874_424875 t424875_424876
private theorem t424876_424877 : SumOk 7663833 130483 2768 1729 192 2047 := Fast.checkedFast (by decide +kernel)
private theorem t424877_424878 : SumOk 7663833 130483 2768 1921 192 5355 := Fast.checkedFast (by decide +kernel)
private theorem t424876_424878 : SumOk 7663833 130483 2768 1729 384 7402 := join (v:=7663833) (i:=130483) (s:=2768) (a:=1729) (n:=192) (m:=192) (z:=2047) (w:=5355) t424876_424877 t424877_424878
private theorem t424874_424878 : SumOk 7663833 130483 2768 1345 768 (-7123) := join (v:=7663833) (i:=130483) (s:=2768) (a:=1345) (n:=384) (m:=384) (z:=(-14525)) (w:=7402) t424874_424876 t424876_424878
private theorem t424878_424879 : SumOk 7663833 130483 2768 2113 192 1225 := Fast.checkedFast (by decide +kernel)
private theorem t424879_424880 : SumOk 7663833 130483 2768 2305 192 503 := Fast.checkedFast (by decide +kernel)
private theorem t424878_424880 : SumOk 7663833 130483 2768 2113 384 1728 := join (v:=7663833) (i:=130483) (s:=2768) (a:=2113) (n:=192) (m:=192) (z:=1225) (w:=503) t424878_424879 t424879_424880
private theorem t424880_424881 : SumOk 7663833 130483 2768 2497 192 (-791) := Fast.checkedFast (by decide +kernel)
private theorem t424881_424882 : SumOk 7663833 130483 2768 2689 80 (-2622) := Fast.checkedFast (by decide +kernel)
private theorem t424880_424882 : SumOk 7663833 130483 2768 2497 272 (-3413) := join (v:=7663833) (i:=130483) (s:=2768) (a:=2497) (n:=192) (m:=80) (z:=(-791)) (w:=(-2622)) t424880_424881 t424881_424882
private theorem t424878_424882 : SumOk 7663833 130483 2768 2113 656 (-1685) := join (v:=7663833) (i:=130483) (s:=2768) (a:=2113) (n:=384) (m:=272) (z:=1728) (w:=(-3413)) t424878_424880 t424880_424882
private theorem t424874_424882 : SumOk 7663833 130483 2768 1345 1424 (-8808) := join (v:=7663833) (i:=130483) (s:=2768) (a:=1345) (n:=768) (m:=656) (z:=(-7123)) (w:=(-1685)) t424874_424878 t424878_424882
private theorem t424867_424882 : SumOk 7663833 130483 2768 1 2768 1 := join (v:=7663833) (i:=130483) (s:=2768) (a:=1) (n:=1344) (m:=1424) (z:=8809) (w:=(-8808)) t424867_424874 t424874_424882
public theorem p11 : SumOk 7663833 130483 2768 1 2768 1 := t424867_424882
private theorem t424882_424883 : SumOk 7663481 130489 2768 1 192 (-105346) := Fast.checkedFast (by decide +kernel)
private theorem t424883_424884 : SumOk 7663481 130489 2768 193 192 111524 := Fast.checkedFast (by decide +kernel)
private theorem t424884_424885 : SumOk 7663481 130489 2768 385 192 72313 := Fast.checkedFast (by decide +kernel)
private theorem t424883_424885 : SumOk 7663481 130489 2768 193 384 183837 := join (v:=7663481) (i:=130489) (s:=2768) (a:=193) (n:=192) (m:=192) (z:=111524) (w:=72313) t424883_424884 t424884_424885
private theorem t424882_424885 : SumOk 7663481 130489 2768 1 576 78491 := join (v:=7663481) (i:=130489) (s:=2768) (a:=1) (n:=192) (m:=384) (z:=(-105346)) (w:=183837) t424882_424883 t424883_424885
private theorem t424885_424886 : SumOk 7663481 130489 2768 577 192 (-77241) := Fast.checkedFast (by decide +kernel)
private theorem t424886_424887 : SumOk 7663481 130489 2768 769 192 36144 := Fast.checkedFast (by decide +kernel)
private theorem t424885_424887 : SumOk 7663481 130489 2768 577 384 (-41097) := join (v:=7663481) (i:=130489) (s:=2768) (a:=577) (n:=192) (m:=192) (z:=(-77241)) (w:=36144) t424885_424886 t424886_424887
private theorem t424887_424888 : SumOk 7663481 130489 2768 961 192 (-51439) := Fast.checkedFast (by decide +kernel)
private theorem t424888_424889 : SumOk 7663481 130489 2768 1153 192 22857 := Fast.checkedFast (by decide +kernel)
private theorem t424887_424889 : SumOk 7663481 130489 2768 961 384 (-28582) := join (v:=7663481) (i:=130489) (s:=2768) (a:=961) (n:=192) (m:=192) (z:=(-51439)) (w:=22857) t424887_424888 t424888_424889
private theorem t424885_424889 : SumOk 7663481 130489 2768 577 768 (-69679) := join (v:=7663481) (i:=130489) (s:=2768) (a:=577) (n:=384) (m:=384) (z:=(-41097)) (w:=(-28582)) t424885_424887 t424887_424889
private theorem t424882_424889 : SumOk 7663481 130489 2768 1 1344 8812 := join (v:=7663481) (i:=130489) (s:=2768) (a:=1) (n:=576) (m:=768) (z:=78491) (w:=(-69679)) t424882_424885 t424885_424889
private theorem t424889_424890 : SumOk 7663481 130489 2768 1345 192 (-1016) := Fast.checkedFast (by decide +kernel)
private theorem t424890_424891 : SumOk 7663481 130489 2768 1537 192 (-13508) := Fast.checkedFast (by decide +kernel)
private theorem t424889_424891 : SumOk 7663481 130489 2768 1345 384 (-14524) := join (v:=7663481) (i:=130489) (s:=2768) (a:=1345) (n:=192) (m:=192) (z:=(-1016)) (w:=(-13508)) t424889_424890 t424890_424891
private theorem t424891_424892 : SumOk 7663481 130489 2768 1729 192 2041 := Fast.checkedFast (by decide +kernel)
private theorem t424892_424893 : SumOk 7663481 130489 2768 1921 192 5354 := Fast.checkedFast (by decide +kernel)
private theorem t424891_424893 : SumOk 7663481 130489 2768 1729 384 7395 := join (v:=7663481) (i:=130489) (s:=2768) (a:=1729) (n:=192) (m:=192) (z:=2041) (w:=5354) t424891_424892 t424892_424893
private theorem t424889_424893 : SumOk 7663481 130489 2768 1345 768 (-7129) := join (v:=7663481) (i:=130489) (s:=2768) (a:=1345) (n:=384) (m:=384) (z:=(-14524)) (w:=7395) t424889_424891 t424891_424893
private theorem t424893_424894 : SumOk 7663481 130489 2768 2113 192 1228 := Fast.checkedFast (by decide +kernel)
private theorem t424894_424895 : SumOk 7663481 130489 2768 2305 192 501 := Fast.checkedFast (by decide +kernel)
private theorem t424893_424895 : SumOk 7663481 130489 2768 2113 384 1729 := join (v:=7663481) (i:=130489) (s:=2768) (a:=2113) (n:=192) (m:=192) (z:=1228) (w:=501) t424893_424894 t424894_424895
private theorem t424895_424896 : SumOk 7663481 130489 2768 2497 192 (-797) := Fast.checkedFast (by decide +kernel)
private theorem t424896_424897 : SumOk 7663481 130489 2768 2689 80 (-2614) := Fast.checkedFast (by decide +kernel)
private theorem t424895_424897 : SumOk 7663481 130489 2768 2497 272 (-3411) := join (v:=7663481) (i:=130489) (s:=2768) (a:=2497) (n:=192) (m:=80) (z:=(-797)) (w:=(-2614)) t424895_424896 t424896_424897
private theorem t424893_424897 : SumOk 7663481 130489 2768 2113 656 (-1682) := join (v:=7663481) (i:=130489) (s:=2768) (a:=2113) (n:=384) (m:=272) (z:=1729) (w:=(-3411)) t424893_424895 t424895_424897
private theorem t424889_424897 : SumOk 7663481 130489 2768 1345 1424 (-8811) := join (v:=7663481) (i:=130489) (s:=2768) (a:=1345) (n:=768) (m:=656) (z:=(-7129)) (w:=(-1682)) t424889_424893 t424893_424897
private theorem t424882_424897 : SumOk 7663481 130489 2768 1 2768 1 := join (v:=7663481) (i:=130489) (s:=2768) (a:=1) (n:=1344) (m:=1424) (z:=8812) (w:=(-8811)) t424882_424889 t424889_424897
public theorem p12 : SumOk 7663481 130489 2768 1 2768 1 := t424882_424897
private theorem t424897_424898 : SumOk 7662071 130513 2768 1 192 (-105370) := Fast.checkedFast (by decide +kernel)
private theorem t424898_424899 : SumOk 7662071 130513 2768 193 192 111559 := Fast.checkedFast (by decide +kernel)
private theorem t424899_424900 : SumOk 7662071 130513 2768 385 192 72299 := Fast.checkedFast (by decide +kernel)
private theorem t424898_424900 : SumOk 7662071 130513 2768 193 384 183858 := join (v:=7662071) (i:=130513) (s:=2768) (a:=193) (n:=192) (m:=192) (z:=111559) (w:=72299) t424898_424899 t424899_424900
private theorem t424897_424900 : SumOk 7662071 130513 2768 1 576 78488 := join (v:=7662071) (i:=130513) (s:=2768) (a:=1) (n:=192) (m:=384) (z:=(-105370)) (w:=183858) t424897_424898 t424898_424900
private theorem t424900_424901 : SumOk 7662071 130513 2768 577 192 (-77227) := Fast.checkedFast (by decide +kernel)
private theorem t424901_424902 : SumOk 7662071 130513 2768 769 192 36134 := Fast.checkedFast (by decide +kernel)
private theorem t424900_424902 : SumOk 7662071 130513 2768 577 384 (-41093) := join (v:=7662071) (i:=130513) (s:=2768) (a:=577) (n:=192) (m:=192) (z:=(-77227)) (w:=36134) t424900_424901 t424901_424902
private theorem t424902_424903 : SumOk 7662071 130513 2768 961 192 (-51444) := Fast.checkedFast (by decide +kernel)
private theorem t424903_424904 : SumOk 7662071 130513 2768 1153 192 22861 := Fast.checkedFast (by decide +kernel)
private theorem t424902_424904 : SumOk 7662071 130513 2768 961 384 (-28583) := join (v:=7662071) (i:=130513) (s:=2768) (a:=961) (n:=192) (m:=192) (z:=(-51444)) (w:=22861) t424902_424903 t424903_424904
private theorem t424900_424904 : SumOk 7662071 130513 2768 577 768 (-69676) := join (v:=7662071) (i:=130513) (s:=2768) (a:=577) (n:=384) (m:=384) (z:=(-41093)) (w:=(-28583)) t424900_424902 t424902_424904
private theorem t424897_424904 : SumOk 7662071 130513 2768 1 1344 8812 := join (v:=7662071) (i:=130513) (s:=2768) (a:=1) (n:=576) (m:=768) (z:=78488) (w:=(-69676)) t424897_424900 t424900_424904
private theorem t424904_424905 : SumOk 7662071 130513 2768 1345 192 (-1008) := Fast.checkedFast (by decide +kernel)
private theorem t424905_424906 : SumOk 7662071 130513 2768 1537 192 (-13516) := Fast.checkedFast (by decide +kernel)
private theorem t424904_424906 : SumOk 7662071 130513 2768 1345 384 (-14524) := join (v:=7662071) (i:=130513) (s:=2768) (a:=1345) (n:=192) (m:=192) (z:=(-1008)) (w:=(-13516)) t424904_424905 t424905_424906
private theorem t424906_424907 : SumOk 7662071 130513 2768 1729 192 2039 := Fast.checkedFast (by decide +kernel)
private theorem t424907_424908 : SumOk 7662071 130513 2768 1921 192 5350 := Fast.checkedFast (by decide +kernel)
private theorem t424906_424908 : SumOk 7662071 130513 2768 1729 384 7389 := join (v:=7662071) (i:=130513) (s:=2768) (a:=1729) (n:=192) (m:=192) (z:=2039) (w:=5350) t424906_424907 t424907_424908
private theorem t424904_424908 : SumOk 7662071 130513 2768 1345 768 (-7135) := join (v:=7662071) (i:=130513) (s:=2768) (a:=1345) (n:=384) (m:=384) (z:=(-14524)) (w:=7389) t424904_424906 t424906_424908
private theorem t424908_424909 : SumOk 7662071 130513 2768 2113 192 1244 := Fast.checkedFast (by decide +kernel)
private theorem t424909_424910 : SumOk 7662071 130513 2768 2305 192 497 := Fast.checkedFast (by decide +kernel)
private theorem t424908_424910 : SumOk 7662071 130513 2768 2113 384 1741 := join (v:=7662071) (i:=130513) (s:=2768) (a:=2113) (n:=192) (m:=192) (z:=1244) (w:=497) t424908_424909 t424909_424910
private theorem t424910_424911 : SumOk 7662071 130513 2768 2497 192 (-801) := Fast.checkedFast (by decide +kernel)
private theorem t424911_424912 : SumOk 7662071 130513 2768 2689 80 (-2616) := Fast.checkedFast (by decide +kernel)
private theorem t424910_424912 : SumOk 7662071 130513 2768 2497 272 (-3417) := join (v:=7662071) (i:=130513) (s:=2768) (a:=2497) (n:=192) (m:=80) (z:=(-801)) (w:=(-2616)) t424910_424911 t424911_424912
private theorem t424908_424912 : SumOk 7662071 130513 2768 2113 656 (-1676) := join (v:=7662071) (i:=130513) (s:=2768) (a:=2113) (n:=384) (m:=272) (z:=1741) (w:=(-3417)) t424908_424910 t424910_424912
private theorem t424904_424912 : SumOk 7662071 130513 2768 1345 1424 (-8811) := join (v:=7662071) (i:=130513) (s:=2768) (a:=1345) (n:=768) (m:=656) (z:=(-7135)) (w:=(-1676)) t424904_424908 t424908_424912
private theorem t424897_424912 : SumOk 7662071 130513 2768 1 2768 1 := join (v:=7662071) (i:=130513) (s:=2768) (a:=1) (n:=1344) (m:=1424) (z:=8812) (w:=(-8811)) t424897_424904 t424904_424912
public theorem p13 : SumOk 7662071 130513 2768 1 2768 1 := t424897_424912
private theorem t424912_424913 : SumOk 7661837 130517 2768 1 192 (-105350) := Fast.checkedFast (by decide +kernel)
private theorem t424913_424914 : SumOk 7661837 130517 2768 193 192 111551 := Fast.checkedFast (by decide +kernel)
private theorem t424914_424915 : SumOk 7661837 130517 2768 385 192 72290 := Fast.checkedFast (by decide +kernel)
private theorem t424913_424915 : SumOk 7661837 130517 2768 193 384 183841 := join (v:=7661837) (i:=130517) (s:=2768) (a:=193) (n:=192) (m:=192) (z:=111551) (w:=72290) t424913_424914 t424914_424915
private theorem t424912_424915 : SumOk 7661837 130517 2768 1 576 78491 := join (v:=7661837) (i:=130517) (s:=2768) (a:=1) (n:=192) (m:=384) (z:=(-105350)) (w:=183841) t424912_424913 t424913_424915
private theorem t424915_424916 : SumOk 7661837 130517 2768 577 192 (-77220) := Fast.checkedFast (by decide +kernel)
private theorem t424916_424917 : SumOk 7661837 130517 2768 769 192 36136 := Fast.checkedFast (by decide +kernel)
private theorem t424915_424917 : SumOk 7661837 130517 2768 577 384 (-41084) := join (v:=7661837) (i:=130517) (s:=2768) (a:=577) (n:=192) (m:=192) (z:=(-77220)) (w:=36136) t424915_424916 t424916_424917
private theorem t424917_424918 : SumOk 7661837 130517 2768 961 192 (-51446) := Fast.checkedFast (by decide +kernel)
private theorem t424918_424919 : SumOk 7661837 130517 2768 1153 192 22859 := Fast.checkedFast (by decide +kernel)
private theorem t424917_424919 : SumOk 7661837 130517 2768 961 384 (-28587) := join (v:=7661837) (i:=130517) (s:=2768) (a:=961) (n:=192) (m:=192) (z:=(-51446)) (w:=22859) t424917_424918 t424918_424919
private theorem t424915_424919 : SumOk 7661837 130517 2768 577 768 (-69671) := join (v:=7661837) (i:=130517) (s:=2768) (a:=577) (n:=384) (m:=384) (z:=(-41084)) (w:=(-28587)) t424915_424917 t424917_424919
private theorem t424912_424919 : SumOk 7661837 130517 2768 1 1344 8820 := join (v:=7661837) (i:=130517) (s:=2768) (a:=1) (n:=576) (m:=768) (z:=78491) (w:=(-69671)) t424912_424915 t424915_424919
private theorem t424919_424920 : SumOk 7661837 130517 2768 1345 192 (-1012) := Fast.checkedFast (by decide +kernel)
private theorem t424920_424921 : SumOk 7661837 130517 2768 1537 192 (-13513) := Fast.checkedFast (by decide +kernel)
private theorem t424919_424921 : SumOk 7661837 130517 2768 1345 384 (-14525) := join (v:=7661837) (i:=130517) (s:=2768) (a:=1345) (n:=192) (m:=192) (z:=(-1012)) (w:=(-13513)) t424919_424920 t424920_424921
private theorem t424921_424922 : SumOk 7661837 130517 2768 1729 192 2030 := Fast.checkedFast (by decide +kernel)
private theorem t424922_424923 : SumOk 7661837 130517 2768 1921 192 5353 := Fast.checkedFast (by decide +kernel)
private theorem t424921_424923 : SumOk 7661837 130517 2768 1729 384 7383 := join (v:=7661837) (i:=130517) (s:=2768) (a:=1729) (n:=192) (m:=192) (z:=2030) (w:=5353) t424921_424922 t424922_424923
private theorem t424919_424923 : SumOk 7661837 130517 2768 1345 768 (-7142) := join (v:=7661837) (i:=130517) (s:=2768) (a:=1345) (n:=384) (m:=384) (z:=(-14525)) (w:=7383) t424919_424921 t424921_424923
private theorem t424923_424924 : SumOk 7661837 130517 2768 2113 192 1241 := Fast.checkedFast (by decide +kernel)
private theorem t424924_424925 : SumOk 7661837 130517 2768 2305 192 496 := Fast.checkedFast (by decide +kernel)
private theorem t424923_424925 : SumOk 7661837 130517 2768 2113 384 1737 := join (v:=7661837) (i:=130517) (s:=2768) (a:=2113) (n:=192) (m:=192) (z:=1241) (w:=496) t424923_424924 t424924_424925
private theorem t424925_424926 : SumOk 7661837 130517 2768 2497 192 (-801) := Fast.checkedFast (by decide +kernel)
private theorem t424926_424927 : SumOk 7661837 130517 2768 2689 80 (-2613) := Fast.checkedFast (by decide +kernel)
private theorem t424925_424927 : SumOk 7661837 130517 2768 2497 272 (-3414) := join (v:=7661837) (i:=130517) (s:=2768) (a:=2497) (n:=192) (m:=80) (z:=(-801)) (w:=(-2613)) t424925_424926 t424926_424927
private theorem t424923_424927 : SumOk 7661837 130517 2768 2113 656 (-1677) := join (v:=7661837) (i:=130517) (s:=2768) (a:=2113) (n:=384) (m:=272) (z:=1737) (w:=(-3414)) t424923_424925 t424925_424927
private theorem t424919_424927 : SumOk 7661837 130517 2768 1345 1424 (-8819) := join (v:=7661837) (i:=130517) (s:=2768) (a:=1345) (n:=768) (m:=656) (z:=(-7142)) (w:=(-1677)) t424919_424923 t424923_424927
private theorem t424912_424927 : SumOk 7661837 130517 2768 1 2768 1 := join (v:=7661837) (i:=130517) (s:=2768) (a:=1) (n:=1344) (m:=1424) (z:=8820) (w:=(-8819)) t424912_424919 t424919_424927
public theorem p14 : SumOk 7661837 130517 2768 1 2768 1 := t424912_424927
private theorem t424927_424928 : SumOk 7661484 130523 2767 1 192 (-105354) := Fast.checkedFast (by decide +kernel)
private theorem t424928_424929 : SumOk 7661484 130523 2767 193 192 111557 := Fast.checkedFast (by decide +kernel)
private theorem t424929_424930 : SumOk 7661484 130523 2767 385 192 72302 := Fast.checkedFast (by decide +kernel)
private theorem t424928_424930 : SumOk 7661484 130523 2767 193 384 183859 := join (v:=7661484) (i:=130523) (s:=2767) (a:=193) (n:=192) (m:=192) (z:=111557) (w:=72302) t424928_424929 t424929_424930
private theorem t424927_424930 : SumOk 7661484 130523 2767 1 576 78505 := join (v:=7661484) (i:=130523) (s:=2767) (a:=1) (n:=192) (m:=384) (z:=(-105354)) (w:=183859) t424927_424928 t424928_424930
private theorem t424930_424931 : SumOk 7661484 130523 2767 577 192 (-77226) := Fast.checkedFast (by decide +kernel)
private theorem t424931_424932 : SumOk 7661484 130523 2767 769 192 36133 := Fast.checkedFast (by decide +kernel)
private theorem t424930_424932 : SumOk 7661484 130523 2767 577 384 (-41093) := join (v:=7661484) (i:=130523) (s:=2767) (a:=577) (n:=192) (m:=192) (z:=(-77226)) (w:=36133) t424930_424931 t424931_424932
private theorem t424932_424933 : SumOk 7661484 130523 2767 961 192 (-51452) := Fast.checkedFast (by decide +kernel)
private theorem t424933_424934 : SumOk 7661484 130523 2767 1153 192 22872 := Fast.checkedFast (by decide +kernel)
private theorem t424932_424934 : SumOk 7661484 130523 2767 961 384 (-28580) := join (v:=7661484) (i:=130523) (s:=2767) (a:=961) (n:=192) (m:=192) (z:=(-51452)) (w:=22872) t424932_424933 t424933_424934
private theorem t424930_424934 : SumOk 7661484 130523 2767 577 768 (-69673) := join (v:=7661484) (i:=130523) (s:=2767) (a:=577) (n:=384) (m:=384) (z:=(-41093)) (w:=(-28580)) t424930_424932 t424932_424934
private theorem t424927_424934 : SumOk 7661484 130523 2767 1 1344 8832 := join (v:=7661484) (i:=130523) (s:=2767) (a:=1) (n:=576) (m:=768) (z:=78505) (w:=(-69673)) t424927_424930 t424930_424934
private theorem t424934_424935 : SumOk 7661484 130523 2767 1345 192 (-1030) := Fast.checkedFast (by decide +kernel)
private theorem t424935_424936 : SumOk 7661484 130523 2767 1537 192 (-13516) := Fast.checkedFast (by decide +kernel)
private theorem t424934_424936 : SumOk 7661484 130523 2767 1345 384 (-14546) := join (v:=7661484) (i:=130523) (s:=2767) (a:=1345) (n:=192) (m:=192) (z:=(-1030)) (w:=(-13516)) t424934_424935 t424935_424936
private theorem t424936_424937 : SumOk 7661484 130523 2767 1729 192 2037 := Fast.checkedFast (by decide +kernel)
private theorem t424937_424938 : SumOk 7661484 130523 2767 1921 192 5358 := Fast.checkedFast (by decide +kernel)
private theorem t424936_424938 : SumOk 7661484 130523 2767 1729 384 7395 := join (v:=7661484) (i:=130523) (s:=2767) (a:=1729) (n:=192) (m:=192) (z:=2037) (w:=5358) t424936_424937 t424937_424938
private theorem t424934_424938 : SumOk 7661484 130523 2767 1345 768 (-7151) := join (v:=7661484) (i:=130523) (s:=2767) (a:=1345) (n:=384) (m:=384) (z:=(-14546)) (w:=7395) t424934_424936 t424936_424938
private theorem t424938_424939 : SumOk 7661484 130523 2767 2113 192 1235 := Fast.checkedFast (by decide +kernel)
private theorem t424939_424940 : SumOk 7661484 130523 2767 2305 192 488 := Fast.checkedFast (by decide +kernel)
private theorem t424938_424940 : SumOk 7661484 130523 2767 2113 384 1723 := join (v:=7661484) (i:=130523) (s:=2767) (a:=2113) (n:=192) (m:=192) (z:=1235) (w:=488) t424938_424939 t424939_424940
private theorem t424940_424941 : SumOk 7661484 130523 2767 2497 192 (-800) := Fast.checkedFast (by decide +kernel)
private theorem t424941_424942 : SumOk 7661484 130523 2767 2689 79 (-2603) := Fast.checkedFast (by decide +kernel)
private theorem t424940_424942 : SumOk 7661484 130523 2767 2497 271 (-3403) := join (v:=7661484) (i:=130523) (s:=2767) (a:=2497) (n:=192) (m:=79) (z:=(-800)) (w:=(-2603)) t424940_424941 t424941_424942
private theorem t424938_424942 : SumOk 7661484 130523 2767 2113 655 (-1680) := join (v:=7661484) (i:=130523) (s:=2767) (a:=2113) (n:=384) (m:=271) (z:=1723) (w:=(-3403)) t424938_424940 t424940_424942
private theorem t424934_424942 : SumOk 7661484 130523 2767 1345 1423 (-8831) := join (v:=7661484) (i:=130523) (s:=2767) (a:=1345) (n:=768) (m:=655) (z:=(-7151)) (w:=(-1680)) t424934_424938 t424938_424942
private theorem t424927_424942 : SumOk 7661484 130523 2767 1 2767 1 := join (v:=7661484) (i:=130523) (s:=2767) (a:=1) (n:=1344) (m:=1423) (z:=8832) (w:=(-8831)) t424927_424934 t424934_424942
public theorem p15 : SumOk 7661484 130523 2767 1 2767 1 := t424927_424942
private theorem t424942_424943 : SumOk 7661015 130531 2767 1 192 (-105360) := Fast.checkedFast (by decide +kernel)
private theorem t424943_424944 : SumOk 7661015 130531 2767 193 192 111559 := Fast.checkedFast (by decide +kernel)
private theorem t424944_424945 : SumOk 7661015 130531 2767 385 192 72301 := Fast.checkedFast (by decide +kernel)
private theorem t424943_424945 : SumOk 7661015 130531 2767 193 384 183860 := join (v:=7661015) (i:=130531) (s:=2767) (a:=193) (n:=192) (m:=192) (z:=111559) (w:=72301) t424943_424944 t424944_424945
private theorem t424942_424945 : SumOk 7661015 130531 2767 1 576 78500 := join (v:=7661015) (i:=130531) (s:=2767) (a:=1) (n:=192) (m:=384) (z:=(-105360)) (w:=183860) t424942_424943 t424943_424945
private theorem t424945_424946 : SumOk 7661015 130531 2767 577 192 (-77235) := Fast.checkedFast (by decide +kernel)
private theorem t424946_424947 : SumOk 7661015 130531 2767 769 192 36136 := Fast.checkedFast (by decide +kernel)
private theorem t424945_424947 : SumOk 7661015 130531 2767 577 384 (-41099) := join (v:=7661015) (i:=130531) (s:=2767) (a:=577) (n:=192) (m:=192) (z:=(-77235)) (w:=36136) t424945_424946 t424946_424947
private theorem t424947_424948 : SumOk 7661015 130531 2767 961 192 (-51453) := Fast.checkedFast (by decide +kernel)
private theorem t424948_424949 : SumOk 7661015 130531 2767 1153 192 22871 := Fast.checkedFast (by decide +kernel)
private theorem t424947_424949 : SumOk 7661015 130531 2767 961 384 (-28582) := join (v:=7661015) (i:=130531) (s:=2767) (a:=961) (n:=192) (m:=192) (z:=(-51453)) (w:=22871) t424947_424948 t424948_424949
private theorem t424945_424949 : SumOk 7661015 130531 2767 577 768 (-69681) := join (v:=7661015) (i:=130531) (s:=2767) (a:=577) (n:=384) (m:=384) (z:=(-41099)) (w:=(-28582)) t424945_424947 t424947_424949
private theorem t424942_424949 : SumOk 7661015 130531 2767 1 1344 8819 := join (v:=7661015) (i:=130531) (s:=2767) (a:=1) (n:=576) (m:=768) (z:=78500) (w:=(-69681)) t424942_424945 t424945_424949
private theorem t424949_424950 : SumOk 7661015 130531 2767 1345 192 (-1018) := Fast.checkedFast (by decide +kernel)
private theorem t424950_424951 : SumOk 7661015 130531 2767 1537 192 (-13516) := Fast.checkedFast (by decide +kernel)
private theorem t424949_424951 : SumOk 7661015 130531 2767 1345 384 (-14534) := join (v:=7661015) (i:=130531) (s:=2767) (a:=1345) (n:=192) (m:=192) (z:=(-1018)) (w:=(-13516)) t424949_424950 t424950_424951
private theorem t424951_424952 : SumOk 7661015 130531 2767 1729 192 2030 := Fast.checkedFast (by decide +kernel)
private theorem t424952_424953 : SumOk 7661015 130531 2767 1921 192 5372 := Fast.checkedFast (by decide +kernel)
private theorem t424951_424953 : SumOk 7661015 130531 2767 1729 384 7402 := join (v:=7661015) (i:=130531) (s:=2767) (a:=1729) (n:=192) (m:=192) (z:=2030) (w:=5372) t424951_424952 t424952_424953
private theorem t424949_424953 : SumOk 7661015 130531 2767 1345 768 (-7132) := join (v:=7661015) (i:=130531) (s:=2767) (a:=1345) (n:=384) (m:=384) (z:=(-14534)) (w:=7402) t424949_424951 t424951_424953
private theorem t424953_424954 : SumOk 7661015 130531 2767 2113 192 1244 := Fast.checkedFast (by decide +kernel)
private theorem t424954_424955 : SumOk 7661015 130531 2767 2305 192 478 := Fast.checkedFast (by decide +kernel)
private theorem t424953_424955 : SumOk 7661015 130531 2767 2113 384 1722 := join (v:=7661015) (i:=130531) (s:=2767) (a:=2113) (n:=192) (m:=192) (z:=1244) (w:=478) t424953_424954 t424954_424955
private theorem t424955_424956 : SumOk 7661015 130531 2767 2497 192 (-810) := Fast.checkedFast (by decide +kernel)
private theorem t424956_424957 : SumOk 7661015 130531 2767 2689 79 (-2598) := Fast.checkedFast (by decide +kernel)
private theorem t424955_424957 : SumOk 7661015 130531 2767 2497 271 (-3408) := join (v:=7661015) (i:=130531) (s:=2767) (a:=2497) (n:=192) (m:=79) (z:=(-810)) (w:=(-2598)) t424955_424956 t424956_424957
private theorem t424953_424957 : SumOk 7661015 130531 2767 2113 655 (-1686) := join (v:=7661015) (i:=130531) (s:=2767) (a:=2113) (n:=384) (m:=271) (z:=1722) (w:=(-3408)) t424953_424955 t424955_424957
private theorem t424949_424957 : SumOk 7661015 130531 2767 1345 1423 (-8818) := join (v:=7661015) (i:=130531) (s:=2767) (a:=1345) (n:=768) (m:=655) (z:=(-7132)) (w:=(-1686)) t424949_424953 t424953_424957
private theorem t424942_424957 : SumOk 7661015 130531 2767 1 2767 1 := join (v:=7661015) (i:=130531) (s:=2767) (a:=1) (n:=1344) (m:=1423) (z:=8819) (w:=(-8818)) t424942_424949 t424949_424957
public theorem p16 : SumOk 7661015 130531 2767 1 2767 1 := t424942_424957
private theorem t424957_424958 : SumOk 7660076 130547 2767 1 192 (-105304) := Fast.checkedFast (by decide +kernel)
private theorem t424958_424959 : SumOk 7660076 130547 2767 193 192 111515 := Fast.checkedFast (by decide +kernel)
private theorem t424959_424960 : SumOk 7660076 130547 2767 385 192 72269 := Fast.checkedFast (by decide +kernel)
private theorem t424958_424960 : SumOk 7660076 130547 2767 193 384 183784 := join (v:=7660076) (i:=130547) (s:=2767) (a:=193) (n:=192) (m:=192) (z:=111515) (w:=72269) t424958_424959 t424959_424960
private theorem t424957_424960 : SumOk 7660076 130547 2767 1 576 78480 := join (v:=7660076) (i:=130547) (s:=2767) (a:=1) (n:=192) (m:=384) (z:=(-105304)) (w:=183784) t424957_424958 t424958_424960
private theorem t424960_424961 : SumOk 7660076 130547 2767 577 192 (-77219) := Fast.checkedFast (by decide +kernel)
private theorem t424961_424962 : SumOk 7660076 130547 2767 769 192 36125 := Fast.checkedFast (by decide +kernel)
private theorem t424960_424962 : SumOk 7660076 130547 2767 577 384 (-41094) := join (v:=7660076) (i:=130547) (s:=2767) (a:=577) (n:=192) (m:=192) (z:=(-77219)) (w:=36125) t424960_424961 t424961_424962
private theorem t424962_424963 : SumOk 7660076 130547 2767 961 192 (-51429) := Fast.checkedFast (by decide +kernel)
private theorem t424963_424964 : SumOk 7660076 130547 2767 1153 192 22871 := Fast.checkedFast (by decide +kernel)
private theorem t424962_424964 : SumOk 7660076 130547 2767 961 384 (-28558) := join (v:=7660076) (i:=130547) (s:=2767) (a:=961) (n:=192) (m:=192) (z:=(-51429)) (w:=22871) t424962_424963 t424963_424964
private theorem t424960_424964 : SumOk 7660076 130547 2767 577 768 (-69652) := join (v:=7660076) (i:=130547) (s:=2767) (a:=577) (n:=384) (m:=384) (z:=(-41094)) (w:=(-28558)) t424960_424962 t424962_424964
private theorem t424957_424964 : SumOk 7660076 130547 2767 1 1344 8828 := join (v:=7660076) (i:=130547) (s:=2767) (a:=1) (n:=576) (m:=768) (z:=78480) (w:=(-69652)) t424957_424960 t424960_424964
private theorem t424964_424965 : SumOk 7660076 130547 2767 1345 192 (-1026) := Fast.checkedFast (by decide +kernel)
private theorem t424965_424966 : SumOk 7660076 130547 2767 1537 192 (-13507) := Fast.checkedFast (by decide +kernel)
private theorem t424964_424966 : SumOk 7660076 130547 2767 1345 384 (-14533) := join (v:=7660076) (i:=130547) (s:=2767) (a:=1345) (n:=192) (m:=192) (z:=(-1026)) (w:=(-13507)) t424964_424965 t424965_424966
private theorem t424966_424967 : SumOk 7660076 130547 2767 1729 192 2033 := Fast.checkedFast (by decide +kernel)
private theorem t424967_424968 : SumOk 7660076 130547 2767 1921 192 5352 := Fast.checkedFast (by decide +kernel)
private theorem t424966_424968 : SumOk 7660076 130547 2767 1729 384 7385 := join (v:=7660076) (i:=130547) (s:=2767) (a:=1729) (n:=192) (m:=192) (z:=2033) (w:=5352) t424966_424967 t424967_424968
private theorem t424964_424968 : SumOk 7660076 130547 2767 1345 768 (-7148) := join (v:=7660076) (i:=130547) (s:=2767) (a:=1345) (n:=384) (m:=384) (z:=(-14533)) (w:=7385) t424964_424966 t424966_424968
private theorem t424968_424969 : SumOk 7660076 130547 2767 2113 192 1257 := Fast.checkedFast (by decide +kernel)
private theorem t424969_424970 : SumOk 7660076 130547 2767 2305 192 479 := Fast.checkedFast (by decide +kernel)
private theorem t424968_424970 : SumOk 7660076 130547 2767 2113 384 1736 := join (v:=7660076) (i:=130547) (s:=2767) (a:=2113) (n:=192) (m:=192) (z:=1257) (w:=479) t424968_424969 t424969_424970
private theorem t424970_424971 : SumOk 7660076 130547 2767 2497 192 (-827) := Fast.checkedFast (by decide +kernel)
private theorem t424971_424972 : SumOk 7660076 130547 2767 2689 79 (-2588) := Fast.checkedFast (by decide +kernel)
private theorem t424970_424972 : SumOk 7660076 130547 2767 2497 271 (-3415) := join (v:=7660076) (i:=130547) (s:=2767) (a:=2497) (n:=192) (m:=79) (z:=(-827)) (w:=(-2588)) t424970_424971 t424971_424972
private theorem t424968_424972 : SumOk 7660076 130547 2767 2113 655 (-1679) := join (v:=7660076) (i:=130547) (s:=2767) (a:=2113) (n:=384) (m:=271) (z:=1736) (w:=(-3415)) t424968_424970 t424970_424972
private theorem t424964_424972 : SumOk 7660076 130547 2767 1345 1423 (-8827) := join (v:=7660076) (i:=130547) (s:=2767) (a:=1345) (n:=768) (m:=655) (z:=(-7148)) (w:=(-1679)) t424964_424968 t424968_424972
private theorem t424957_424972 : SumOk 7660076 130547 2767 1 2767 1 := join (v:=7660076) (i:=130547) (s:=2767) (a:=1) (n:=1344) (m:=1423) (z:=8828) (w:=(-8827)) t424957_424964 t424964_424972
public theorem p17 : SumOk 7660076 130547 2767 1 2767 1 := t424957_424972
private theorem t424972_424973 : SumOk 7659724 130553 2767 1 192 (-105305) := Fast.checkedFast (by decide +kernel)
private theorem t424973_424974 : SumOk 7659724 130553 2767 193 192 111507 := Fast.checkedFast (by decide +kernel)
private theorem t424974_424975 : SumOk 7659724 130553 2767 385 192 72281 := Fast.checkedFast (by decide +kernel)
private theorem t424973_424975 : SumOk 7659724 130553 2767 193 384 183788 := join (v:=7659724) (i:=130553) (s:=2767) (a:=193) (n:=192) (m:=192) (z:=111507) (w:=72281) t424973_424974 t424974_424975
private theorem t424972_424975 : SumOk 7659724 130553 2767 1 576 78483 := join (v:=7659724) (i:=130553) (s:=2767) (a:=1) (n:=192) (m:=384) (z:=(-105305)) (w:=183788) t424972_424973 t424973_424975
private theorem t424975_424976 : SumOk 7659724 130553 2767 577 192 (-77214) := Fast.checkedFast (by decide +kernel)
private theorem t424976_424977 : SumOk 7659724 130553 2767 769 192 36120 := Fast.checkedFast (by decide +kernel)
private theorem t424975_424977 : SumOk 7659724 130553 2767 577 384 (-41094) := join (v:=7659724) (i:=130553) (s:=2767) (a:=577) (n:=192) (m:=192) (z:=(-77214)) (w:=36120) t424975_424976 t424976_424977
private theorem t424977_424978 : SumOk 7659724 130553 2767 961 192 (-51432) := Fast.checkedFast (by decide +kernel)
private theorem t424978_424979 : SumOk 7659724 130553 2767 1153 192 22859 := Fast.checkedFast (by decide +kernel)
private theorem t424977_424979 : SumOk 7659724 130553 2767 961 384 (-28573) := join (v:=7659724) (i:=130553) (s:=2767) (a:=961) (n:=192) (m:=192) (z:=(-51432)) (w:=22859) t424977_424978 t424978_424979
private theorem t424975_424979 : SumOk 7659724 130553 2767 577 768 (-69667) := join (v:=7659724) (i:=130553) (s:=2767) (a:=577) (n:=384) (m:=384) (z:=(-41094)) (w:=(-28573)) t424975_424977 t424977_424979
private theorem t424972_424979 : SumOk 7659724 130553 2767 1 1344 8816 := join (v:=7659724) (i:=130553) (s:=2767) (a:=1) (n:=576) (m:=768) (z:=78483) (w:=(-69667)) t424972_424975 t424975_424979
private theorem t424979_424980 : SumOk 7659724 130553 2767 1345 192 (-1014) := Fast.checkedFast (by decide +kernel)
private theorem t424980_424981 : SumOk 7659724 130553 2767 1537 192 (-13508) := Fast.checkedFast (by decide +kernel)
private theorem t424979_424981 : SumOk 7659724 130553 2767 1345 384 (-14522) := join (v:=7659724) (i:=130553) (s:=2767) (a:=1345) (n:=192) (m:=192) (z:=(-1014)) (w:=(-13508)) t424979_424980 t424980_424981
private theorem t424981_424982 : SumOk 7659724 130553 2767 1729 192 2031 := Fast.checkedFast (by decide +kernel)
private theorem t424982_424983 : SumOk 7659724 130553 2767 1921 192 5354 := Fast.checkedFast (by decide +kernel)
private theorem t424981_424983 : SumOk 7659724 130553 2767 1729 384 7385 := join (v:=7659724) (i:=130553) (s:=2767) (a:=1729) (n:=192) (m:=192) (z:=2031) (w:=5354) t424981_424982 t424982_424983
private theorem t424979_424983 : SumOk 7659724 130553 2767 1345 768 (-7137) := join (v:=7659724) (i:=130553) (s:=2767) (a:=1345) (n:=384) (m:=384) (z:=(-14522)) (w:=7385) t424979_424981 t424981_424983
private theorem t424983_424984 : SumOk 7659724 130553 2767 2113 192 1259 := Fast.checkedFast (by decide +kernel)
private theorem t424984_424985 : SumOk 7659724 130553 2767 2305 192 482 := Fast.checkedFast (by decide +kernel)
private theorem t424983_424985 : SumOk 7659724 130553 2767 2113 384 1741 := join (v:=7659724) (i:=130553) (s:=2767) (a:=2113) (n:=192) (m:=192) (z:=1259) (w:=482) t424983_424984 t424984_424985
private theorem t424985_424986 : SumOk 7659724 130553 2767 2497 192 (-830) := Fast.checkedFast (by decide +kernel)
private theorem t424986_424987 : SumOk 7659724 130553 2767 2689 79 (-2589) := Fast.checkedFast (by decide +kernel)
private theorem t424985_424987 : SumOk 7659724 130553 2767 2497 271 (-3419) := join (v:=7659724) (i:=130553) (s:=2767) (a:=2497) (n:=192) (m:=79) (z:=(-830)) (w:=(-2589)) t424985_424986 t424986_424987
private theorem t424983_424987 : SumOk 7659724 130553 2767 2113 655 (-1678) := join (v:=7659724) (i:=130553) (s:=2767) (a:=2113) (n:=384) (m:=271) (z:=1741) (w:=(-3419)) t424983_424985 t424985_424987
private theorem t424979_424987 : SumOk 7659724 130553 2767 1345 1423 (-8815) := join (v:=7659724) (i:=130553) (s:=2767) (a:=1345) (n:=768) (m:=655) (z:=(-7137)) (w:=(-1678)) t424979_424983 t424983_424987
private theorem t424972_424987 : SumOk 7659724 130553 2767 1 2767 1 := join (v:=7659724) (i:=130553) (s:=2767) (a:=1) (n:=1344) (m:=1423) (z:=8816) (w:=(-8815)) t424972_424979 t424979_424987
public theorem p18 : SumOk 7659724 130553 2767 1 2767 1 := t424972_424987
end ButheNumeric.SparseBlock1106
