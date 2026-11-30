module
public import FastNumeric
namespace ButheNumeric.SparseBlock1101
private theorem t422784_422785 : SumOk 7756567 128923 2785 385 192 73528 := Fast.checkedFast (by decide +kernel)
private theorem t422785_422786 : SumOk 7756567 128923 2785 577 192 (-78167) := Fast.checkedFast (by decide +kernel)
private theorem t422786_422787 : SumOk 7756567 128923 2785 769 192 36457 := Fast.checkedFast (by decide +kernel)
private theorem t422785_422787 : SumOk 7756567 128923 2785 577 384 (-41710) := join (v:=7756567) (i:=128923) (s:=2785) (a:=577) (n:=192) (m:=192) (z:=(-78167)) (w:=36457) t422785_422786 t422786_422787
private theorem t422784_422787 : SumOk 7756567 128923 2785 385 576 31818 := join (v:=7756567) (i:=128923) (s:=2785) (a:=385) (n:=192) (m:=384) (z:=73528) (w:=(-41710)) t422784_422785 t422785_422787
private theorem t422787_422788 : SumOk 7756567 128923 2785 961 192 (-51999) := Fast.checkedFast (by decide +kernel)
private theorem t422788_422789 : SumOk 7756567 128923 2785 1153 192 22946 := Fast.checkedFast (by decide +kernel)
private theorem t422789_422790 : SumOk 7756567 128923 2785 1345 192 (-977) := Fast.checkedFast (by decide +kernel)
private theorem t422788_422790 : SumOk 7756567 128923 2785 1153 384 21969 := join (v:=7756567) (i:=128923) (s:=2785) (a:=1153) (n:=192) (m:=192) (z:=22946) (w:=(-977)) t422788_422789 t422789_422790
private theorem t422787_422790 : SumOk 7756567 128923 2785 961 576 (-30030) := join (v:=7756567) (i:=128923) (s:=2785) (a:=961) (n:=192) (m:=384) (z:=(-51999)) (w:=21969) t422787_422788 t422788_422790
private theorem t422784_422790 : SumOk 7756567 128923 2785 385 1152 1788 := join (v:=7756567) (i:=128923) (s:=2785) (a:=385) (n:=576) (m:=576) (z:=31818) (w:=(-30030)) t422784_422787 t422787_422790
private theorem t422790_422791 : SumOk 7756567 128923 2785 1537 192 (-13625) := Fast.checkedFast (by decide +kernel)
private theorem t422791_422792 : SumOk 7756567 128923 2785 1729 192 2238 := Fast.checkedFast (by decide +kernel)
private theorem t422792_422793 : SumOk 7756567 128923 2785 1921 192 5365 := Fast.checkedFast (by decide +kernel)
private theorem t422791_422793 : SumOk 7756567 128923 2785 1729 384 7603 := join (v:=7756567) (i:=128923) (s:=2785) (a:=1729) (n:=192) (m:=192) (z:=2238) (w:=5365) t422791_422792 t422792_422793
private theorem t422790_422793 : SumOk 7756567 128923 2785 1537 576 (-6022) := join (v:=7756567) (i:=128923) (s:=2785) (a:=1537) (n:=192) (m:=384) (z:=(-13625)) (w:=7603) t422790_422791 t422791_422793
private theorem t422793_422794 : SumOk 7756567 128923 2785 2113 192 580 := Fast.checkedFast (by decide +kernel)
private theorem t422794_422795 : SumOk 7756567 128923 2785 2305 192 1014 := Fast.checkedFast (by decide +kernel)
private theorem t422793_422795 : SumOk 7756567 128923 2785 2113 384 1594 := join (v:=7756567) (i:=128923) (s:=2785) (a:=2113) (n:=192) (m:=192) (z:=580) (w:=1014) t422793_422794 t422794_422795
private theorem t422795_422796 : SumOk 7756567 128923 2785 2497 192 (-96) := Fast.checkedFast (by decide +kernel)
private theorem t422796_422797 : SumOk 7756567 128923 2785 2689 97 (-3343) := Fast.checkedFast (by decide +kernel)
private theorem t422795_422797 : SumOk 7756567 128923 2785 2497 289 (-3439) := join (v:=7756567) (i:=128923) (s:=2785) (a:=2497) (n:=192) (m:=97) (z:=(-96)) (w:=(-3343)) t422795_422796 t422796_422797
private theorem t422793_422797 : SumOk 7756567 128923 2785 2113 673 (-1845) := join (v:=7756567) (i:=128923) (s:=2785) (a:=2113) (n:=384) (m:=289) (z:=1594) (w:=(-3439)) t422793_422795 t422795_422797
private theorem t422790_422797 : SumOk 7756567 128923 2785 1537 1249 (-7867) := join (v:=7756567) (i:=128923) (s:=2785) (a:=1537) (n:=576) (m:=673) (z:=(-6022)) (w:=(-1845)) t422790_422793 t422793_422797
private theorem t422784_422797 : SumOk 7756567 128923 2785 385 2401 (-6079) := join (v:=7756567) (i:=128923) (s:=2785) (a:=385) (n:=1152) (m:=1249) (z:=1788) (w:=(-7867)) t422784_422790 t422790_422797
public theorem p0 : SumOk 7756567 128923 2785 385 2401 (-6079) := t422784_422797
private theorem t422797_422798 : SumOk 7755605 128939 2784 1 192 (-106675) := Fast.checkedFast (by decide +kernel)
private theorem t422798_422799 : SumOk 7755605 128939 2784 193 192 112729 := Fast.checkedFast (by decide +kernel)
private theorem t422799_422800 : SumOk 7755605 128939 2784 385 192 73515 := Fast.checkedFast (by decide +kernel)
private theorem t422798_422800 : SumOk 7755605 128939 2784 193 384 186244 := join (v:=7755605) (i:=128939) (s:=2784) (a:=193) (n:=192) (m:=192) (z:=112729) (w:=73515) t422798_422799 t422799_422800
private theorem t422797_422800 : SumOk 7755605 128939 2784 1 576 79569 := join (v:=7755605) (i:=128939) (s:=2784) (a:=1) (n:=192) (m:=384) (z:=(-106675)) (w:=186244) t422797_422798 t422798_422800
private theorem t422800_422801 : SumOk 7755605 128939 2784 577 192 (-78136) := Fast.checkedFast (by decide +kernel)
private theorem t422801_422802 : SumOk 7755605 128939 2784 769 192 36450 := Fast.checkedFast (by decide +kernel)
private theorem t422800_422802 : SumOk 7755605 128939 2784 577 384 (-41686) := join (v:=7755605) (i:=128939) (s:=2784) (a:=577) (n:=192) (m:=192) (z:=(-78136)) (w:=36450) t422800_422801 t422801_422802
private theorem t422802_422803 : SumOk 7755605 128939 2784 961 192 (-51994) := Fast.checkedFast (by decide +kernel)
private theorem t422803_422804 : SumOk 7755605 128939 2784 1153 192 22966 := Fast.checkedFast (by decide +kernel)
private theorem t422802_422804 : SumOk 7755605 128939 2784 961 384 (-29028) := join (v:=7755605) (i:=128939) (s:=2784) (a:=961) (n:=192) (m:=192) (z:=(-51994)) (w:=22966) t422802_422803 t422803_422804
private theorem t422800_422804 : SumOk 7755605 128939 2784 577 768 (-70714) := join (v:=7755605) (i:=128939) (s:=2784) (a:=577) (n:=384) (m:=384) (z:=(-41686)) (w:=(-29028)) t422800_422802 t422802_422804
private theorem t422797_422804 : SumOk 7755605 128939 2784 1 1344 8855 := join (v:=7755605) (i:=128939) (s:=2784) (a:=1) (n:=576) (m:=768) (z:=79569) (w:=(-70714)) t422797_422800 t422800_422804
private theorem t422804_422805 : SumOk 7755605 128939 2784 1345 192 (-989) := Fast.checkedFast (by decide +kernel)
private theorem t422805_422806 : SumOk 7755605 128939 2784 1537 192 (-13624) := Fast.checkedFast (by decide +kernel)
private theorem t422804_422806 : SumOk 7755605 128939 2784 1345 384 (-14613) := join (v:=7755605) (i:=128939) (s:=2784) (a:=1345) (n:=192) (m:=192) (z:=(-989)) (w:=(-13624)) t422804_422805 t422805_422806
private theorem t422806_422807 : SumOk 7755605 128939 2784 1729 192 2226 := Fast.checkedFast (by decide +kernel)
private theorem t422807_422808 : SumOk 7755605 128939 2784 1921 192 5370 := Fast.checkedFast (by decide +kernel)
private theorem t422806_422808 : SumOk 7755605 128939 2784 1729 384 7596 := join (v:=7755605) (i:=128939) (s:=2784) (a:=1729) (n:=192) (m:=192) (z:=2226) (w:=5370) t422806_422807 t422807_422808
private theorem t422804_422808 : SumOk 7755605 128939 2784 1345 768 (-7017) := join (v:=7755605) (i:=128939) (s:=2784) (a:=1345) (n:=384) (m:=384) (z:=(-14613)) (w:=7596) t422804_422806 t422806_422808
private theorem t422808_422809 : SumOk 7755605 128939 2784 2113 192 586 := Fast.checkedFast (by decide +kernel)
private theorem t422809_422810 : SumOk 7755605 128939 2784 2305 192 1016 := Fast.checkedFast (by decide +kernel)
private theorem t422808_422810 : SumOk 7755605 128939 2784 2113 384 1602 := join (v:=7755605) (i:=128939) (s:=2784) (a:=2113) (n:=192) (m:=192) (z:=586) (w:=1016) t422808_422809 t422809_422810
private theorem t422810_422811 : SumOk 7755605 128939 2784 2497 192 (-107) := Fast.checkedFast (by decide +kernel)
private theorem t422811_422812 : SumOk 7755605 128939 2784 2689 96 (-3332) := Fast.checkedFast (by decide +kernel)
private theorem t422810_422812 : SumOk 7755605 128939 2784 2497 288 (-3439) := join (v:=7755605) (i:=128939) (s:=2784) (a:=2497) (n:=192) (m:=96) (z:=(-107)) (w:=(-3332)) t422810_422811 t422811_422812
private theorem t422808_422812 : SumOk 7755605 128939 2784 2113 672 (-1837) := join (v:=7755605) (i:=128939) (s:=2784) (a:=2113) (n:=384) (m:=288) (z:=1602) (w:=(-3439)) t422808_422810 t422810_422812
private theorem t422804_422812 : SumOk 7755605 128939 2784 1345 1440 (-8854) := join (v:=7755605) (i:=128939) (s:=2784) (a:=1345) (n:=768) (m:=672) (z:=(-7017)) (w:=(-1837)) t422804_422808 t422808_422812
private theorem t422797_422812 : SumOk 7755605 128939 2784 1 2784 1 := join (v:=7755605) (i:=128939) (s:=2784) (a:=1) (n:=1344) (m:=1440) (z:=8855) (w:=(-8854)) t422797_422804 t422804_422812
public theorem p1 : SumOk 7755605 128939 2784 1 2784 1 := t422797_422812
private theorem t422812_422813 : SumOk 7755485 128941 2784 1 192 (-106665) := Fast.checkedFast (by decide +kernel)
private theorem t422813_422814 : SumOk 7755485 128941 2784 193 192 112709 := Fast.checkedFast (by decide +kernel)
private theorem t422814_422815 : SumOk 7755485 128941 2784 385 192 73514 := Fast.checkedFast (by decide +kernel)
private theorem t422813_422815 : SumOk 7755485 128941 2784 193 384 186223 := join (v:=7755485) (i:=128941) (s:=2784) (a:=193) (n:=192) (m:=192) (z:=112709) (w:=73514) t422813_422814 t422814_422815
private theorem t422812_422815 : SumOk 7755485 128941 2784 1 576 79558 := join (v:=7755485) (i:=128941) (s:=2784) (a:=1) (n:=192) (m:=384) (z:=(-106665)) (w:=186223) t422812_422813 t422813_422815
private theorem t422815_422816 : SumOk 7755485 128941 2784 577 192 (-78141) := Fast.checkedFast (by decide +kernel)
private theorem t422816_422817 : SumOk 7755485 128941 2784 769 192 36446 := Fast.checkedFast (by decide +kernel)
private theorem t422815_422817 : SumOk 7755485 128941 2784 577 384 (-41695) := join (v:=7755485) (i:=128941) (s:=2784) (a:=577) (n:=192) (m:=192) (z:=(-78141)) (w:=36446) t422815_422816 t422816_422817
private theorem t422817_422818 : SumOk 7755485 128941 2784 961 192 (-51989) := Fast.checkedFast (by decide +kernel)
private theorem t422818_422819 : SumOk 7755485 128941 2784 1153 192 22969 := Fast.checkedFast (by decide +kernel)
private theorem t422817_422819 : SumOk 7755485 128941 2784 961 384 (-29020) := join (v:=7755485) (i:=128941) (s:=2784) (a:=961) (n:=192) (m:=192) (z:=(-51989)) (w:=22969) t422817_422818 t422818_422819
private theorem t422815_422819 : SumOk 7755485 128941 2784 577 768 (-70715) := join (v:=7755485) (i:=128941) (s:=2784) (a:=577) (n:=384) (m:=384) (z:=(-41695)) (w:=(-29020)) t422815_422817 t422817_422819
private theorem t422812_422819 : SumOk 7755485 128941 2784 1 1344 8843 := join (v:=7755485) (i:=128941) (s:=2784) (a:=1) (n:=576) (m:=768) (z:=79558) (w:=(-70715)) t422812_422815 t422815_422819
private theorem t422819_422820 : SumOk 7755485 128941 2784 1345 192 (-986) := Fast.checkedFast (by decide +kernel)
private theorem t422820_422821 : SumOk 7755485 128941 2784 1537 192 (-13618) := Fast.checkedFast (by decide +kernel)
private theorem t422819_422821 : SumOk 7755485 128941 2784 1345 384 (-14604) := join (v:=7755485) (i:=128941) (s:=2784) (a:=1345) (n:=192) (m:=192) (z:=(-986)) (w:=(-13618)) t422819_422820 t422820_422821
private theorem t422821_422822 : SumOk 7755485 128941 2784 1729 192 2232 := Fast.checkedFast (by decide +kernel)
private theorem t422822_422823 : SumOk 7755485 128941 2784 1921 192 5366 := Fast.checkedFast (by decide +kernel)
private theorem t422821_422823 : SumOk 7755485 128941 2784 1729 384 7598 := join (v:=7755485) (i:=128941) (s:=2784) (a:=1729) (n:=192) (m:=192) (z:=2232) (w:=5366) t422821_422822 t422822_422823
private theorem t422819_422823 : SumOk 7755485 128941 2784 1345 768 (-7006) := join (v:=7755485) (i:=128941) (s:=2784) (a:=1345) (n:=384) (m:=384) (z:=(-14604)) (w:=7598) t422819_422821 t422821_422823
private theorem t422823_422824 : SumOk 7755485 128941 2784 2113 192 585 := Fast.checkedFast (by decide +kernel)
private theorem t422824_422825 : SumOk 7755485 128941 2784 2305 192 1020 := Fast.checkedFast (by decide +kernel)
private theorem t422823_422825 : SumOk 7755485 128941 2784 2113 384 1605 := join (v:=7755485) (i:=128941) (s:=2784) (a:=2113) (n:=192) (m:=192) (z:=585) (w:=1020) t422823_422824 t422824_422825
private theorem t422825_422826 : SumOk 7755485 128941 2784 2497 192 (-111) := Fast.checkedFast (by decide +kernel)
private theorem t422826_422827 : SumOk 7755485 128941 2784 2689 96 (-3330) := Fast.checkedFast (by decide +kernel)
private theorem t422825_422827 : SumOk 7755485 128941 2784 2497 288 (-3441) := join (v:=7755485) (i:=128941) (s:=2784) (a:=2497) (n:=192) (m:=96) (z:=(-111)) (w:=(-3330)) t422825_422826 t422826_422827
private theorem t422823_422827 : SumOk 7755485 128941 2784 2113 672 (-1836) := join (v:=7755485) (i:=128941) (s:=2784) (a:=2113) (n:=384) (m:=288) (z:=1605) (w:=(-3441)) t422823_422825 t422825_422827
private theorem t422819_422827 : SumOk 7755485 128941 2784 1345 1440 (-8842) := join (v:=7755485) (i:=128941) (s:=2784) (a:=1345) (n:=768) (m:=672) (z:=(-7006)) (w:=(-1836)) t422819_422823 t422823_422827
private theorem t422812_422827 : SumOk 7755485 128941 2784 1 2784 1 := join (v:=7755485) (i:=128941) (s:=2784) (a:=1) (n:=1344) (m:=1440) (z:=8843) (w:=(-8842)) t422812_422819 t422819_422827
public theorem p2 : SumOk 7755485 128941 2784 1 2784 1 := t422812_422827
private theorem t422827_422828 : SumOk 7754883 128951 2784 1 192 (-106665) := Fast.checkedFast (by decide +kernel)
private theorem t422828_422829 : SumOk 7754883 128951 2784 193 192 112723 := Fast.checkedFast (by decide +kernel)
private theorem t422829_422830 : SumOk 7754883 128951 2784 385 192 73510 := Fast.checkedFast (by decide +kernel)
private theorem t422828_422830 : SumOk 7754883 128951 2784 193 384 186233 := join (v:=7754883) (i:=128951) (s:=2784) (a:=193) (n:=192) (m:=192) (z:=112723) (w:=73510) t422828_422829 t422829_422830
private theorem t422827_422830 : SumOk 7754883 128951 2784 1 576 79568 := join (v:=7754883) (i:=128951) (s:=2784) (a:=1) (n:=192) (m:=384) (z:=(-106665)) (w:=186233) t422827_422828 t422828_422830
private theorem t422830_422831 : SumOk 7754883 128951 2784 577 192 (-78127) := Fast.checkedFast (by decide +kernel)
private theorem t422831_422832 : SumOk 7754883 128951 2784 769 192 36432 := Fast.checkedFast (by decide +kernel)
private theorem t422830_422832 : SumOk 7754883 128951 2784 577 384 (-41695) := join (v:=7754883) (i:=128951) (s:=2784) (a:=577) (n:=192) (m:=192) (z:=(-78127)) (w:=36432) t422830_422831 t422831_422832
private theorem t422832_422833 : SumOk 7754883 128951 2784 961 192 (-51980) := Fast.checkedFast (by decide +kernel)
private theorem t422833_422834 : SumOk 7754883 128951 2784 1153 192 22962 := Fast.checkedFast (by decide +kernel)
private theorem t422832_422834 : SumOk 7754883 128951 2784 961 384 (-29018) := join (v:=7754883) (i:=128951) (s:=2784) (a:=961) (n:=192) (m:=192) (z:=(-51980)) (w:=22962) t422832_422833 t422833_422834
private theorem t422830_422834 : SumOk 7754883 128951 2784 577 768 (-70713) := join (v:=7754883) (i:=128951) (s:=2784) (a:=577) (n:=384) (m:=384) (z:=(-41695)) (w:=(-29018)) t422830_422832 t422832_422834
private theorem t422827_422834 : SumOk 7754883 128951 2784 1 1344 8855 := join (v:=7754883) (i:=128951) (s:=2784) (a:=1) (n:=576) (m:=768) (z:=79568) (w:=(-70713)) t422827_422830 t422830_422834
private theorem t422834_422835 : SumOk 7754883 128951 2784 1345 192 (-979) := Fast.checkedFast (by decide +kernel)
private theorem t422835_422836 : SumOk 7754883 128951 2784 1537 192 (-13617) := Fast.checkedFast (by decide +kernel)
private theorem t422834_422836 : SumOk 7754883 128951 2784 1345 384 (-14596) := join (v:=7754883) (i:=128951) (s:=2784) (a:=1345) (n:=192) (m:=192) (z:=(-979)) (w:=(-13617)) t422834_422835 t422835_422836
private theorem t422836_422837 : SumOk 7754883 128951 2784 1729 192 2238 := Fast.checkedFast (by decide +kernel)
private theorem t422837_422838 : SumOk 7754883 128951 2784 1921 192 5359 := Fast.checkedFast (by decide +kernel)
private theorem t422836_422838 : SumOk 7754883 128951 2784 1729 384 7597 := join (v:=7754883) (i:=128951) (s:=2784) (a:=1729) (n:=192) (m:=192) (z:=2238) (w:=5359) t422836_422837 t422837_422838
private theorem t422834_422838 : SumOk 7754883 128951 2784 1345 768 (-6999) := join (v:=7754883) (i:=128951) (s:=2784) (a:=1345) (n:=384) (m:=384) (z:=(-14596)) (w:=7597) t422834_422836 t422836_422838
private theorem t422838_422839 : SumOk 7754883 128951 2784 2113 192 574 := Fast.checkedFast (by decide +kernel)
private theorem t422839_422840 : SumOk 7754883 128951 2784 2305 192 1016 := Fast.checkedFast (by decide +kernel)
private theorem t422838_422840 : SumOk 7754883 128951 2784 2113 384 1590 := join (v:=7754883) (i:=128951) (s:=2784) (a:=2113) (n:=192) (m:=192) (z:=574) (w:=1016) t422838_422839 t422839_422840
private theorem t422840_422841 : SumOk 7754883 128951 2784 2497 192 (-114) := Fast.checkedFast (by decide +kernel)
private theorem t422841_422842 : SumOk 7754883 128951 2784 2689 96 (-3331) := Fast.checkedFast (by decide +kernel)
private theorem t422840_422842 : SumOk 7754883 128951 2784 2497 288 (-3445) := join (v:=7754883) (i:=128951) (s:=2784) (a:=2497) (n:=192) (m:=96) (z:=(-114)) (w:=(-3331)) t422840_422841 t422841_422842
private theorem t422838_422842 : SumOk 7754883 128951 2784 2113 672 (-1855) := join (v:=7754883) (i:=128951) (s:=2784) (a:=2113) (n:=384) (m:=288) (z:=1590) (w:=(-3445)) t422838_422840 t422840_422842
private theorem t422834_422842 : SumOk 7754883 128951 2784 1345 1440 (-8854) := join (v:=7754883) (i:=128951) (s:=2784) (a:=1345) (n:=768) (m:=672) (z:=(-6999)) (w:=(-1855)) t422834_422838 t422838_422842
private theorem t422827_422842 : SumOk 7754883 128951 2784 1 2784 1 := join (v:=7754883) (i:=128951) (s:=2784) (a:=1) (n:=1344) (m:=1440) (z:=8855) (w:=(-8854)) t422827_422834 t422834_422842
public theorem p3 : SumOk 7754883 128951 2784 1 2784 1 := t422827_422842
private theorem t422842_422843 : SumOk 7754402 128959 2784 1 192 (-106674) := Fast.checkedFast (by decide +kernel)
private theorem t422843_422844 : SumOk 7754402 128959 2784 193 192 112757 := Fast.checkedFast (by decide +kernel)
private theorem t422844_422845 : SumOk 7754402 128959 2784 385 192 73505 := Fast.checkedFast (by decide +kernel)
private theorem t422843_422845 : SumOk 7754402 128959 2784 193 384 186262 := join (v:=7754402) (i:=128959) (s:=2784) (a:=193) (n:=192) (m:=192) (z:=112757) (w:=73505) t422843_422844 t422844_422845
private theorem t422842_422845 : SumOk 7754402 128959 2784 1 576 79588 := join (v:=7754402) (i:=128959) (s:=2784) (a:=1) (n:=192) (m:=384) (z:=(-106674)) (w:=186262) t422842_422843 t422843_422845
private theorem t422845_422846 : SumOk 7754402 128959 2784 577 192 (-78126) := Fast.checkedFast (by decide +kernel)
private theorem t422846_422847 : SumOk 7754402 128959 2784 769 192 36446 := Fast.checkedFast (by decide +kernel)
private theorem t422845_422847 : SumOk 7754402 128959 2784 577 384 (-41680) := join (v:=7754402) (i:=128959) (s:=2784) (a:=577) (n:=192) (m:=192) (z:=(-78126)) (w:=36446) t422845_422846 t422846_422847
private theorem t422847_422848 : SumOk 7754402 128959 2784 961 192 (-51973) := Fast.checkedFast (by decide +kernel)
private theorem t422848_422849 : SumOk 7754402 128959 2784 1153 192 22958 := Fast.checkedFast (by decide +kernel)
private theorem t422847_422849 : SumOk 7754402 128959 2784 961 384 (-29015) := join (v:=7754402) (i:=128959) (s:=2784) (a:=961) (n:=192) (m:=192) (z:=(-51973)) (w:=22958) t422847_422848 t422848_422849
private theorem t422845_422849 : SumOk 7754402 128959 2784 577 768 (-70695) := join (v:=7754402) (i:=128959) (s:=2784) (a:=577) (n:=384) (m:=384) (z:=(-41680)) (w:=(-29015)) t422845_422847 t422847_422849
private theorem t422842_422849 : SumOk 7754402 128959 2784 1 1344 8893 := join (v:=7754402) (i:=128959) (s:=2784) (a:=1) (n:=576) (m:=768) (z:=79588) (w:=(-70695)) t422842_422845 t422845_422849
private theorem t422849_422850 : SumOk 7754402 128959 2784 1345 192 (-983) := Fast.checkedFast (by decide +kernel)
private theorem t422850_422851 : SumOk 7754402 128959 2784 1537 192 (-13616) := Fast.checkedFast (by decide +kernel)
private theorem t422849_422851 : SumOk 7754402 128959 2784 1345 384 (-14599) := join (v:=7754402) (i:=128959) (s:=2784) (a:=1345) (n:=192) (m:=192) (z:=(-983)) (w:=(-13616)) t422849_422850 t422850_422851
private theorem t422851_422852 : SumOk 7754402 128959 2784 1729 192 2231 := Fast.checkedFast (by decide +kernel)
private theorem t422852_422853 : SumOk 7754402 128959 2784 1921 192 5355 := Fast.checkedFast (by decide +kernel)
private theorem t422851_422853 : SumOk 7754402 128959 2784 1729 384 7586 := join (v:=7754402) (i:=128959) (s:=2784) (a:=1729) (n:=192) (m:=192) (z:=2231) (w:=5355) t422851_422852 t422852_422853
private theorem t422849_422853 : SumOk 7754402 128959 2784 1345 768 (-7013) := join (v:=7754402) (i:=128959) (s:=2784) (a:=1345) (n:=384) (m:=384) (z:=(-14599)) (w:=7586) t422849_422851 t422851_422853
private theorem t422853_422854 : SumOk 7754402 128959 2784 2113 192 572 := Fast.checkedFast (by decide +kernel)
private theorem t422854_422855 : SumOk 7754402 128959 2784 2305 192 1005 := Fast.checkedFast (by decide +kernel)
private theorem t422853_422855 : SumOk 7754402 128959 2784 2113 384 1577 := join (v:=7754402) (i:=128959) (s:=2784) (a:=2113) (n:=192) (m:=192) (z:=572) (w:=1005) t422853_422854 t422854_422855
private theorem t422855_422856 : SumOk 7754402 128959 2784 2497 192 (-121) := Fast.checkedFast (by decide +kernel)
private theorem t422856_422857 : SumOk 7754402 128959 2784 2689 96 (-3335) := Fast.checkedFast (by decide +kernel)
private theorem t422855_422857 : SumOk 7754402 128959 2784 2497 288 (-3456) := join (v:=7754402) (i:=128959) (s:=2784) (a:=2497) (n:=192) (m:=96) (z:=(-121)) (w:=(-3335)) t422855_422856 t422856_422857
private theorem t422853_422857 : SumOk 7754402 128959 2784 2113 672 (-1879) := join (v:=7754402) (i:=128959) (s:=2784) (a:=2113) (n:=384) (m:=288) (z:=1577) (w:=(-3456)) t422853_422855 t422855_422857
private theorem t422849_422857 : SumOk 7754402 128959 2784 1345 1440 (-8892) := join (v:=7754402) (i:=128959) (s:=2784) (a:=1345) (n:=768) (m:=672) (z:=(-7013)) (w:=(-1879)) t422849_422853 t422853_422857
private theorem t422842_422857 : SumOk 7754402 128959 2784 1 2784 1 := join (v:=7754402) (i:=128959) (s:=2784) (a:=1) (n:=1344) (m:=1440) (z:=8893) (w:=(-8892)) t422842_422849 t422849_422857
public theorem p4 : SumOk 7754402 128959 2784 1 2784 1 := t422842_422857
private theorem t422857_422858 : SumOk 7753801 128969 2784 1 192 (-106664) := Fast.checkedFast (by decide +kernel)
private theorem t422858_422859 : SumOk 7753801 128969 2784 193 192 112740 := Fast.checkedFast (by decide +kernel)
private theorem t422859_422860 : SumOk 7753801 128969 2784 385 192 73475 := Fast.checkedFast (by decide +kernel)
private theorem t422858_422860 : SumOk 7753801 128969 2784 193 384 186215 := join (v:=7753801) (i:=128969) (s:=2784) (a:=193) (n:=192) (m:=192) (z:=112740) (w:=73475) t422858_422859 t422859_422860
private theorem t422857_422860 : SumOk 7753801 128969 2784 1 576 79551 := join (v:=7753801) (i:=128969) (s:=2784) (a:=1) (n:=192) (m:=384) (z:=(-106664)) (w:=186215) t422857_422858 t422858_422860
private theorem t422860_422861 : SumOk 7753801 128969 2784 577 192 (-78120) := Fast.checkedFast (by decide +kernel)
private theorem t422861_422862 : SumOk 7753801 128969 2784 769 192 36432 := Fast.checkedFast (by decide +kernel)
private theorem t422860_422862 : SumOk 7753801 128969 2784 577 384 (-41688) := join (v:=7753801) (i:=128969) (s:=2784) (a:=577) (n:=192) (m:=192) (z:=(-78120)) (w:=36432) t422860_422861 t422861_422862
private theorem t422862_422863 : SumOk 7753801 128969 2784 961 192 (-51969) := Fast.checkedFast (by decide +kernel)
private theorem t422863_422864 : SumOk 7753801 128969 2784 1153 192 22961 := Fast.checkedFast (by decide +kernel)
private theorem t422862_422864 : SumOk 7753801 128969 2784 961 384 (-29008) := join (v:=7753801) (i:=128969) (s:=2784) (a:=961) (n:=192) (m:=192) (z:=(-51969)) (w:=22961) t422862_422863 t422863_422864
private theorem t422860_422864 : SumOk 7753801 128969 2784 577 768 (-70696) := join (v:=7753801) (i:=128969) (s:=2784) (a:=577) (n:=384) (m:=384) (z:=(-41688)) (w:=(-29008)) t422860_422862 t422862_422864
private theorem t422857_422864 : SumOk 7753801 128969 2784 1 1344 8855 := join (v:=7753801) (i:=128969) (s:=2784) (a:=1) (n:=576) (m:=768) (z:=79551) (w:=(-70696)) t422857_422860 t422860_422864
private theorem t422864_422865 : SumOk 7753801 128969 2784 1345 192 (-989) := Fast.checkedFast (by decide +kernel)
private theorem t422865_422866 : SumOk 7753801 128969 2784 1537 192 (-13608) := Fast.checkedFast (by decide +kernel)
private theorem t422864_422866 : SumOk 7753801 128969 2784 1345 384 (-14597) := join (v:=7753801) (i:=128969) (s:=2784) (a:=1345) (n:=192) (m:=192) (z:=(-989)) (w:=(-13608)) t422864_422865 t422865_422866
private theorem t422866_422867 : SumOk 7753801 128969 2784 1729 192 2229 := Fast.checkedFast (by decide +kernel)
private theorem t422867_422868 : SumOk 7753801 128969 2784 1921 192 5362 := Fast.checkedFast (by decide +kernel)
private theorem t422866_422868 : SumOk 7753801 128969 2784 1729 384 7591 := join (v:=7753801) (i:=128969) (s:=2784) (a:=1729) (n:=192) (m:=192) (z:=2229) (w:=5362) t422866_422867 t422867_422868
private theorem t422864_422868 : SumOk 7753801 128969 2784 1345 768 (-7006) := join (v:=7753801) (i:=128969) (s:=2784) (a:=1345) (n:=384) (m:=384) (z:=(-14597)) (w:=7591) t422864_422866 t422866_422868
private theorem t422868_422869 : SumOk 7753801 128969 2784 2113 192 596 := Fast.checkedFast (by decide +kernel)
private theorem t422869_422870 : SumOk 7753801 128969 2784 2305 192 998 := Fast.checkedFast (by decide +kernel)
private theorem t422868_422870 : SumOk 7753801 128969 2784 2113 384 1594 := join (v:=7753801) (i:=128969) (s:=2784) (a:=2113) (n:=192) (m:=192) (z:=596) (w:=998) t422868_422869 t422869_422870
private theorem t422870_422871 : SumOk 7753801 128969 2784 2497 192 (-120) := Fast.checkedFast (by decide +kernel)
private theorem t422871_422872 : SumOk 7753801 128969 2784 2689 96 (-3322) := Fast.checkedFast (by decide +kernel)
private theorem t422870_422872 : SumOk 7753801 128969 2784 2497 288 (-3442) := join (v:=7753801) (i:=128969) (s:=2784) (a:=2497) (n:=192) (m:=96) (z:=(-120)) (w:=(-3322)) t422870_422871 t422871_422872
private theorem t422868_422872 : SumOk 7753801 128969 2784 2113 672 (-1848) := join (v:=7753801) (i:=128969) (s:=2784) (a:=2113) (n:=384) (m:=288) (z:=1594) (w:=(-3442)) t422868_422870 t422870_422872
private theorem t422864_422872 : SumOk 7753801 128969 2784 1345 1440 (-8854) := join (v:=7753801) (i:=128969) (s:=2784) (a:=1345) (n:=768) (m:=672) (z:=(-7006)) (w:=(-1848)) t422864_422868 t422868_422872
private theorem t422857_422872 : SumOk 7753801 128969 2784 1 2784 1 := join (v:=7753801) (i:=128969) (s:=2784) (a:=1) (n:=1344) (m:=1440) (z:=8855) (w:=(-8854)) t422857_422864 t422864_422872
public theorem p5 : SumOk 7753801 128969 2784 1 2784 1 := t422857_422872
private theorem t422872_422873 : SumOk 7753681 128971 2784 1 192 (-106664) := Fast.checkedFast (by decide +kernel)
private theorem t422873_422874 : SumOk 7753681 128971 2784 193 192 112737 := Fast.checkedFast (by decide +kernel)
private theorem t422874_422875 : SumOk 7753681 128971 2784 385 192 73469 := Fast.checkedFast (by decide +kernel)
private theorem t422873_422875 : SumOk 7753681 128971 2784 193 384 186206 := join (v:=7753681) (i:=128971) (s:=2784) (a:=193) (n:=192) (m:=192) (z:=112737) (w:=73469) t422873_422874 t422874_422875
private theorem t422872_422875 : SumOk 7753681 128971 2784 1 576 79542 := join (v:=7753681) (i:=128971) (s:=2784) (a:=1) (n:=192) (m:=384) (z:=(-106664)) (w:=186206) t422872_422873 t422873_422875
private theorem t422875_422876 : SumOk 7753681 128971 2784 577 192 (-78109) := Fast.checkedFast (by decide +kernel)
private theorem t422876_422877 : SumOk 7753681 128971 2784 769 192 36434 := Fast.checkedFast (by decide +kernel)
private theorem t422875_422877 : SumOk 7753681 128971 2784 577 384 (-41675) := join (v:=7753681) (i:=128971) (s:=2784) (a:=577) (n:=192) (m:=192) (z:=(-78109)) (w:=36434) t422875_422876 t422876_422877
private theorem t422877_422878 : SumOk 7753681 128971 2784 961 192 (-51971) := Fast.checkedFast (by decide +kernel)
private theorem t422878_422879 : SumOk 7753681 128971 2784 1153 192 22961 := Fast.checkedFast (by decide +kernel)
private theorem t422877_422879 : SumOk 7753681 128971 2784 961 384 (-29010) := join (v:=7753681) (i:=128971) (s:=2784) (a:=961) (n:=192) (m:=192) (z:=(-51971)) (w:=22961) t422877_422878 t422878_422879
private theorem t422875_422879 : SumOk 7753681 128971 2784 577 768 (-70685) := join (v:=7753681) (i:=128971) (s:=2784) (a:=577) (n:=384) (m:=384) (z:=(-41675)) (w:=(-29010)) t422875_422877 t422877_422879
private theorem t422872_422879 : SumOk 7753681 128971 2784 1 1344 8857 := join (v:=7753681) (i:=128971) (s:=2784) (a:=1) (n:=576) (m:=768) (z:=79542) (w:=(-70685)) t422872_422875 t422875_422879
private theorem t422879_422880 : SumOk 7753681 128971 2784 1345 192 (-984) := Fast.checkedFast (by decide +kernel)
private theorem t422880_422881 : SumOk 7753681 128971 2784 1537 192 (-13610) := Fast.checkedFast (by decide +kernel)
private theorem t422879_422881 : SumOk 7753681 128971 2784 1345 384 (-14594) := join (v:=7753681) (i:=128971) (s:=2784) (a:=1345) (n:=192) (m:=192) (z:=(-984)) (w:=(-13610)) t422879_422880 t422880_422881
private theorem t422881_422882 : SumOk 7753681 128971 2784 1729 192 2225 := Fast.checkedFast (by decide +kernel)
private theorem t422882_422883 : SumOk 7753681 128971 2784 1921 192 5358 := Fast.checkedFast (by decide +kernel)
private theorem t422881_422883 : SumOk 7753681 128971 2784 1729 384 7583 := join (v:=7753681) (i:=128971) (s:=2784) (a:=1729) (n:=192) (m:=192) (z:=2225) (w:=5358) t422881_422882 t422882_422883
private theorem t422879_422883 : SumOk 7753681 128971 2784 1345 768 (-7011) := join (v:=7753681) (i:=128971) (s:=2784) (a:=1345) (n:=384) (m:=384) (z:=(-14594)) (w:=7583) t422879_422881 t422881_422883
private theorem t422883_422884 : SumOk 7753681 128971 2784 2113 192 601 := Fast.checkedFast (by decide +kernel)
private theorem t422884_422885 : SumOk 7753681 128971 2784 2305 192 1004 := Fast.checkedFast (by decide +kernel)
private theorem t422883_422885 : SumOk 7753681 128971 2784 2113 384 1605 := join (v:=7753681) (i:=128971) (s:=2784) (a:=2113) (n:=192) (m:=192) (z:=601) (w:=1004) t422883_422884 t422884_422885
private theorem t422885_422886 : SumOk 7753681 128971 2784 2497 192 (-127) := Fast.checkedFast (by decide +kernel)
private theorem t422886_422887 : SumOk 7753681 128971 2784 2689 96 (-3323) := Fast.checkedFast (by decide +kernel)
private theorem t422885_422887 : SumOk 7753681 128971 2784 2497 288 (-3450) := join (v:=7753681) (i:=128971) (s:=2784) (a:=2497) (n:=192) (m:=96) (z:=(-127)) (w:=(-3323)) t422885_422886 t422886_422887
private theorem t422883_422887 : SumOk 7753681 128971 2784 2113 672 (-1845) := join (v:=7753681) (i:=128971) (s:=2784) (a:=2113) (n:=384) (m:=288) (z:=1605) (w:=(-3450)) t422883_422885 t422885_422887
private theorem t422879_422887 : SumOk 7753681 128971 2784 1345 1440 (-8856) := join (v:=7753681) (i:=128971) (s:=2784) (a:=1345) (n:=768) (m:=672) (z:=(-7011)) (w:=(-1845)) t422879_422883 t422883_422887
private theorem t422872_422887 : SumOk 7753681 128971 2784 1 2784 1 := join (v:=7753681) (i:=128971) (s:=2784) (a:=1) (n:=1344) (m:=1440) (z:=8857) (w:=(-8856)) t422872_422879 t422879_422887
public theorem p6 : SumOk 7753681 128971 2784 1 2784 1 := t422872_422887
private theorem t422887_422888 : SumOk 7753079 128981 2784 1 192 (-106664) := Fast.checkedFast (by decide +kernel)
private theorem t422888_422889 : SumOk 7753079 128981 2784 193 192 112737 := Fast.checkedFast (by decide +kernel)
private theorem t422889_422890 : SumOk 7753079 128981 2784 385 192 73466 := Fast.checkedFast (by decide +kernel)
private theorem t422888_422890 : SumOk 7753079 128981 2784 193 384 186203 := join (v:=7753079) (i:=128981) (s:=2784) (a:=193) (n:=192) (m:=192) (z:=112737) (w:=73466) t422888_422889 t422889_422890
private theorem t422887_422890 : SumOk 7753079 128981 2784 1 576 79539 := join (v:=7753079) (i:=128981) (s:=2784) (a:=1) (n:=192) (m:=384) (z:=(-106664)) (w:=186203) t422887_422888 t422888_422890
private theorem t422890_422891 : SumOk 7753079 128981 2784 577 192 (-78127) := Fast.checkedFast (by decide +kernel)
private theorem t422891_422892 : SumOk 7753079 128981 2784 769 192 36416 := Fast.checkedFast (by decide +kernel)
private theorem t422890_422892 : SumOk 7753079 128981 2784 577 384 (-41711) := join (v:=7753079) (i:=128981) (s:=2784) (a:=577) (n:=192) (m:=192) (z:=(-78127)) (w:=36416) t422890_422891 t422891_422892
private theorem t422892_422893 : SumOk 7753079 128981 2784 961 192 (-51971) := Fast.checkedFast (by decide +kernel)
private theorem t422893_422894 : SumOk 7753079 128981 2784 1153 192 22957 := Fast.checkedFast (by decide +kernel)
private theorem t422892_422894 : SumOk 7753079 128981 2784 961 384 (-29014) := join (v:=7753079) (i:=128981) (s:=2784) (a:=961) (n:=192) (m:=192) (z:=(-51971)) (w:=22957) t422892_422893 t422893_422894
private theorem t422890_422894 : SumOk 7753079 128981 2784 577 768 (-70725) := join (v:=7753079) (i:=128981) (s:=2784) (a:=577) (n:=384) (m:=384) (z:=(-41711)) (w:=(-29014)) t422890_422892 t422892_422894
private theorem t422887_422894 : SumOk 7753079 128981 2784 1 1344 8814 := join (v:=7753079) (i:=128981) (s:=2784) (a:=1) (n:=576) (m:=768) (z:=79539) (w:=(-70725)) t422887_422890 t422890_422894
private theorem t422894_422895 : SumOk 7753079 128981 2784 1345 192 (-978) := Fast.checkedFast (by decide +kernel)
private theorem t422895_422896 : SumOk 7753079 128981 2784 1537 192 (-13596) := Fast.checkedFast (by decide +kernel)
private theorem t422894_422896 : SumOk 7753079 128981 2784 1345 384 (-14574) := join (v:=7753079) (i:=128981) (s:=2784) (a:=1345) (n:=192) (m:=192) (z:=(-978)) (w:=(-13596)) t422894_422895 t422895_422896
private theorem t422896_422897 : SumOk 7753079 128981 2784 1729 192 2234 := Fast.checkedFast (by decide +kernel)
private theorem t422897_422898 : SumOk 7753079 128981 2784 1921 192 5361 := Fast.checkedFast (by decide +kernel)
private theorem t422896_422898 : SumOk 7753079 128981 2784 1729 384 7595 := join (v:=7753079) (i:=128981) (s:=2784) (a:=1729) (n:=192) (m:=192) (z:=2234) (w:=5361) t422896_422897 t422897_422898
private theorem t422894_422898 : SumOk 7753079 128981 2784 1345 768 (-6979) := join (v:=7753079) (i:=128981) (s:=2784) (a:=1345) (n:=384) (m:=384) (z:=(-14574)) (w:=7595) t422894_422896 t422896_422898
private theorem t422898_422899 : SumOk 7753079 128981 2784 2113 192 600 := Fast.checkedFast (by decide +kernel)
private theorem t422899_422900 : SumOk 7753079 128981 2784 2305 192 1007 := Fast.checkedFast (by decide +kernel)
private theorem t422898_422900 : SumOk 7753079 128981 2784 2113 384 1607 := join (v:=7753079) (i:=128981) (s:=2784) (a:=2113) (n:=192) (m:=192) (z:=600) (w:=1007) t422898_422899 t422899_422900
private theorem t422900_422901 : SumOk 7753079 128981 2784 2497 192 (-133) := Fast.checkedFast (by decide +kernel)
private theorem t422901_422902 : SumOk 7753079 128981 2784 2689 96 (-3308) := Fast.checkedFast (by decide +kernel)
private theorem t422900_422902 : SumOk 7753079 128981 2784 2497 288 (-3441) := join (v:=7753079) (i:=128981) (s:=2784) (a:=2497) (n:=192) (m:=96) (z:=(-133)) (w:=(-3308)) t422900_422901 t422901_422902
private theorem t422898_422902 : SumOk 7753079 128981 2784 2113 672 (-1834) := join (v:=7753079) (i:=128981) (s:=2784) (a:=2113) (n:=384) (m:=288) (z:=1607) (w:=(-3441)) t422898_422900 t422900_422902
private theorem t422894_422902 : SumOk 7753079 128981 2784 1345 1440 (-8813) := join (v:=7753079) (i:=128981) (s:=2784) (a:=1345) (n:=768) (m:=672) (z:=(-6979)) (w:=(-1834)) t422894_422898 t422898_422902
private theorem t422887_422902 : SumOk 7753079 128981 2784 1 2784 1 := join (v:=7753079) (i:=128981) (s:=2784) (a:=1) (n:=1344) (m:=1440) (z:=8814) (w:=(-8813)) t422887_422894 t422894_422902
public theorem p7 : SumOk 7753079 128981 2784 1 2784 1 := t422887_422902
private theorem t422902_422903 : SumOk 7752959 128983 2784 1 192 (-106671) := Fast.checkedFast (by decide +kernel)
private theorem t422903_422904 : SumOk 7752959 128983 2784 193 192 112754 := Fast.checkedFast (by decide +kernel)
private theorem t422904_422905 : SumOk 7752959 128983 2784 385 192 73466 := Fast.checkedFast (by decide +kernel)
private theorem t422903_422905 : SumOk 7752959 128983 2784 193 384 186220 := join (v:=7752959) (i:=128983) (s:=2784) (a:=193) (n:=192) (m:=192) (z:=112754) (w:=73466) t422903_422904 t422904_422905
private theorem t422902_422905 : SumOk 7752959 128983 2784 1 576 79549 := join (v:=7752959) (i:=128983) (s:=2784) (a:=1) (n:=192) (m:=384) (z:=(-106671)) (w:=186220) t422902_422903 t422903_422905
private theorem t422905_422906 : SumOk 7752959 128983 2784 577 192 (-78134) := Fast.checkedFast (by decide +kernel)
private theorem t422906_422907 : SumOk 7752959 128983 2784 769 192 36413 := Fast.checkedFast (by decide +kernel)
private theorem t422905_422907 : SumOk 7752959 128983 2784 577 384 (-41721) := join (v:=7752959) (i:=128983) (s:=2784) (a:=577) (n:=192) (m:=192) (z:=(-78134)) (w:=36413) t422905_422906 t422906_422907
private theorem t422907_422908 : SumOk 7752959 128983 2784 961 192 (-51968) := Fast.checkedFast (by decide +kernel)
private theorem t422908_422909 : SumOk 7752959 128983 2784 1153 192 22959 := Fast.checkedFast (by decide +kernel)
private theorem t422907_422909 : SumOk 7752959 128983 2784 961 384 (-29009) := join (v:=7752959) (i:=128983) (s:=2784) (a:=961) (n:=192) (m:=192) (z:=(-51968)) (w:=22959) t422907_422908 t422908_422909
private theorem t422905_422909 : SumOk 7752959 128983 2784 577 768 (-70730) := join (v:=7752959) (i:=128983) (s:=2784) (a:=577) (n:=384) (m:=384) (z:=(-41721)) (w:=(-29009)) t422905_422907 t422907_422909
private theorem t422902_422909 : SumOk 7752959 128983 2784 1 1344 8819 := join (v:=7752959) (i:=128983) (s:=2784) (a:=1) (n:=576) (m:=768) (z:=79549) (w:=(-70730)) t422902_422905 t422905_422909
private theorem t422909_422910 : SumOk 7752959 128983 2784 1345 192 (-976) := Fast.checkedFast (by decide +kernel)
private theorem t422910_422911 : SumOk 7752959 128983 2784 1537 192 (-13601) := Fast.checkedFast (by decide +kernel)
private theorem t422909_422911 : SumOk 7752959 128983 2784 1345 384 (-14577) := join (v:=7752959) (i:=128983) (s:=2784) (a:=1345) (n:=192) (m:=192) (z:=(-976)) (w:=(-13601)) t422909_422910 t422910_422911
private theorem t422911_422912 : SumOk 7752959 128983 2784 1729 192 2233 := Fast.checkedFast (by decide +kernel)
private theorem t422912_422913 : SumOk 7752959 128983 2784 1921 192 5364 := Fast.checkedFast (by decide +kernel)
private theorem t422911_422913 : SumOk 7752959 128983 2784 1729 384 7597 := join (v:=7752959) (i:=128983) (s:=2784) (a:=1729) (n:=192) (m:=192) (z:=2233) (w:=5364) t422911_422912 t422912_422913
private theorem t422909_422913 : SumOk 7752959 128983 2784 1345 768 (-6980) := join (v:=7752959) (i:=128983) (s:=2784) (a:=1345) (n:=384) (m:=384) (z:=(-14577)) (w:=7597) t422909_422911 t422911_422913
private theorem t422913_422914 : SumOk 7752959 128983 2784 2113 192 597 := Fast.checkedFast (by decide +kernel)
private theorem t422914_422915 : SumOk 7752959 128983 2784 2305 192 1008 := Fast.checkedFast (by decide +kernel)
private theorem t422913_422915 : SumOk 7752959 128983 2784 2113 384 1605 := join (v:=7752959) (i:=128983) (s:=2784) (a:=2113) (n:=192) (m:=192) (z:=597) (w:=1008) t422913_422914 t422914_422915
private theorem t422915_422916 : SumOk 7752959 128983 2784 2497 192 (-135) := Fast.checkedFast (by decide +kernel)
private theorem t422916_422917 : SumOk 7752959 128983 2784 2689 96 (-3308) := Fast.checkedFast (by decide +kernel)
private theorem t422915_422917 : SumOk 7752959 128983 2784 2497 288 (-3443) := join (v:=7752959) (i:=128983) (s:=2784) (a:=2497) (n:=192) (m:=96) (z:=(-135)) (w:=(-3308)) t422915_422916 t422916_422917
private theorem t422913_422917 : SumOk 7752959 128983 2784 2113 672 (-1838) := join (v:=7752959) (i:=128983) (s:=2784) (a:=2113) (n:=384) (m:=288) (z:=1605) (w:=(-3443)) t422913_422915 t422915_422917
private theorem t422909_422917 : SumOk 7752959 128983 2784 1345 1440 (-8818) := join (v:=7752959) (i:=128983) (s:=2784) (a:=1345) (n:=768) (m:=672) (z:=(-6980)) (w:=(-1838)) t422909_422913 t422913_422917
private theorem t422902_422917 : SumOk 7752959 128983 2784 1 2784 1 := join (v:=7752959) (i:=128983) (s:=2784) (a:=1) (n:=1344) (m:=1440) (z:=8819) (w:=(-8818)) t422902_422909 t422909_422917
public theorem p8 : SumOk 7752959 128983 2784 1 2784 1 := t422902_422917
private theorem t422917_422918 : SumOk 7752719 128987 2784 1 192 (-106658) := Fast.checkedFast (by decide +kernel)
private theorem t422918_422919 : SumOk 7752719 128987 2784 193 192 112740 := Fast.checkedFast (by decide +kernel)
private theorem t422919_422920 : SumOk 7752719 128987 2784 385 192 73459 := Fast.checkedFast (by decide +kernel)
private theorem t422918_422920 : SumOk 7752719 128987 2784 193 384 186199 := join (v:=7752719) (i:=128987) (s:=2784) (a:=193) (n:=192) (m:=192) (z:=112740) (w:=73459) t422918_422919 t422919_422920
private theorem t422917_422920 : SumOk 7752719 128987 2784 1 576 79541 := join (v:=7752719) (i:=128987) (s:=2784) (a:=1) (n:=192) (m:=384) (z:=(-106658)) (w:=186199) t422917_422918 t422918_422920
private theorem t422920_422921 : SumOk 7752719 128987 2784 577 192 (-78131) := Fast.checkedFast (by decide +kernel)
private theorem t422921_422922 : SumOk 7752719 128987 2784 769 192 36421 := Fast.checkedFast (by decide +kernel)
private theorem t422920_422922 : SumOk 7752719 128987 2784 577 384 (-41710) := join (v:=7752719) (i:=128987) (s:=2784) (a:=577) (n:=192) (m:=192) (z:=(-78131)) (w:=36421) t422920_422921 t422921_422922
private theorem t422922_422923 : SumOk 7752719 128987 2784 961 192 (-51964) := Fast.checkedFast (by decide +kernel)
private theorem t422923_422924 : SumOk 7752719 128987 2784 1153 192 22951 := Fast.checkedFast (by decide +kernel)
private theorem t422922_422924 : SumOk 7752719 128987 2784 961 384 (-29013) := join (v:=7752719) (i:=128987) (s:=2784) (a:=961) (n:=192) (m:=192) (z:=(-51964)) (w:=22951) t422922_422923 t422923_422924
private theorem t422920_422924 : SumOk 7752719 128987 2784 577 768 (-70723) := join (v:=7752719) (i:=128987) (s:=2784) (a:=577) (n:=384) (m:=384) (z:=(-41710)) (w:=(-29013)) t422920_422922 t422922_422924
private theorem t422917_422924 : SumOk 7752719 128987 2784 1 1344 8818 := join (v:=7752719) (i:=128987) (s:=2784) (a:=1) (n:=576) (m:=768) (z:=79541) (w:=(-70723)) t422917_422920 t422920_422924
private theorem t422924_422925 : SumOk 7752719 128987 2784 1345 192 (-972) := Fast.checkedFast (by decide +kernel)
private theorem t422925_422926 : SumOk 7752719 128987 2784 1537 192 (-13597) := Fast.checkedFast (by decide +kernel)
private theorem t422924_422926 : SumOk 7752719 128987 2784 1345 384 (-14569) := join (v:=7752719) (i:=128987) (s:=2784) (a:=1345) (n:=192) (m:=192) (z:=(-972)) (w:=(-13597)) t422924_422925 t422925_422926
private theorem t422926_422927 : SumOk 7752719 128987 2784 1729 192 2227 := Fast.checkedFast (by decide +kernel)
private theorem t422927_422928 : SumOk 7752719 128987 2784 1921 192 5371 := Fast.checkedFast (by decide +kernel)
private theorem t422926_422928 : SumOk 7752719 128987 2784 1729 384 7598 := join (v:=7752719) (i:=128987) (s:=2784) (a:=1729) (n:=192) (m:=192) (z:=2227) (w:=5371) t422926_422927 t422927_422928
private theorem t422924_422928 : SumOk 7752719 128987 2784 1345 768 (-6971) := join (v:=7752719) (i:=128987) (s:=2784) (a:=1345) (n:=384) (m:=384) (z:=(-14569)) (w:=7598) t422924_422926 t422926_422928
private theorem t422928_422929 : SumOk 7752719 128987 2784 2113 192 595 := Fast.checkedFast (by decide +kernel)
private theorem t422929_422930 : SumOk 7752719 128987 2784 2305 192 1002 := Fast.checkedFast (by decide +kernel)
private theorem t422928_422930 : SumOk 7752719 128987 2784 2113 384 1597 := join (v:=7752719) (i:=128987) (s:=2784) (a:=2113) (n:=192) (m:=192) (z:=595) (w:=1002) t422928_422929 t422929_422930
private theorem t422930_422931 : SumOk 7752719 128987 2784 2497 192 (-134) := Fast.checkedFast (by decide +kernel)
private theorem t422931_422932 : SumOk 7752719 128987 2784 2689 96 (-3309) := Fast.checkedFast (by decide +kernel)
private theorem t422930_422932 : SumOk 7752719 128987 2784 2497 288 (-3443) := join (v:=7752719) (i:=128987) (s:=2784) (a:=2497) (n:=192) (m:=96) (z:=(-134)) (w:=(-3309)) t422930_422931 t422931_422932
private theorem t422928_422932 : SumOk 7752719 128987 2784 2113 672 (-1846) := join (v:=7752719) (i:=128987) (s:=2784) (a:=2113) (n:=384) (m:=288) (z:=1597) (w:=(-3443)) t422928_422930 t422930_422932
private theorem t422924_422932 : SumOk 7752719 128987 2784 1345 1440 (-8817) := join (v:=7752719) (i:=128987) (s:=2784) (a:=1345) (n:=768) (m:=672) (z:=(-6971)) (w:=(-1846)) t422924_422928 t422928_422932
private theorem t422917_422932 : SumOk 7752719 128987 2784 1 2784 1 := join (v:=7752719) (i:=128987) (s:=2784) (a:=1) (n:=1344) (m:=1440) (z:=8818) (w:=(-8817)) t422917_422924 t422924_422932
public theorem p9 : SumOk 7752719 128987 2784 1 2784 1 := t422917_422932
private theorem t422932_422933 : SumOk 7752358 128993 2784 1 192 (-106630) := Fast.checkedFast (by decide +kernel)
private theorem t422933_422934 : SumOk 7752358 128993 2784 193 192 112735 := Fast.checkedFast (by decide +kernel)
private theorem t422934_422935 : SumOk 7752358 128993 2784 385 192 73458 := Fast.checkedFast (by decide +kernel)
private theorem t422933_422935 : SumOk 7752358 128993 2784 193 384 186193 := join (v:=7752358) (i:=128993) (s:=2784) (a:=193) (n:=192) (m:=192) (z:=112735) (w:=73458) t422933_422934 t422934_422935
private theorem t422932_422935 : SumOk 7752358 128993 2784 1 576 79563 := join (v:=7752358) (i:=128993) (s:=2784) (a:=1) (n:=192) (m:=384) (z:=(-106630)) (w:=186193) t422932_422933 t422933_422935
private theorem t422935_422936 : SumOk 7752358 128993 2784 577 192 (-78138) := Fast.checkedFast (by decide +kernel)
private theorem t422936_422937 : SumOk 7752358 128993 2784 769 192 36417 := Fast.checkedFast (by decide +kernel)
private theorem t422935_422937 : SumOk 7752358 128993 2784 577 384 (-41721) := join (v:=7752358) (i:=128993) (s:=2784) (a:=577) (n:=192) (m:=192) (z:=(-78138)) (w:=36417) t422935_422936 t422936_422937
private theorem t422937_422938 : SumOk 7752358 128993 2784 961 192 (-51963) := Fast.checkedFast (by decide +kernel)
private theorem t422938_422939 : SumOk 7752358 128993 2784 1153 192 22946 := Fast.checkedFast (by decide +kernel)
private theorem t422937_422939 : SumOk 7752358 128993 2784 961 384 (-29017) := join (v:=7752358) (i:=128993) (s:=2784) (a:=961) (n:=192) (m:=192) (z:=(-51963)) (w:=22946) t422937_422938 t422938_422939
private theorem t422935_422939 : SumOk 7752358 128993 2784 577 768 (-70738) := join (v:=7752358) (i:=128993) (s:=2784) (a:=577) (n:=384) (m:=384) (z:=(-41721)) (w:=(-29017)) t422935_422937 t422937_422939
private theorem t422932_422939 : SumOk 7752358 128993 2784 1 1344 8825 := join (v:=7752358) (i:=128993) (s:=2784) (a:=1) (n:=576) (m:=768) (z:=79563) (w:=(-70738)) t422932_422935 t422935_422939
private theorem t422939_422940 : SumOk 7752358 128993 2784 1345 192 (-975) := Fast.checkedFast (by decide +kernel)
private theorem t422940_422941 : SumOk 7752358 128993 2784 1537 192 (-13604) := Fast.checkedFast (by decide +kernel)
private theorem t422939_422941 : SumOk 7752358 128993 2784 1345 384 (-14579) := join (v:=7752358) (i:=128993) (s:=2784) (a:=1345) (n:=192) (m:=192) (z:=(-975)) (w:=(-13604)) t422939_422940 t422940_422941
private theorem t422941_422942 : SumOk 7752358 128993 2784 1729 192 2219 := Fast.checkedFast (by decide +kernel)
private theorem t422942_422943 : SumOk 7752358 128993 2784 1921 192 5369 := Fast.checkedFast (by decide +kernel)
private theorem t422941_422943 : SumOk 7752358 128993 2784 1729 384 7588 := join (v:=7752358) (i:=128993) (s:=2784) (a:=1729) (n:=192) (m:=192) (z:=2219) (w:=5369) t422941_422942 t422942_422943
private theorem t422939_422943 : SumOk 7752358 128993 2784 1345 768 (-6991) := join (v:=7752358) (i:=128993) (s:=2784) (a:=1345) (n:=384) (m:=384) (z:=(-14579)) (w:=7588) t422939_422941 t422941_422943
private theorem t422943_422944 : SumOk 7752358 128993 2784 2113 192 599 := Fast.checkedFast (by decide +kernel)
private theorem t422944_422945 : SumOk 7752358 128993 2784 2305 192 1017 := Fast.checkedFast (by decide +kernel)
private theorem t422943_422945 : SumOk 7752358 128993 2784 2113 384 1616 := join (v:=7752358) (i:=128993) (s:=2784) (a:=2113) (n:=192) (m:=192) (z:=599) (w:=1017) t422943_422944 t422944_422945
private theorem t422945_422946 : SumOk 7752358 128993 2784 2497 192 (-136) := Fast.checkedFast (by decide +kernel)
private theorem t422946_422947 : SumOk 7752358 128993 2784 2689 96 (-3313) := Fast.checkedFast (by decide +kernel)
private theorem t422945_422947 : SumOk 7752358 128993 2784 2497 288 (-3449) := join (v:=7752358) (i:=128993) (s:=2784) (a:=2497) (n:=192) (m:=96) (z:=(-136)) (w:=(-3313)) t422945_422946 t422946_422947
private theorem t422943_422947 : SumOk 7752358 128993 2784 2113 672 (-1833) := join (v:=7752358) (i:=128993) (s:=2784) (a:=2113) (n:=384) (m:=288) (z:=1616) (w:=(-3449)) t422943_422945 t422945_422947
private theorem t422939_422947 : SumOk 7752358 128993 2784 1345 1440 (-8824) := join (v:=7752358) (i:=128993) (s:=2784) (a:=1345) (n:=768) (m:=672) (z:=(-6991)) (w:=(-1833)) t422939_422943 t422943_422947
private theorem t422932_422947 : SumOk 7752358 128993 2784 1 2784 1 := join (v:=7752358) (i:=128993) (s:=2784) (a:=1) (n:=1344) (m:=1440) (z:=8825) (w:=(-8824)) t422932_422939 t422939_422947
public theorem p10 : SumOk 7752358 128993 2784 1 2784 1 := t422932_422947
private theorem t422947_422948 : SumOk 7751877 129001 2784 1 192 (-106601) := Fast.checkedFast (by decide +kernel)
private theorem t422948_422949 : SumOk 7751877 129001 2784 193 192 112729 := Fast.checkedFast (by decide +kernel)
private theorem t422949_422950 : SumOk 7751877 129001 2784 385 192 73462 := Fast.checkedFast (by decide +kernel)
private theorem t422948_422950 : SumOk 7751877 129001 2784 193 384 186191 := join (v:=7751877) (i:=129001) (s:=2784) (a:=193) (n:=192) (m:=192) (z:=112729) (w:=73462) t422948_422949 t422949_422950
private theorem t422947_422950 : SumOk 7751877 129001 2784 1 576 79590 := join (v:=7751877) (i:=129001) (s:=2784) (a:=1) (n:=192) (m:=384) (z:=(-106601)) (w:=186191) t422947_422948 t422948_422950
private theorem t422950_422951 : SumOk 7751877 129001 2784 577 192 (-78135) := Fast.checkedFast (by decide +kernel)
private theorem t422951_422952 : SumOk 7751877 129001 2784 769 192 36408 := Fast.checkedFast (by decide +kernel)
private theorem t422950_422952 : SumOk 7751877 129001 2784 577 384 (-41727) := join (v:=7751877) (i:=129001) (s:=2784) (a:=577) (n:=192) (m:=192) (z:=(-78135)) (w:=36408) t422950_422951 t422951_422952
private theorem t422952_422953 : SumOk 7751877 129001 2784 961 192 (-51976) := Fast.checkedFast (by decide +kernel)
private theorem t422953_422954 : SumOk 7751877 129001 2784 1153 192 22947 := Fast.checkedFast (by decide +kernel)
private theorem t422952_422954 : SumOk 7751877 129001 2784 961 384 (-29029) := join (v:=7751877) (i:=129001) (s:=2784) (a:=961) (n:=192) (m:=192) (z:=(-51976)) (w:=22947) t422952_422953 t422953_422954
private theorem t422950_422954 : SumOk 7751877 129001 2784 577 768 (-70756) := join (v:=7751877) (i:=129001) (s:=2784) (a:=577) (n:=384) (m:=384) (z:=(-41727)) (w:=(-29029)) t422950_422952 t422952_422954
private theorem t422947_422954 : SumOk 7751877 129001 2784 1 1344 8834 := join (v:=7751877) (i:=129001) (s:=2784) (a:=1) (n:=576) (m:=768) (z:=79590) (w:=(-70756)) t422947_422950 t422950_422954
private theorem t422954_422955 : SumOk 7751877 129001 2784 1345 192 (-976) := Fast.checkedFast (by decide +kernel)
private theorem t422955_422956 : SumOk 7751877 129001 2784 1537 192 (-13605) := Fast.checkedFast (by decide +kernel)
private theorem t422954_422956 : SumOk 7751877 129001 2784 1345 384 (-14581) := join (v:=7751877) (i:=129001) (s:=2784) (a:=1345) (n:=192) (m:=192) (z:=(-976)) (w:=(-13605)) t422954_422955 t422955_422956
private theorem t422956_422957 : SumOk 7751877 129001 2784 1729 192 2218 := Fast.checkedFast (by decide +kernel)
private theorem t422957_422958 : SumOk 7751877 129001 2784 1921 192 5373 := Fast.checkedFast (by decide +kernel)
private theorem t422956_422958 : SumOk 7751877 129001 2784 1729 384 7591 := join (v:=7751877) (i:=129001) (s:=2784) (a:=1729) (n:=192) (m:=192) (z:=2218) (w:=5373) t422956_422957 t422957_422958
private theorem t422954_422958 : SumOk 7751877 129001 2784 1345 768 (-6990) := join (v:=7751877) (i:=129001) (s:=2784) (a:=1345) (n:=384) (m:=384) (z:=(-14581)) (w:=7591) t422954_422956 t422956_422958
private theorem t422958_422959 : SumOk 7751877 129001 2784 2113 192 605 := Fast.checkedFast (by decide +kernel)
private theorem t422959_422960 : SumOk 7751877 129001 2784 2305 192 1013 := Fast.checkedFast (by decide +kernel)
private theorem t422958_422960 : SumOk 7751877 129001 2784 2113 384 1618 := join (v:=7751877) (i:=129001) (s:=2784) (a:=2113) (n:=192) (m:=192) (z:=605) (w:=1013) t422958_422959 t422959_422960
private theorem t422960_422961 : SumOk 7751877 129001 2784 2497 192 (-149) := Fast.checkedFast (by decide +kernel)
private theorem t422961_422962 : SumOk 7751877 129001 2784 2689 96 (-3312) := Fast.checkedFast (by decide +kernel)
private theorem t422960_422962 : SumOk 7751877 129001 2784 2497 288 (-3461) := join (v:=7751877) (i:=129001) (s:=2784) (a:=2497) (n:=192) (m:=96) (z:=(-149)) (w:=(-3312)) t422960_422961 t422961_422962
private theorem t422958_422962 : SumOk 7751877 129001 2784 2113 672 (-1843) := join (v:=7751877) (i:=129001) (s:=2784) (a:=2113) (n:=384) (m:=288) (z:=1618) (w:=(-3461)) t422958_422960 t422960_422962
private theorem t422954_422962 : SumOk 7751877 129001 2784 1345 1440 (-8833) := join (v:=7751877) (i:=129001) (s:=2784) (a:=1345) (n:=768) (m:=672) (z:=(-6990)) (w:=(-1843)) t422954_422958 t422958_422962
private theorem t422947_422962 : SumOk 7751877 129001 2784 1 2784 1 := join (v:=7751877) (i:=129001) (s:=2784) (a:=1) (n:=1344) (m:=1440) (z:=8834) (w:=(-8833)) t422947_422954 t422954_422962
public theorem p11 : SumOk 7751877 129001 2784 1 2784 1 := t422947_422962
private theorem t422962_422963 : SumOk 7751277 129011 2784 1 192 (-106602) := Fast.checkedFast (by decide +kernel)
private theorem t422963_422964 : SumOk 7751277 129011 2784 193 192 112716 := Fast.checkedFast (by decide +kernel)
private theorem t422964_422965 : SumOk 7751277 129011 2784 385 192 73462 := Fast.checkedFast (by decide +kernel)
private theorem t422963_422965 : SumOk 7751277 129011 2784 193 384 186178 := join (v:=7751277) (i:=129011) (s:=2784) (a:=193) (n:=192) (m:=192) (z:=112716) (w:=73462) t422963_422964 t422964_422965
private theorem t422962_422965 : SumOk 7751277 129011 2784 1 576 79576 := join (v:=7751277) (i:=129011) (s:=2784) (a:=1) (n:=192) (m:=384) (z:=(-106602)) (w:=186178) t422962_422963 t422963_422965
private theorem t422965_422966 : SumOk 7751277 129011 2784 577 192 (-78113) := Fast.checkedFast (by decide +kernel)
private theorem t422966_422967 : SumOk 7751277 129011 2784 769 192 36414 := Fast.checkedFast (by decide +kernel)
private theorem t422965_422967 : SumOk 7751277 129011 2784 577 384 (-41699) := join (v:=7751277) (i:=129011) (s:=2784) (a:=577) (n:=192) (m:=192) (z:=(-78113)) (w:=36414) t422965_422966 t422966_422967
private theorem t422967_422968 : SumOk 7751277 129011 2784 961 192 (-51964) := Fast.checkedFast (by decide +kernel)
private theorem t422968_422969 : SumOk 7751277 129011 2784 1153 192 22950 := Fast.checkedFast (by decide +kernel)
private theorem t422967_422969 : SumOk 7751277 129011 2784 961 384 (-29014) := join (v:=7751277) (i:=129011) (s:=2784) (a:=961) (n:=192) (m:=192) (z:=(-51964)) (w:=22950) t422967_422968 t422968_422969
private theorem t422965_422969 : SumOk 7751277 129011 2784 577 768 (-70713) := join (v:=7751277) (i:=129011) (s:=2784) (a:=577) (n:=384) (m:=384) (z:=(-41699)) (w:=(-29014)) t422965_422967 t422967_422969
private theorem t422962_422969 : SumOk 7751277 129011 2784 1 1344 8863 := join (v:=7751277) (i:=129011) (s:=2784) (a:=1) (n:=576) (m:=768) (z:=79576) (w:=(-70713)) t422962_422965 t422965_422969
private theorem t422969_422970 : SumOk 7751277 129011 2784 1345 192 (-976) := Fast.checkedFast (by decide +kernel)
private theorem t422970_422971 : SumOk 7751277 129011 2784 1537 192 (-13604) := Fast.checkedFast (by decide +kernel)
private theorem t422969_422971 : SumOk 7751277 129011 2784 1345 384 (-14580) := join (v:=7751277) (i:=129011) (s:=2784) (a:=1345) (n:=192) (m:=192) (z:=(-976)) (w:=(-13604)) t422969_422970 t422970_422971
private theorem t422971_422972 : SumOk 7751277 129011 2784 1729 192 2219 := Fast.checkedFast (by decide +kernel)
private theorem t422972_422973 : SumOk 7751277 129011 2784 1921 192 5363 := Fast.checkedFast (by decide +kernel)
private theorem t422971_422973 : SumOk 7751277 129011 2784 1729 384 7582 := join (v:=7751277) (i:=129011) (s:=2784) (a:=1729) (n:=192) (m:=192) (z:=2219) (w:=5363) t422971_422972 t422972_422973
private theorem t422969_422973 : SumOk 7751277 129011 2784 1345 768 (-6998) := join (v:=7751277) (i:=129011) (s:=2784) (a:=1345) (n:=384) (m:=384) (z:=(-14580)) (w:=7582) t422969_422971 t422971_422973
private theorem t422973_422974 : SumOk 7751277 129011 2784 2113 192 598 := Fast.checkedFast (by decide +kernel)
private theorem t422974_422975 : SumOk 7751277 129011 2784 2305 192 1002 := Fast.checkedFast (by decide +kernel)
private theorem t422973_422975 : SumOk 7751277 129011 2784 2113 384 1600 := join (v:=7751277) (i:=129011) (s:=2784) (a:=2113) (n:=192) (m:=192) (z:=598) (w:=1002) t422973_422974 t422974_422975
private theorem t422975_422976 : SumOk 7751277 129011 2784 2497 192 (-156) := Fast.checkedFast (by decide +kernel)
private theorem t422976_422977 : SumOk 7751277 129011 2784 2689 96 (-3308) := Fast.checkedFast (by decide +kernel)
private theorem t422975_422977 : SumOk 7751277 129011 2784 2497 288 (-3464) := join (v:=7751277) (i:=129011) (s:=2784) (a:=2497) (n:=192) (m:=96) (z:=(-156)) (w:=(-3308)) t422975_422976 t422976_422977
private theorem t422973_422977 : SumOk 7751277 129011 2784 2113 672 (-1864) := join (v:=7751277) (i:=129011) (s:=2784) (a:=2113) (n:=384) (m:=288) (z:=1600) (w:=(-3464)) t422973_422975 t422975_422977
private theorem t422969_422977 : SumOk 7751277 129011 2784 1345 1440 (-8862) := join (v:=7751277) (i:=129011) (s:=2784) (a:=1345) (n:=768) (m:=672) (z:=(-6998)) (w:=(-1864)) t422969_422973 t422973_422977
private theorem t422962_422977 : SumOk 7751277 129011 2784 1 2784 1 := join (v:=7751277) (i:=129011) (s:=2784) (a:=1) (n:=1344) (m:=1440) (z:=8863) (w:=(-8862)) t422962_422969 t422969_422977
public theorem p12 : SumOk 7751277 129011 2784 1 2784 1 := t422962_422977
private theorem t422977_422978 : SumOk 7750556 129023 2783 1 192 (-106594) := Fast.checkedFast (by decide +kernel)
private theorem t422978_422979 : SumOk 7750556 129023 2783 193 192 112709 := Fast.checkedFast (by decide +kernel)
private theorem t422979_422980 : SumOk 7750556 129023 2783 385 192 73453 := Fast.checkedFast (by decide +kernel)
private theorem t422978_422980 : SumOk 7750556 129023 2783 193 384 186162 := join (v:=7750556) (i:=129023) (s:=2783) (a:=193) (n:=192) (m:=192) (z:=112709) (w:=73453) t422978_422979 t422979_422980
private theorem t422977_422980 : SumOk 7750556 129023 2783 1 576 79568 := join (v:=7750556) (i:=129023) (s:=2783) (a:=1) (n:=192) (m:=384) (z:=(-106594)) (w:=186162) t422977_422978 t422978_422980
private theorem t422980_422981 : SumOk 7750556 129023 2783 577 192 (-78109) := Fast.checkedFast (by decide +kernel)
private theorem t422981_422982 : SumOk 7750556 129023 2783 769 192 36425 := Fast.checkedFast (by decide +kernel)
private theorem t422980_422982 : SumOk 7750556 129023 2783 577 384 (-41684) := join (v:=7750556) (i:=129023) (s:=2783) (a:=577) (n:=192) (m:=192) (z:=(-78109)) (w:=36425) t422980_422981 t422981_422982
private theorem t422982_422983 : SumOk 7750556 129023 2783 961 192 (-51961) := Fast.checkedFast (by decide +kernel)
private theorem t422983_422984 : SumOk 7750556 129023 2783 1153 192 22948 := Fast.checkedFast (by decide +kernel)
private theorem t422982_422984 : SumOk 7750556 129023 2783 961 384 (-29013) := join (v:=7750556) (i:=129023) (s:=2783) (a:=961) (n:=192) (m:=192) (z:=(-51961)) (w:=22948) t422982_422983 t422983_422984
private theorem t422980_422984 : SumOk 7750556 129023 2783 577 768 (-70697) := join (v:=7750556) (i:=129023) (s:=2783) (a:=577) (n:=384) (m:=384) (z:=(-41684)) (w:=(-29013)) t422980_422982 t422982_422984
private theorem t422977_422984 : SumOk 7750556 129023 2783 1 1344 8871 := join (v:=7750556) (i:=129023) (s:=2783) (a:=1) (n:=576) (m:=768) (z:=79568) (w:=(-70697)) t422977_422980 t422980_422984
private theorem t422984_422985 : SumOk 7750556 129023 2783 1345 192 (-986) := Fast.checkedFast (by decide +kernel)
private theorem t422985_422986 : SumOk 7750556 129023 2783 1537 192 (-13612) := Fast.checkedFast (by decide +kernel)
private theorem t422984_422986 : SumOk 7750556 129023 2783 1345 384 (-14598) := join (v:=7750556) (i:=129023) (s:=2783) (a:=1345) (n:=192) (m:=192) (z:=(-986)) (w:=(-13612)) t422984_422985 t422985_422986
private theorem t422986_422987 : SumOk 7750556 129023 2783 1729 192 2220 := Fast.checkedFast (by decide +kernel)
private theorem t422987_422988 : SumOk 7750556 129023 2783 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t422986_422988 : SumOk 7750556 129023 2783 1729 384 7587 := join (v:=7750556) (i:=129023) (s:=2783) (a:=1729) (n:=192) (m:=192) (z:=2220) (w:=5367) t422986_422987 t422987_422988
private theorem t422984_422988 : SumOk 7750556 129023 2783 1345 768 (-7011) := join (v:=7750556) (i:=129023) (s:=2783) (a:=1345) (n:=384) (m:=384) (z:=(-14598)) (w:=7587) t422984_422986 t422986_422988
private theorem t422988_422989 : SumOk 7750556 129023 2783 2113 192 606 := Fast.checkedFast (by decide +kernel)
private theorem t422989_422990 : SumOk 7750556 129023 2783 2305 192 992 := Fast.checkedFast (by decide +kernel)
private theorem t422988_422990 : SumOk 7750556 129023 2783 2113 384 1598 := join (v:=7750556) (i:=129023) (s:=2783) (a:=2113) (n:=192) (m:=192) (z:=606) (w:=992) t422988_422989 t422989_422990
private theorem t422990_422991 : SumOk 7750556 129023 2783 2497 192 (-159) := Fast.checkedFast (by decide +kernel)
private theorem t422991_422992 : SumOk 7750556 129023 2783 2689 95 (-3298) := Fast.checkedFast (by decide +kernel)
private theorem t422990_422992 : SumOk 7750556 129023 2783 2497 287 (-3457) := join (v:=7750556) (i:=129023) (s:=2783) (a:=2497) (n:=192) (m:=95) (z:=(-159)) (w:=(-3298)) t422990_422991 t422991_422992
private theorem t422988_422992 : SumOk 7750556 129023 2783 2113 671 (-1859) := join (v:=7750556) (i:=129023) (s:=2783) (a:=2113) (n:=384) (m:=287) (z:=1598) (w:=(-3457)) t422988_422990 t422990_422992
private theorem t422984_422992 : SumOk 7750556 129023 2783 1345 1439 (-8870) := join (v:=7750556) (i:=129023) (s:=2783) (a:=1345) (n:=768) (m:=671) (z:=(-7011)) (w:=(-1859)) t422984_422988 t422988_422992
private theorem t422977_422992 : SumOk 7750556 129023 2783 1 2783 1 := join (v:=7750556) (i:=129023) (s:=2783) (a:=1) (n:=1344) (m:=1439) (z:=8871) (w:=(-8870)) t422977_422984 t422984_422992
public theorem p13 : SumOk 7750556 129023 2783 1 2783 1 := t422977_422992
private theorem t422992_422993 : SumOk 7749715 129037 2783 1 192 (-106578) := Fast.checkedFast (by decide +kernel)
private theorem t422993_422994 : SumOk 7749715 129037 2783 193 192 112693 := Fast.checkedFast (by decide +kernel)
private theorem t422994_422995 : SumOk 7749715 129037 2783 385 192 73419 := Fast.checkedFast (by decide +kernel)
private theorem t422993_422995 : SumOk 7749715 129037 2783 193 384 186112 := join (v:=7749715) (i:=129037) (s:=2783) (a:=193) (n:=192) (m:=192) (z:=112693) (w:=73419) t422993_422994 t422994_422995
private theorem t422992_422995 : SumOk 7749715 129037 2783 1 576 79534 := join (v:=7749715) (i:=129037) (s:=2783) (a:=1) (n:=192) (m:=384) (z:=(-106578)) (w:=186112) t422992_422993 t422993_422995
private theorem t422995_422996 : SumOk 7749715 129037 2783 577 192 (-78123) := Fast.checkedFast (by decide +kernel)
private theorem t422996_422997 : SumOk 7749715 129037 2783 769 192 36429 := Fast.checkedFast (by decide +kernel)
private theorem t422995_422997 : SumOk 7749715 129037 2783 577 384 (-41694) := join (v:=7749715) (i:=129037) (s:=2783) (a:=577) (n:=192) (m:=192) (z:=(-78123)) (w:=36429) t422995_422996 t422996_422997
private theorem t422997_422998 : SumOk 7749715 129037 2783 961 192 (-51968) := Fast.checkedFast (by decide +kernel)
private theorem t422998_422999 : SumOk 7749715 129037 2783 1153 192 22958 := Fast.checkedFast (by decide +kernel)
private theorem t422997_422999 : SumOk 7749715 129037 2783 961 384 (-29010) := join (v:=7749715) (i:=129037) (s:=2783) (a:=961) (n:=192) (m:=192) (z:=(-51968)) (w:=22958) t422997_422998 t422998_422999
private theorem t422995_422999 : SumOk 7749715 129037 2783 577 768 (-70704) := join (v:=7749715) (i:=129037) (s:=2783) (a:=577) (n:=384) (m:=384) (z:=(-41694)) (w:=(-29010)) t422995_422997 t422997_422999
private theorem t422992_422999 : SumOk 7749715 129037 2783 1 1344 8830 := join (v:=7749715) (i:=129037) (s:=2783) (a:=1) (n:=576) (m:=768) (z:=79534) (w:=(-70704)) t422992_422995 t422995_422999
private theorem t422999_423000 : SumOk 7749715 129037 2783 1345 192 (-985) := Fast.checkedFast (by decide +kernel)
private theorem t423000_423001 : SumOk 7749715 129037 2783 1537 192 (-13608) := Fast.checkedFast (by decide +kernel)
private theorem t422999_423001 : SumOk 7749715 129037 2783 1345 384 (-14593) := join (v:=7749715) (i:=129037) (s:=2783) (a:=1345) (n:=192) (m:=192) (z:=(-985)) (w:=(-13608)) t422999_423000 t423000_423001
private theorem t423001_423002 : SumOk 7749715 129037 2783 1729 192 2218 := Fast.checkedFast (by decide +kernel)
private theorem t423002_423003 : SumOk 7749715 129037 2783 1921 192 5368 := Fast.checkedFast (by decide +kernel)
private theorem t423001_423003 : SumOk 7749715 129037 2783 1729 384 7586 := join (v:=7749715) (i:=129037) (s:=2783) (a:=1729) (n:=192) (m:=192) (z:=2218) (w:=5368) t423001_423002 t423002_423003
private theorem t422999_423003 : SumOk 7749715 129037 2783 1345 768 (-7007) := join (v:=7749715) (i:=129037) (s:=2783) (a:=1345) (n:=384) (m:=384) (z:=(-14593)) (w:=7586) t422999_423001 t423001_423003
private theorem t423003_423004 : SumOk 7749715 129037 2783 2113 192 621 := Fast.checkedFast (by decide +kernel)
private theorem t423004_423005 : SumOk 7749715 129037 2783 2305 192 1005 := Fast.checkedFast (by decide +kernel)
private theorem t423003_423005 : SumOk 7749715 129037 2783 2113 384 1626 := join (v:=7749715) (i:=129037) (s:=2783) (a:=2113) (n:=192) (m:=192) (z:=621) (w:=1005) t423003_423004 t423004_423005
private theorem t423005_423006 : SumOk 7749715 129037 2783 2497 192 (-156) := Fast.checkedFast (by decide +kernel)
private theorem t423006_423007 : SumOk 7749715 129037 2783 2689 95 (-3292) := Fast.checkedFast (by decide +kernel)
private theorem t423005_423007 : SumOk 7749715 129037 2783 2497 287 (-3448) := join (v:=7749715) (i:=129037) (s:=2783) (a:=2497) (n:=192) (m:=95) (z:=(-156)) (w:=(-3292)) t423005_423006 t423006_423007
private theorem t423003_423007 : SumOk 7749715 129037 2783 2113 671 (-1822) := join (v:=7749715) (i:=129037) (s:=2783) (a:=2113) (n:=384) (m:=287) (z:=1626) (w:=(-3448)) t423003_423005 t423005_423007
private theorem t422999_423007 : SumOk 7749715 129037 2783 1345 1439 (-8829) := join (v:=7749715) (i:=129037) (s:=2783) (a:=1345) (n:=768) (m:=671) (z:=(-7007)) (w:=(-1822)) t422999_423003 t423003_423007
private theorem t422992_423007 : SumOk 7749715 129037 2783 1 2783 1 := join (v:=7749715) (i:=129037) (s:=2783) (a:=1) (n:=1344) (m:=1439) (z:=8830) (w:=(-8829)) t422992_422999 t422999_423007
public theorem p14 : SumOk 7749715 129037 2783 1 2783 1 := t422992_423007
private theorem t423007_423008 : SumOk 7748994 129049 2783 1 192 (-106561) := Fast.checkedFast (by decide +kernel)
private theorem t423008_423009 : SumOk 7748994 129049 2783 193 192 112701 := Fast.checkedFast (by decide +kernel)
private theorem t423009_423010 : SumOk 7748994 129049 2783 385 192 73402 := Fast.checkedFast (by decide +kernel)
private theorem t423008_423010 : SumOk 7748994 129049 2783 193 384 186103 := join (v:=7748994) (i:=129049) (s:=2783) (a:=193) (n:=192) (m:=192) (z:=112701) (w:=73402) t423008_423009 t423009_423010
private theorem t423007_423010 : SumOk 7748994 129049 2783 1 576 79542 := join (v:=7748994) (i:=129049) (s:=2783) (a:=1) (n:=192) (m:=384) (z:=(-106561)) (w:=186103) t423007_423008 t423008_423010
private theorem t423010_423011 : SumOk 7748994 129049 2783 577 192 (-78116) := Fast.checkedFast (by decide +kernel)
private theorem t423011_423012 : SumOk 7748994 129049 2783 769 192 36432 := Fast.checkedFast (by decide +kernel)
private theorem t423010_423012 : SumOk 7748994 129049 2783 577 384 (-41684) := join (v:=7748994) (i:=129049) (s:=2783) (a:=577) (n:=192) (m:=192) (z:=(-78116)) (w:=36432) t423010_423011 t423011_423012
private theorem t423012_423013 : SumOk 7748994 129049 2783 961 192 (-51958) := Fast.checkedFast (by decide +kernel)
private theorem t423013_423014 : SumOk 7748994 129049 2783 1153 192 22956 := Fast.checkedFast (by decide +kernel)
private theorem t423012_423014 : SumOk 7748994 129049 2783 961 384 (-29002) := join (v:=7748994) (i:=129049) (s:=2783) (a:=961) (n:=192) (m:=192) (z:=(-51958)) (w:=22956) t423012_423013 t423013_423014
private theorem t423010_423014 : SumOk 7748994 129049 2783 577 768 (-70686) := join (v:=7748994) (i:=129049) (s:=2783) (a:=577) (n:=384) (m:=384) (z:=(-41684)) (w:=(-29002)) t423010_423012 t423012_423014
private theorem t423007_423014 : SumOk 7748994 129049 2783 1 1344 8856 := join (v:=7748994) (i:=129049) (s:=2783) (a:=1) (n:=576) (m:=768) (z:=79542) (w:=(-70686)) t423007_423010 t423010_423014
private theorem t423014_423015 : SumOk 7748994 129049 2783 1345 192 (-994) := Fast.checkedFast (by decide +kernel)
private theorem t423015_423016 : SumOk 7748994 129049 2783 1537 192 (-13604) := Fast.checkedFast (by decide +kernel)
private theorem t423014_423016 : SumOk 7748994 129049 2783 1345 384 (-14598) := join (v:=7748994) (i:=129049) (s:=2783) (a:=1345) (n:=192) (m:=192) (z:=(-994)) (w:=(-13604)) t423014_423015 t423015_423016
private theorem t423016_423017 : SumOk 7748994 129049 2783 1729 192 2216 := Fast.checkedFast (by decide +kernel)
private theorem t423017_423018 : SumOk 7748994 129049 2783 1921 192 5372 := Fast.checkedFast (by decide +kernel)
private theorem t423016_423018 : SumOk 7748994 129049 2783 1729 384 7588 := join (v:=7748994) (i:=129049) (s:=2783) (a:=1729) (n:=192) (m:=192) (z:=2216) (w:=5372) t423016_423017 t423017_423018
private theorem t423014_423018 : SumOk 7748994 129049 2783 1345 768 (-7010) := join (v:=7748994) (i:=129049) (s:=2783) (a:=1345) (n:=384) (m:=384) (z:=(-14598)) (w:=7588) t423014_423016 t423016_423018
private theorem t423018_423019 : SumOk 7748994 129049 2783 2113 192 618 := Fast.checkedFast (by decide +kernel)
private theorem t423019_423020 : SumOk 7748994 129049 2783 2305 192 1003 := Fast.checkedFast (by decide +kernel)
private theorem t423018_423020 : SumOk 7748994 129049 2783 2113 384 1621 := join (v:=7748994) (i:=129049) (s:=2783) (a:=2113) (n:=192) (m:=192) (z:=618) (w:=1003) t423018_423019 t423019_423020
private theorem t423020_423021 : SumOk 7748994 129049 2783 2497 192 (-174) := Fast.checkedFast (by decide +kernel)
private theorem t423021_423022 : SumOk 7748994 129049 2783 2689 95 (-3292) := Fast.checkedFast (by decide +kernel)
private theorem t423020_423022 : SumOk 7748994 129049 2783 2497 287 (-3466) := join (v:=7748994) (i:=129049) (s:=2783) (a:=2497) (n:=192) (m:=95) (z:=(-174)) (w:=(-3292)) t423020_423021 t423021_423022
private theorem t423018_423022 : SumOk 7748994 129049 2783 2113 671 (-1845) := join (v:=7748994) (i:=129049) (s:=2783) (a:=2113) (n:=384) (m:=287) (z:=1621) (w:=(-3466)) t423018_423020 t423020_423022
private theorem t423014_423022 : SumOk 7748994 129049 2783 1345 1439 (-8855) := join (v:=7748994) (i:=129049) (s:=2783) (a:=1345) (n:=768) (m:=671) (z:=(-7010)) (w:=(-1845)) t423014_423018 t423018_423022
private theorem t423007_423022 : SumOk 7748994 129049 2783 1 2783 1 := join (v:=7748994) (i:=129049) (s:=2783) (a:=1) (n:=1344) (m:=1439) (z:=8856) (w:=(-8855)) t423007_423014 t423014_423022
public theorem p15 : SumOk 7748994 129049 2783 1 2783 1 := t423007_423022
private theorem t423022_423023 : SumOk 7748274 129061 2783 1 192 (-106550) := Fast.checkedFast (by decide +kernel)
private theorem t423023_423024 : SumOk 7748274 129061 2783 193 192 112689 := Fast.checkedFast (by decide +kernel)
private theorem t423024_423025 : SumOk 7748274 129061 2783 385 192 73379 := Fast.checkedFast (by decide +kernel)
private theorem t423023_423025 : SumOk 7748274 129061 2783 193 384 186068 := join (v:=7748274) (i:=129061) (s:=2783) (a:=193) (n:=192) (m:=192) (z:=112689) (w:=73379) t423023_423024 t423024_423025
private theorem t423022_423025 : SumOk 7748274 129061 2783 1 576 79518 := join (v:=7748274) (i:=129061) (s:=2783) (a:=1) (n:=192) (m:=384) (z:=(-106550)) (w:=186068) t423022_423023 t423023_423025
private theorem t423025_423026 : SumOk 7748274 129061 2783 577 192 (-78100) := Fast.checkedFast (by decide +kernel)
private theorem t423026_423027 : SumOk 7748274 129061 2783 769 192 36424 := Fast.checkedFast (by decide +kernel)
private theorem t423025_423027 : SumOk 7748274 129061 2783 577 384 (-41676) := join (v:=7748274) (i:=129061) (s:=2783) (a:=577) (n:=192) (m:=192) (z:=(-78100)) (w:=36424) t423025_423026 t423026_423027
private theorem t423027_423028 : SumOk 7748274 129061 2783 961 192 (-51952) := Fast.checkedFast (by decide +kernel)
private theorem t423028_423029 : SumOk 7748274 129061 2783 1153 192 22955 := Fast.checkedFast (by decide +kernel)
private theorem t423027_423029 : SumOk 7748274 129061 2783 961 384 (-28997) := join (v:=7748274) (i:=129061) (s:=2783) (a:=961) (n:=192) (m:=192) (z:=(-51952)) (w:=22955) t423027_423028 t423028_423029
private theorem t423025_423029 : SumOk 7748274 129061 2783 577 768 (-70673) := join (v:=7748274) (i:=129061) (s:=2783) (a:=577) (n:=384) (m:=384) (z:=(-41676)) (w:=(-28997)) t423025_423027 t423027_423029
private theorem t423022_423029 : SumOk 7748274 129061 2783 1 1344 8845 := join (v:=7748274) (i:=129061) (s:=2783) (a:=1) (n:=576) (m:=768) (z:=79518) (w:=(-70673)) t423022_423025 t423025_423029
private theorem t423029_423030 : SumOk 7748274 129061 2783 1345 192 (-990) := Fast.checkedFast (by decide +kernel)
private theorem t423030_423031 : SumOk 7748274 129061 2783 1537 192 (-13588) := Fast.checkedFast (by decide +kernel)
private theorem t423029_423031 : SumOk 7748274 129061 2783 1345 384 (-14578) := join (v:=7748274) (i:=129061) (s:=2783) (a:=1345) (n:=192) (m:=192) (z:=(-990)) (w:=(-13588)) t423029_423030 t423030_423031
private theorem t423031_423032 : SumOk 7748274 129061 2783 1729 192 2209 := Fast.checkedFast (by decide +kernel)
private theorem t423032_423033 : SumOk 7748274 129061 2783 1921 192 5377 := Fast.checkedFast (by decide +kernel)
private theorem t423031_423033 : SumOk 7748274 129061 2783 1729 384 7586 := join (v:=7748274) (i:=129061) (s:=2783) (a:=1729) (n:=192) (m:=192) (z:=2209) (w:=5377) t423031_423032 t423032_423033
private theorem t423029_423033 : SumOk 7748274 129061 2783 1345 768 (-6992) := join (v:=7748274) (i:=129061) (s:=2783) (a:=1345) (n:=384) (m:=384) (z:=(-14578)) (w:=7586) t423029_423031 t423031_423033
private theorem t423033_423034 : SumOk 7748274 129061 2783 2113 192 619 := Fast.checkedFast (by decide +kernel)
private theorem t423034_423035 : SumOk 7748274 129061 2783 2305 192 994 := Fast.checkedFast (by decide +kernel)
private theorem t423033_423035 : SumOk 7748274 129061 2783 2113 384 1613 := join (v:=7748274) (i:=129061) (s:=2783) (a:=2113) (n:=192) (m:=192) (z:=619) (w:=994) t423033_423034 t423034_423035
private theorem t423035_423036 : SumOk 7748274 129061 2783 2497 192 (-182) := Fast.checkedFast (by decide +kernel)
private theorem t423036_423037 : SumOk 7748274 129061 2783 2689 95 (-3283) := Fast.checkedFast (by decide +kernel)
private theorem t423035_423037 : SumOk 7748274 129061 2783 2497 287 (-3465) := join (v:=7748274) (i:=129061) (s:=2783) (a:=2497) (n:=192) (m:=95) (z:=(-182)) (w:=(-3283)) t423035_423036 t423036_423037
private theorem t423033_423037 : SumOk 7748274 129061 2783 2113 671 (-1852) := join (v:=7748274) (i:=129061) (s:=2783) (a:=2113) (n:=384) (m:=287) (z:=1613) (w:=(-3465)) t423033_423035 t423035_423037
private theorem t423029_423037 : SumOk 7748274 129061 2783 1345 1439 (-8844) := join (v:=7748274) (i:=129061) (s:=2783) (a:=1345) (n:=768) (m:=671) (z:=(-6992)) (w:=(-1852)) t423029_423033 t423033_423037
private theorem t423022_423037 : SumOk 7748274 129061 2783 1 2783 1 := join (v:=7748274) (i:=129061) (s:=2783) (a:=1) (n:=1344) (m:=1439) (z:=8845) (w:=(-8844)) t423022_423029 t423029_423037
public theorem p16 : SumOk 7748274 129061 2783 1 2783 1 := t423022_423037
private theorem t423037_423038 : SumOk 7746953 129083 2783 1 192 (-106532) := Fast.checkedFast (by decide +kernel)
private theorem t423038_423039 : SumOk 7746953 129083 2783 193 192 112651 := Fast.checkedFast (by decide +kernel)
private theorem t423039_423040 : SumOk 7746953 129083 2783 385 192 73356 := Fast.checkedFast (by decide +kernel)
private theorem t423038_423040 : SumOk 7746953 129083 2783 193 384 186007 := join (v:=7746953) (i:=129083) (s:=2783) (a:=193) (n:=192) (m:=192) (z:=112651) (w:=73356) t423038_423039 t423039_423040
private theorem t423037_423040 : SumOk 7746953 129083 2783 1 576 79475 := join (v:=7746953) (i:=129083) (s:=2783) (a:=1) (n:=192) (m:=384) (z:=(-106532)) (w:=186007) t423037_423038 t423038_423040
private theorem t423040_423041 : SumOk 7746953 129083 2783 577 192 (-78080) := Fast.checkedFast (by decide +kernel)
private theorem t423041_423042 : SumOk 7746953 129083 2783 769 192 36429 := Fast.checkedFast (by decide +kernel)
private theorem t423040_423042 : SumOk 7746953 129083 2783 577 384 (-41651) := join (v:=7746953) (i:=129083) (s:=2783) (a:=577) (n:=192) (m:=192) (z:=(-78080)) (w:=36429) t423040_423041 t423041_423042
private theorem t423042_423043 : SumOk 7746953 129083 2783 961 192 (-51937) := Fast.checkedFast (by decide +kernel)
private theorem t423043_423044 : SumOk 7746953 129083 2783 1153 192 22948 := Fast.checkedFast (by decide +kernel)
private theorem t423042_423044 : SumOk 7746953 129083 2783 961 384 (-28989) := join (v:=7746953) (i:=129083) (s:=2783) (a:=961) (n:=192) (m:=192) (z:=(-51937)) (w:=22948) t423042_423043 t423043_423044
private theorem t423040_423044 : SumOk 7746953 129083 2783 577 768 (-70640) := join (v:=7746953) (i:=129083) (s:=2783) (a:=577) (n:=384) (m:=384) (z:=(-41651)) (w:=(-28989)) t423040_423042 t423042_423044
private theorem t423037_423044 : SumOk 7746953 129083 2783 1 1344 8835 := join (v:=7746953) (i:=129083) (s:=2783) (a:=1) (n:=576) (m:=768) (z:=79475) (w:=(-70640)) t423037_423040 t423040_423044
private theorem t423044_423045 : SumOk 7746953 129083 2783 1345 192 (-974) := Fast.checkedFast (by decide +kernel)
private theorem t423045_423046 : SumOk 7746953 129083 2783 1537 192 (-13596) := Fast.checkedFast (by decide +kernel)
private theorem t423044_423046 : SumOk 7746953 129083 2783 1345 384 (-14570) := join (v:=7746953) (i:=129083) (s:=2783) (a:=1345) (n:=192) (m:=192) (z:=(-974)) (w:=(-13596)) t423044_423045 t423045_423046
private theorem t423046_423047 : SumOk 7746953 129083 2783 1729 192 2204 := Fast.checkedFast (by decide +kernel)
private theorem t423047_423048 : SumOk 7746953 129083 2783 1921 192 5371 := Fast.checkedFast (by decide +kernel)
private theorem t423046_423048 : SumOk 7746953 129083 2783 1729 384 7575 := join (v:=7746953) (i:=129083) (s:=2783) (a:=1729) (n:=192) (m:=192) (z:=2204) (w:=5371) t423046_423047 t423047_423048
private theorem t423044_423048 : SumOk 7746953 129083 2783 1345 768 (-6995) := join (v:=7746953) (i:=129083) (s:=2783) (a:=1345) (n:=384) (m:=384) (z:=(-14570)) (w:=7575) t423044_423046 t423046_423048
private theorem t423048_423049 : SumOk 7746953 129083 2783 2113 192 625 := Fast.checkedFast (by decide +kernel)
private theorem t423049_423050 : SumOk 7746953 129083 2783 2305 192 990 := Fast.checkedFast (by decide +kernel)
private theorem t423048_423050 : SumOk 7746953 129083 2783 2113 384 1615 := join (v:=7746953) (i:=129083) (s:=2783) (a:=2113) (n:=192) (m:=192) (z:=625) (w:=990) t423048_423049 t423049_423050
private theorem t423050_423051 : SumOk 7746953 129083 2783 2497 192 (-186) := Fast.checkedFast (by decide +kernel)
private theorem t423051_423052 : SumOk 7746953 129083 2783 2689 95 (-3268) := Fast.checkedFast (by decide +kernel)
private theorem t423050_423052 : SumOk 7746953 129083 2783 2497 287 (-3454) := join (v:=7746953) (i:=129083) (s:=2783) (a:=2497) (n:=192) (m:=95) (z:=(-186)) (w:=(-3268)) t423050_423051 t423051_423052
private theorem t423048_423052 : SumOk 7746953 129083 2783 2113 671 (-1839) := join (v:=7746953) (i:=129083) (s:=2783) (a:=2113) (n:=384) (m:=287) (z:=1615) (w:=(-3454)) t423048_423050 t423050_423052
private theorem t423044_423052 : SumOk 7746953 129083 2783 1345 1439 (-8834) := join (v:=7746953) (i:=129083) (s:=2783) (a:=1345) (n:=768) (m:=671) (z:=(-6995)) (w:=(-1839)) t423044_423048 t423048_423052
private theorem t423037_423052 : SumOk 7746953 129083 2783 1 2783 1 := join (v:=7746953) (i:=129083) (s:=2783) (a:=1) (n:=1344) (m:=1439) (z:=8835) (w:=(-8834)) t423037_423044 t423044_423052
public theorem p17 : SumOk 7746953 129083 2783 1 2783 1 := t423037_423052
private theorem t423052_423053 : SumOk 7746593 129089 2783 1 192 (-106519) := Fast.checkedFast (by decide +kernel)
private theorem t423053_423054 : SumOk 7746593 129089 2783 193 192 112649 := Fast.checkedFast (by decide +kernel)
private theorem t423054_423055 : SumOk 7746593 129089 2783 385 192 73360 := Fast.checkedFast (by decide +kernel)
private theorem t423053_423055 : SumOk 7746593 129089 2783 193 384 186009 := join (v:=7746593) (i:=129089) (s:=2783) (a:=193) (n:=192) (m:=192) (z:=112649) (w:=73360) t423053_423054 t423054_423055
private theorem t423052_423055 : SumOk 7746593 129089 2783 1 576 79490 := join (v:=7746593) (i:=129089) (s:=2783) (a:=1) (n:=192) (m:=384) (z:=(-106519)) (w:=186009) t423052_423053 t423053_423055
private theorem t423055_423056 : SumOk 7746593 129089 2783 577 192 (-78081) := Fast.checkedFast (by decide +kernel)
private theorem t423056_423057 : SumOk 7746593 129089 2783 769 192 36413 := Fast.checkedFast (by decide +kernel)
private theorem t423055_423057 : SumOk 7746593 129089 2783 577 384 (-41668) := join (v:=7746593) (i:=129089) (s:=2783) (a:=577) (n:=192) (m:=192) (z:=(-78081)) (w:=36413) t423055_423056 t423056_423057
private theorem t423057_423058 : SumOk 7746593 129089 2783 961 192 (-51936) := Fast.checkedFast (by decide +kernel)
private theorem t423058_423059 : SumOk 7746593 129089 2783 1153 192 22953 := Fast.checkedFast (by decide +kernel)
private theorem t423057_423059 : SumOk 7746593 129089 2783 961 384 (-28983) := join (v:=7746593) (i:=129089) (s:=2783) (a:=961) (n:=192) (m:=192) (z:=(-51936)) (w:=22953) t423057_423058 t423058_423059
private theorem t423055_423059 : SumOk 7746593 129089 2783 577 768 (-70651) := join (v:=7746593) (i:=129089) (s:=2783) (a:=577) (n:=384) (m:=384) (z:=(-41668)) (w:=(-28983)) t423055_423057 t423057_423059
private theorem t423052_423059 : SumOk 7746593 129089 2783 1 1344 8839 := join (v:=7746593) (i:=129089) (s:=2783) (a:=1) (n:=576) (m:=768) (z:=79490) (w:=(-70651)) t423052_423055 t423055_423059
private theorem t423059_423060 : SumOk 7746593 129089 2783 1345 192 (-981) := Fast.checkedFast (by decide +kernel)
private theorem t423060_423061 : SumOk 7746593 129089 2783 1537 192 (-13592) := Fast.checkedFast (by decide +kernel)
private theorem t423059_423061 : SumOk 7746593 129089 2783 1345 384 (-14573) := join (v:=7746593) (i:=129089) (s:=2783) (a:=1345) (n:=192) (m:=192) (z:=(-981)) (w:=(-13592)) t423059_423060 t423060_423061
private theorem t423061_423062 : SumOk 7746593 129089 2783 1729 192 2206 := Fast.checkedFast (by decide +kernel)
private theorem t423062_423063 : SumOk 7746593 129089 2783 1921 192 5371 := Fast.checkedFast (by decide +kernel)
private theorem t423061_423063 : SumOk 7746593 129089 2783 1729 384 7577 := join (v:=7746593) (i:=129089) (s:=2783) (a:=1729) (n:=192) (m:=192) (z:=2206) (w:=5371) t423061_423062 t423062_423063
private theorem t423059_423063 : SumOk 7746593 129089 2783 1345 768 (-6996) := join (v:=7746593) (i:=129089) (s:=2783) (a:=1345) (n:=384) (m:=384) (z:=(-14573)) (w:=7577) t423059_423061 t423061_423063
private theorem t423063_423064 : SumOk 7746593 129089 2783 2113 192 631 := Fast.checkedFast (by decide +kernel)
private theorem t423064_423065 : SumOk 7746593 129089 2783 2305 192 990 := Fast.checkedFast (by decide +kernel)
private theorem t423063_423065 : SumOk 7746593 129089 2783 2113 384 1621 := join (v:=7746593) (i:=129089) (s:=2783) (a:=2113) (n:=192) (m:=192) (z:=631) (w:=990) t423063_423064 t423064_423065
private theorem t423065_423066 : SumOk 7746593 129089 2783 2497 192 (-192) := Fast.checkedFast (by decide +kernel)
private theorem t423066_423067 : SumOk 7746593 129089 2783 2689 95 (-3271) := Fast.checkedFast (by decide +kernel)
private theorem t423065_423067 : SumOk 7746593 129089 2783 2497 287 (-3463) := join (v:=7746593) (i:=129089) (s:=2783) (a:=2497) (n:=192) (m:=95) (z:=(-192)) (w:=(-3271)) t423065_423066 t423066_423067
private theorem t423063_423067 : SumOk 7746593 129089 2783 2113 671 (-1842) := join (v:=7746593) (i:=129089) (s:=2783) (a:=2113) (n:=384) (m:=287) (z:=1621) (w:=(-3463)) t423063_423065 t423065_423067
private theorem t423059_423067 : SumOk 7746593 129089 2783 1345 1439 (-8838) := join (v:=7746593) (i:=129089) (s:=2783) (a:=1345) (n:=768) (m:=671) (z:=(-6996)) (w:=(-1842)) t423059_423063 t423063_423067
private theorem t423052_423067 : SumOk 7746593 129089 2783 1 2783 1 := join (v:=7746593) (i:=129089) (s:=2783) (a:=1) (n:=1344) (m:=1439) (z:=8839) (w:=(-8838)) t423052_423059 t423059_423067
public theorem p18 : SumOk 7746593 129089 2783 1 2783 1 := t423052_423067
private theorem t423067_423068 : SumOk 7746113 129097 2783 1 192 (-106523) := Fast.checkedFast (by decide +kernel)
private theorem t423068_423069 : SumOk 7746113 129097 2783 193 192 112652 := Fast.checkedFast (by decide +kernel)
private theorem t423069_423070 : SumOk 7746113 129097 2783 385 192 73360 := Fast.checkedFast (by decide +kernel)
private theorem t423068_423070 : SumOk 7746113 129097 2783 193 384 186012 := join (v:=7746113) (i:=129097) (s:=2783) (a:=193) (n:=192) (m:=192) (z:=112652) (w:=73360) t423068_423069 t423069_423070
private theorem t423067_423070 : SumOk 7746113 129097 2783 1 576 79489 := join (v:=7746113) (i:=129097) (s:=2783) (a:=1) (n:=192) (m:=384) (z:=(-106523)) (w:=186012) t423067_423068 t423068_423070
private theorem t423070_423071 : SumOk 7746113 129097 2783 577 192 (-78056) := Fast.checkedFast (by decide +kernel)
private theorem t423071_423072 : SumOk 7746113 129097 2783 769 192 36415 := Fast.checkedFast (by decide +kernel)
private theorem t423070_423072 : SumOk 7746113 129097 2783 577 384 (-41641) := join (v:=7746113) (i:=129097) (s:=2783) (a:=577) (n:=192) (m:=192) (z:=(-78056)) (w:=36415) t423070_423071 t423071_423072
private theorem t423072_423073 : SumOk 7746113 129097 2783 961 192 (-51936) := Fast.checkedFast (by decide +kernel)
private theorem t423073_423074 : SumOk 7746113 129097 2783 1153 192 22949 := Fast.checkedFast (by decide +kernel)
private theorem t423072_423074 : SumOk 7746113 129097 2783 961 384 (-28987) := join (v:=7746113) (i:=129097) (s:=2783) (a:=961) (n:=192) (m:=192) (z:=(-51936)) (w:=22949) t423072_423073 t423073_423074
private theorem t423070_423074 : SumOk 7746113 129097 2783 577 768 (-70628) := join (v:=7746113) (i:=129097) (s:=2783) (a:=577) (n:=384) (m:=384) (z:=(-41641)) (w:=(-28987)) t423070_423072 t423072_423074
private theorem t423067_423074 : SumOk 7746113 129097 2783 1 1344 8861 := join (v:=7746113) (i:=129097) (s:=2783) (a:=1) (n:=576) (m:=768) (z:=79489) (w:=(-70628)) t423067_423070 t423070_423074
private theorem t423074_423075 : SumOk 7746113 129097 2783 1345 192 (-989) := Fast.checkedFast (by decide +kernel)
private theorem t423075_423076 : SumOk 7746113 129097 2783 1537 192 (-13597) := Fast.checkedFast (by decide +kernel)
private theorem t423074_423076 : SumOk 7746113 129097 2783 1345 384 (-14586) := join (v:=7746113) (i:=129097) (s:=2783) (a:=1345) (n:=192) (m:=192) (z:=(-989)) (w:=(-13597)) t423074_423075 t423075_423076
private theorem t423076_423077 : SumOk 7746113 129097 2783 1729 192 2205 := Fast.checkedFast (by decide +kernel)
private theorem t423077_423078 : SumOk 7746113 129097 2783 1921 192 5365 := Fast.checkedFast (by decide +kernel)
private theorem t423076_423078 : SumOk 7746113 129097 2783 1729 384 7570 := join (v:=7746113) (i:=129097) (s:=2783) (a:=1729) (n:=192) (m:=192) (z:=2205) (w:=5365) t423076_423077 t423077_423078
private theorem t423074_423078 : SumOk 7746113 129097 2783 1345 768 (-7016) := join (v:=7746113) (i:=129097) (s:=2783) (a:=1345) (n:=384) (m:=384) (z:=(-14586)) (w:=7570) t423074_423076 t423076_423078
private theorem t423078_423079 : SumOk 7746113 129097 2783 2113 192 636 := Fast.checkedFast (by decide +kernel)
private theorem t423079_423080 : SumOk 7746113 129097 2783 2305 192 993 := Fast.checkedFast (by decide +kernel)
private theorem t423078_423080 : SumOk 7746113 129097 2783 2113 384 1629 := join (v:=7746113) (i:=129097) (s:=2783) (a:=2113) (n:=192) (m:=192) (z:=636) (w:=993) t423078_423079 t423079_423080
private theorem t423080_423081 : SumOk 7746113 129097 2783 2497 192 (-203) := Fast.checkedFast (by decide +kernel)
private theorem t423081_423082 : SumOk 7746113 129097 2783 2689 95 (-3270) := Fast.checkedFast (by decide +kernel)
private theorem t423080_423082 : SumOk 7746113 129097 2783 2497 287 (-3473) := join (v:=7746113) (i:=129097) (s:=2783) (a:=2497) (n:=192) (m:=95) (z:=(-203)) (w:=(-3270)) t423080_423081 t423081_423082
private theorem t423078_423082 : SumOk 7746113 129097 2783 2113 671 (-1844) := join (v:=7746113) (i:=129097) (s:=2783) (a:=2113) (n:=384) (m:=287) (z:=1629) (w:=(-3473)) t423078_423080 t423080_423082
private theorem t423074_423082 : SumOk 7746113 129097 2783 1345 1439 (-8860) := join (v:=7746113) (i:=129097) (s:=2783) (a:=1345) (n:=768) (m:=671) (z:=(-7016)) (w:=(-1844)) t423074_423078 t423078_423082
private theorem t423067_423082 : SumOk 7746113 129097 2783 1 2783 1 := join (v:=7746113) (i:=129097) (s:=2783) (a:=1) (n:=1344) (m:=1439) (z:=8861) (w:=(-8860)) t423067_423074 t423074_423082
public theorem p19 : SumOk 7746113 129097 2783 1 2783 1 := t423067_423082
private theorem t423082_423083 : SumOk 7745153 129113 2783 1 192 (-106538) := Fast.checkedFast (by decide +kernel)
private theorem t423083_423084 : SumOk 7745153 129113 2783 193 192 112628 := Fast.checkedFast (by decide +kernel)
private theorem t423084_423085 : SumOk 7745153 129113 2783 385 192 73362 := Fast.checkedFast (by decide +kernel)
private theorem t423083_423085 : SumOk 7745153 129113 2783 193 384 185990 := join (v:=7745153) (i:=129113) (s:=2783) (a:=193) (n:=192) (m:=192) (z:=112628) (w:=73362) t423083_423084 t423084_423085
private theorem t423082_423085 : SumOk 7745153 129113 2783 1 576 79452 := join (v:=7745153) (i:=129113) (s:=2783) (a:=1) (n:=192) (m:=384) (z:=(-106538)) (w:=185990) t423082_423083 t423083_423085
private theorem t423085_423086 : SumOk 7745153 129113 2783 577 192 (-78025) := Fast.checkedFast (by decide +kernel)
private theorem t423086_423087 : SumOk 7745153 129113 2783 769 192 36408 := Fast.checkedFast (by decide +kernel)
private theorem t423085_423087 : SumOk 7745153 129113 2783 577 384 (-41617) := join (v:=7745153) (i:=129113) (s:=2783) (a:=577) (n:=192) (m:=192) (z:=(-78025)) (w:=36408) t423085_423086 t423086_423087
private theorem t423087_423088 : SumOk 7745153 129113 2783 961 192 (-51928) := Fast.checkedFast (by decide +kernel)
private theorem t423088_423089 : SumOk 7745153 129113 2783 1153 192 22940 := Fast.checkedFast (by decide +kernel)
private theorem t423087_423089 : SumOk 7745153 129113 2783 961 384 (-28988) := join (v:=7745153) (i:=129113) (s:=2783) (a:=961) (n:=192) (m:=192) (z:=(-51928)) (w:=22940) t423087_423088 t423088_423089
private theorem t423085_423089 : SumOk 7745153 129113 2783 577 768 (-70605) := join (v:=7745153) (i:=129113) (s:=2783) (a:=577) (n:=384) (m:=384) (z:=(-41617)) (w:=(-28988)) t423085_423087 t423087_423089
private theorem t423082_423089 : SumOk 7745153 129113 2783 1 1344 8847 := join (v:=7745153) (i:=129113) (s:=2783) (a:=1) (n:=576) (m:=768) (z:=79452) (w:=(-70605)) t423082_423085 t423085_423089
private theorem t423089_423090 : SumOk 7745153 129113 2783 1345 192 (-984) := Fast.checkedFast (by decide +kernel)
private theorem t423090_423091 : SumOk 7745153 129113 2783 1537 192 (-13587) := Fast.checkedFast (by decide +kernel)
private theorem t423089_423091 : SumOk 7745153 129113 2783 1345 384 (-14571) := join (v:=7745153) (i:=129113) (s:=2783) (a:=1345) (n:=192) (m:=192) (z:=(-984)) (w:=(-13587)) t423089_423090 t423090_423091
private theorem t423091_423092 : SumOk 7745153 129113 2783 1729 192 2199 := Fast.checkedFast (by decide +kernel)
private theorem t423092_423093 : SumOk 7745153 129113 2783 1921 192 5371 := Fast.checkedFast (by decide +kernel)
private theorem t423091_423093 : SumOk 7745153 129113 2783 1729 384 7570 := join (v:=7745153) (i:=129113) (s:=2783) (a:=1729) (n:=192) (m:=192) (z:=2199) (w:=5371) t423091_423092 t423092_423093
private theorem t423089_423093 : SumOk 7745153 129113 2783 1345 768 (-7001) := join (v:=7745153) (i:=129113) (s:=2783) (a:=1345) (n:=384) (m:=384) (z:=(-14571)) (w:=7570) t423089_423091 t423091_423093
private theorem t423093_423094 : SumOk 7745153 129113 2783 2113 192 642 := Fast.checkedFast (by decide +kernel)
private theorem t423094_423095 : SumOk 7745153 129113 2783 2305 192 987 := Fast.checkedFast (by decide +kernel)
private theorem t423093_423095 : SumOk 7745153 129113 2783 2113 384 1629 := join (v:=7745153) (i:=129113) (s:=2783) (a:=2113) (n:=192) (m:=192) (z:=642) (w:=987) t423093_423094 t423094_423095
private theorem t423095_423096 : SumOk 7745153 129113 2783 2497 192 (-213) := Fast.checkedFast (by decide +kernel)
private theorem t423096_423097 : SumOk 7745153 129113 2783 2689 95 (-3261) := Fast.checkedFast (by decide +kernel)
private theorem t423095_423097 : SumOk 7745153 129113 2783 2497 287 (-3474) := join (v:=7745153) (i:=129113) (s:=2783) (a:=2497) (n:=192) (m:=95) (z:=(-213)) (w:=(-3261)) t423095_423096 t423096_423097
private theorem t423093_423097 : SumOk 7745153 129113 2783 2113 671 (-1845) := join (v:=7745153) (i:=129113) (s:=2783) (a:=2113) (n:=384) (m:=287) (z:=1629) (w:=(-3474)) t423093_423095 t423095_423097
private theorem t423089_423097 : SumOk 7745153 129113 2783 1345 1439 (-8846) := join (v:=7745153) (i:=129113) (s:=2783) (a:=1345) (n:=768) (m:=671) (z:=(-7001)) (w:=(-1845)) t423089_423093 t423093_423097
private theorem t423082_423097 : SumOk 7745153 129113 2783 1 2783 1 := join (v:=7745153) (i:=129113) (s:=2783) (a:=1) (n:=1344) (m:=1439) (z:=8847) (w:=(-8846)) t423082_423089 t423089_423097
public theorem p20 : SumOk 7745153 129113 2783 1 2783 1 := t423082_423097
private theorem t423097_423098 : SumOk 7744793 129119 2782 1 192 (-106537) := Fast.checkedFast (by decide +kernel)
private theorem t423098_423099 : SumOk 7744793 129119 2782 193 192 112641 := Fast.checkedFast (by decide +kernel)
private theorem t423099_423100 : SumOk 7744793 129119 2782 385 192 73367 := Fast.checkedFast (by decide +kernel)
private theorem t423098_423100 : SumOk 7744793 129119 2782 193 384 186008 := join (v:=7744793) (i:=129119) (s:=2782) (a:=193) (n:=192) (m:=192) (z:=112641) (w:=73367) t423098_423099 t423099_423100
private theorem t423097_423100 : SumOk 7744793 129119 2782 1 576 79471 := join (v:=7744793) (i:=129119) (s:=2782) (a:=1) (n:=192) (m:=384) (z:=(-106537)) (w:=186008) t423097_423098 t423098_423100
private theorem t423100_423101 : SumOk 7744793 129119 2782 577 192 (-78030) := Fast.checkedFast (by decide +kernel)
private theorem t423101_423102 : SumOk 7744793 129119 2782 769 192 36397 := Fast.checkedFast (by decide +kernel)
private theorem t423100_423102 : SumOk 7744793 129119 2782 577 384 (-41633) := join (v:=7744793) (i:=129119) (s:=2782) (a:=577) (n:=192) (m:=192) (z:=(-78030)) (w:=36397) t423100_423101 t423101_423102
private theorem t423102_423103 : SumOk 7744793 129119 2782 961 192 (-51947) := Fast.checkedFast (by decide +kernel)
private theorem t423103_423104 : SumOk 7744793 129119 2782 1153 192 22951 := Fast.checkedFast (by decide +kernel)
private theorem t423102_423104 : SumOk 7744793 129119 2782 961 384 (-28996) := join (v:=7744793) (i:=129119) (s:=2782) (a:=961) (n:=192) (m:=192) (z:=(-51947)) (w:=22951) t423102_423103 t423103_423104
private theorem t423100_423104 : SumOk 7744793 129119 2782 577 768 (-70629) := join (v:=7744793) (i:=129119) (s:=2782) (a:=577) (n:=384) (m:=384) (z:=(-41633)) (w:=(-28996)) t423100_423102 t423102_423104
private theorem t423097_423104 : SumOk 7744793 129119 2782 1 1344 8842 := join (v:=7744793) (i:=129119) (s:=2782) (a:=1) (n:=576) (m:=768) (z:=79471) (w:=(-70629)) t423097_423100 t423100_423104
private theorem t423104_423105 : SumOk 7744793 129119 2782 1345 192 (-1008) := Fast.checkedFast (by decide +kernel)
private theorem t423105_423106 : SumOk 7744793 129119 2782 1537 192 (-13586) := Fast.checkedFast (by decide +kernel)
private theorem t423104_423106 : SumOk 7744793 129119 2782 1345 384 (-14594) := join (v:=7744793) (i:=129119) (s:=2782) (a:=1345) (n:=192) (m:=192) (z:=(-1008)) (w:=(-13586)) t423104_423105 t423105_423106
private theorem t423106_423107 : SumOk 7744793 129119 2782 1729 192 2207 := Fast.checkedFast (by decide +kernel)
private theorem t423107_423108 : SumOk 7744793 129119 2782 1921 192 5379 := Fast.checkedFast (by decide +kernel)
private theorem t423106_423108 : SumOk 7744793 129119 2782 1729 384 7586 := join (v:=7744793) (i:=129119) (s:=2782) (a:=1729) (n:=192) (m:=192) (z:=2207) (w:=5379) t423106_423107 t423107_423108
private theorem t423104_423108 : SumOk 7744793 129119 2782 1345 768 (-7008) := join (v:=7744793) (i:=129119) (s:=2782) (a:=1345) (n:=384) (m:=384) (z:=(-14594)) (w:=7586) t423104_423106 t423106_423108
private theorem t423108_423109 : SumOk 7744793 129119 2782 2113 192 637 := Fast.checkedFast (by decide +kernel)
private theorem t423109_423110 : SumOk 7744793 129119 2782 2305 192 984 := Fast.checkedFast (by decide +kernel)
private theorem t423108_423110 : SumOk 7744793 129119 2782 2113 384 1621 := join (v:=7744793) (i:=129119) (s:=2782) (a:=2113) (n:=192) (m:=192) (z:=637) (w:=984) t423108_423109 t423109_423110
private theorem t423110_423111 : SumOk 7744793 129119 2782 2497 192 (-204) := Fast.checkedFast (by decide +kernel)
private theorem t423111_423112 : SumOk 7744793 129119 2782 2689 94 (-3250) := Fast.checkedFast (by decide +kernel)
private theorem t423110_423112 : SumOk 7744793 129119 2782 2497 286 (-3454) := join (v:=7744793) (i:=129119) (s:=2782) (a:=2497) (n:=192) (m:=94) (z:=(-204)) (w:=(-3250)) t423110_423111 t423111_423112
private theorem t423108_423112 : SumOk 7744793 129119 2782 2113 670 (-1833) := join (v:=7744793) (i:=129119) (s:=2782) (a:=2113) (n:=384) (m:=286) (z:=1621) (w:=(-3454)) t423108_423110 t423110_423112
private theorem t423104_423112 : SumOk 7744793 129119 2782 1345 1438 (-8841) := join (v:=7744793) (i:=129119) (s:=2782) (a:=1345) (n:=768) (m:=670) (z:=(-7008)) (w:=(-1833)) t423104_423108 t423108_423112
private theorem t423097_423112 : SumOk 7744793 129119 2782 1 2782 1 := join (v:=7744793) (i:=129119) (s:=2782) (a:=1) (n:=1344) (m:=1438) (z:=8842) (w:=(-8841)) t423097_423104 t423104_423112
public theorem p21 : SumOk 7744793 129119 2782 1 2782 1 := t423097_423112
private theorem t423112_423113 : SumOk 7744673 129121 2782 1 192 (-106539) := Fast.checkedFast (by decide +kernel)
private theorem t423113_423114 : SumOk 7744673 129121 2782 193 192 112626 := Fast.checkedFast (by decide +kernel)
private theorem t423114_423115 : SumOk 7744673 129121 2782 385 192 73360 := Fast.checkedFast (by decide +kernel)
private theorem t423113_423115 : SumOk 7744673 129121 2782 193 384 185986 := join (v:=7744673) (i:=129121) (s:=2782) (a:=193) (n:=192) (m:=192) (z:=112626) (w:=73360) t423113_423114 t423114_423115
private theorem t423112_423115 : SumOk 7744673 129121 2782 1 576 79447 := join (v:=7744673) (i:=129121) (s:=2782) (a:=1) (n:=192) (m:=384) (z:=(-106539)) (w:=185986) t423112_423113 t423113_423115
private theorem t423115_423116 : SumOk 7744673 129121 2782 577 192 (-78026) := Fast.checkedFast (by decide +kernel)
private theorem t423116_423117 : SumOk 7744673 129121 2782 769 192 36406 := Fast.checkedFast (by decide +kernel)
private theorem t423115_423117 : SumOk 7744673 129121 2782 577 384 (-41620) := join (v:=7744673) (i:=129121) (s:=2782) (a:=577) (n:=192) (m:=192) (z:=(-78026)) (w:=36406) t423115_423116 t423116_423117
private theorem t423117_423118 : SumOk 7744673 129121 2782 961 192 (-51933) := Fast.checkedFast (by decide +kernel)
private theorem t423118_423119 : SumOk 7744673 129121 2782 1153 192 22952 := Fast.checkedFast (by decide +kernel)
private theorem t423117_423119 : SumOk 7744673 129121 2782 961 384 (-28981) := join (v:=7744673) (i:=129121) (s:=2782) (a:=961) (n:=192) (m:=192) (z:=(-51933)) (w:=22952) t423117_423118 t423118_423119
private theorem t423115_423119 : SumOk 7744673 129121 2782 577 768 (-70601) := join (v:=7744673) (i:=129121) (s:=2782) (a:=577) (n:=384) (m:=384) (z:=(-41620)) (w:=(-28981)) t423115_423117 t423117_423119
private theorem t423112_423119 : SumOk 7744673 129121 2782 1 1344 8846 := join (v:=7744673) (i:=129121) (s:=2782) (a:=1) (n:=576) (m:=768) (z:=79447) (w:=(-70601)) t423112_423115 t423115_423119
private theorem t423119_423120 : SumOk 7744673 129121 2782 1345 192 (-1004) := Fast.checkedFast (by decide +kernel)
private theorem t423120_423121 : SumOk 7744673 129121 2782 1537 192 (-13590) := Fast.checkedFast (by decide +kernel)
private theorem t423119_423121 : SumOk 7744673 129121 2782 1345 384 (-14594) := join (v:=7744673) (i:=129121) (s:=2782) (a:=1345) (n:=192) (m:=192) (z:=(-1004)) (w:=(-13590)) t423119_423120 t423120_423121
private theorem t423121_423122 : SumOk 7744673 129121 2782 1729 192 2205 := Fast.checkedFast (by decide +kernel)
private theorem t423122_423123 : SumOk 7744673 129121 2782 1921 192 5377 := Fast.checkedFast (by decide +kernel)
private theorem t423121_423123 : SumOk 7744673 129121 2782 1729 384 7582 := join (v:=7744673) (i:=129121) (s:=2782) (a:=1729) (n:=192) (m:=192) (z:=2205) (w:=5377) t423121_423122 t423122_423123
private theorem t423119_423123 : SumOk 7744673 129121 2782 1345 768 (-7012) := join (v:=7744673) (i:=129121) (s:=2782) (a:=1345) (n:=384) (m:=384) (z:=(-14594)) (w:=7582) t423119_423121 t423121_423123
private theorem t423123_423124 : SumOk 7744673 129121 2782 2113 192 632 := Fast.checkedFast (by decide +kernel)
private theorem t423124_423125 : SumOk 7744673 129121 2782 2305 192 986 := Fast.checkedFast (by decide +kernel)
private theorem t423123_423125 : SumOk 7744673 129121 2782 2113 384 1618 := join (v:=7744673) (i:=129121) (s:=2782) (a:=2113) (n:=192) (m:=192) (z:=632) (w:=986) t423123_423124 t423124_423125
private theorem t423125_423126 : SumOk 7744673 129121 2782 2497 192 (-205) := Fast.checkedFast (by decide +kernel)
private theorem t423126_423127 : SumOk 7744673 129121 2782 2689 94 (-3246) := Fast.checkedFast (by decide +kernel)
private theorem t423125_423127 : SumOk 7744673 129121 2782 2497 286 (-3451) := join (v:=7744673) (i:=129121) (s:=2782) (a:=2497) (n:=192) (m:=94) (z:=(-205)) (w:=(-3246)) t423125_423126 t423126_423127
private theorem t423123_423127 : SumOk 7744673 129121 2782 2113 670 (-1833) := join (v:=7744673) (i:=129121) (s:=2782) (a:=2113) (n:=384) (m:=286) (z:=1618) (w:=(-3451)) t423123_423125 t423125_423127
private theorem t423119_423127 : SumOk 7744673 129121 2782 1345 1438 (-8845) := join (v:=7744673) (i:=129121) (s:=2782) (a:=1345) (n:=768) (m:=670) (z:=(-7012)) (w:=(-1833)) t423119_423123 t423123_423127
private theorem t423112_423127 : SumOk 7744673 129121 2782 1 2782 1 := join (v:=7744673) (i:=129121) (s:=2782) (a:=1) (n:=1344) (m:=1438) (z:=8846) (w:=(-8845)) t423112_423119 t423119_423127
public theorem p22 : SumOk 7744673 129121 2782 1 2782 1 := t423112_423127
private theorem t423127_423128 : SumOk 7744313 129127 2782 1 192 (-106508) := Fast.checkedFast (by decide +kernel)
private theorem t423128_423129 : SumOk 7744313 129127 2782 193 192 112604 := Fast.checkedFast (by decide +kernel)
private theorem t423129_423130 : SumOk 7744313 129127 2782 385 192 73358 := Fast.checkedFast (by decide +kernel)
private theorem t423128_423130 : SumOk 7744313 129127 2782 193 384 185962 := join (v:=7744313) (i:=129127) (s:=2782) (a:=193) (n:=192) (m:=192) (z:=112604) (w:=73358) t423128_423129 t423129_423130
private theorem t423127_423130 : SumOk 7744313 129127 2782 1 576 79454 := join (v:=7744313) (i:=129127) (s:=2782) (a:=1) (n:=192) (m:=384) (z:=(-106508)) (w:=185962) t423127_423128 t423128_423130
private theorem t423130_423131 : SumOk 7744313 129127 2782 577 192 (-78029) := Fast.checkedFast (by decide +kernel)
private theorem t423131_423132 : SumOk 7744313 129127 2782 769 192 36417 := Fast.checkedFast (by decide +kernel)
private theorem t423130_423132 : SumOk 7744313 129127 2782 577 384 (-41612) := join (v:=7744313) (i:=129127) (s:=2782) (a:=577) (n:=192) (m:=192) (z:=(-78029)) (w:=36417) t423130_423131 t423131_423132
private theorem t423132_423133 : SumOk 7744313 129127 2782 961 192 (-51941) := Fast.checkedFast (by decide +kernel)
private theorem t423133_423134 : SumOk 7744313 129127 2782 1153 192 22943 := Fast.checkedFast (by decide +kernel)
private theorem t423132_423134 : SumOk 7744313 129127 2782 961 384 (-28998) := join (v:=7744313) (i:=129127) (s:=2782) (a:=961) (n:=192) (m:=192) (z:=(-51941)) (w:=22943) t423132_423133 t423133_423134
private theorem t423130_423134 : SumOk 7744313 129127 2782 577 768 (-70610) := join (v:=7744313) (i:=129127) (s:=2782) (a:=577) (n:=384) (m:=384) (z:=(-41612)) (w:=(-28998)) t423130_423132 t423132_423134
private theorem t423127_423134 : SumOk 7744313 129127 2782 1 1344 8844 := join (v:=7744313) (i:=129127) (s:=2782) (a:=1) (n:=576) (m:=768) (z:=79454) (w:=(-70610)) t423127_423130 t423130_423134
private theorem t423134_423135 : SumOk 7744313 129127 2782 1345 192 (-1001) := Fast.checkedFast (by decide +kernel)
private theorem t423135_423136 : SumOk 7744313 129127 2782 1537 192 (-13593) := Fast.checkedFast (by decide +kernel)
private theorem t423134_423136 : SumOk 7744313 129127 2782 1345 384 (-14594) := join (v:=7744313) (i:=129127) (s:=2782) (a:=1345) (n:=192) (m:=192) (z:=(-1001)) (w:=(-13593)) t423134_423135 t423135_423136
private theorem t423136_423137 : SumOk 7744313 129127 2782 1729 192 2211 := Fast.checkedFast (by decide +kernel)
private theorem t423137_423138 : SumOk 7744313 129127 2782 1921 192 5380 := Fast.checkedFast (by decide +kernel)
private theorem t423136_423138 : SumOk 7744313 129127 2782 1729 384 7591 := join (v:=7744313) (i:=129127) (s:=2782) (a:=1729) (n:=192) (m:=192) (z:=2211) (w:=5380) t423136_423137 t423137_423138
private theorem t423134_423138 : SumOk 7744313 129127 2782 1345 768 (-7003) := join (v:=7744313) (i:=129127) (s:=2782) (a:=1345) (n:=384) (m:=384) (z:=(-14594)) (w:=7591) t423134_423136 t423136_423138
private theorem t423138_423139 : SumOk 7744313 129127 2782 2113 192 636 := Fast.checkedFast (by decide +kernel)
private theorem t423139_423140 : SumOk 7744313 129127 2782 2305 192 980 := Fast.checkedFast (by decide +kernel)
private theorem t423138_423140 : SumOk 7744313 129127 2782 2113 384 1616 := join (v:=7744313) (i:=129127) (s:=2782) (a:=2113) (n:=192) (m:=192) (z:=636) (w:=980) t423138_423139 t423139_423140
private theorem t423140_423141 : SumOk 7744313 129127 2782 2497 192 (-208) := Fast.checkedFast (by decide +kernel)
private theorem t423141_423142 : SumOk 7744313 129127 2782 2689 94 (-3248) := Fast.checkedFast (by decide +kernel)
private theorem t423140_423142 : SumOk 7744313 129127 2782 2497 286 (-3456) := join (v:=7744313) (i:=129127) (s:=2782) (a:=2497) (n:=192) (m:=94) (z:=(-208)) (w:=(-3248)) t423140_423141 t423141_423142
private theorem t423138_423142 : SumOk 7744313 129127 2782 2113 670 (-1840) := join (v:=7744313) (i:=129127) (s:=2782) (a:=2113) (n:=384) (m:=286) (z:=1616) (w:=(-3456)) t423138_423140 t423140_423142
private theorem t423134_423142 : SumOk 7744313 129127 2782 1345 1438 (-8843) := join (v:=7744313) (i:=129127) (s:=2782) (a:=1345) (n:=768) (m:=670) (z:=(-7003)) (w:=(-1840)) t423134_423138 t423138_423142
private theorem t423127_423142 : SumOk 7744313 129127 2782 1 2782 1 := join (v:=7744313) (i:=129127) (s:=2782) (a:=1) (n:=1344) (m:=1438) (z:=8844) (w:=(-8843)) t423127_423134 t423134_423142
public theorem p23 : SumOk 7744313 129127 2782 1 2782 1 := t423127_423142
private theorem t423142_423143 : SumOk 7741795 129169 2782 1 192 (-106462) := Fast.checkedFast (by decide +kernel)
private theorem t423143_423144 : SumOk 7741795 129169 2782 193 192 112561 := Fast.checkedFast (by decide +kernel)
private theorem t423144_423145 : SumOk 7741795 129169 2782 385 192 73337 := Fast.checkedFast (by decide +kernel)
private theorem t423143_423145 : SumOk 7741795 129169 2782 193 384 185898 := join (v:=7741795) (i:=129169) (s:=2782) (a:=193) (n:=192) (m:=192) (z:=112561) (w:=73337) t423143_423144 t423144_423145
private theorem t423142_423145 : SumOk 7741795 129169 2782 1 576 79436 := join (v:=7741795) (i:=129169) (s:=2782) (a:=1) (n:=192) (m:=384) (z:=(-106462)) (w:=185898) t423142_423143 t423143_423145
private theorem t423145_423146 : SumOk 7741795 129169 2782 577 192 (-78022) := Fast.checkedFast (by decide +kernel)
private theorem t423146_423147 : SumOk 7741795 129169 2782 769 192 36400 := Fast.checkedFast (by decide +kernel)
private theorem t423145_423147 : SumOk 7741795 129169 2782 577 384 (-41622) := join (v:=7741795) (i:=129169) (s:=2782) (a:=577) (n:=192) (m:=192) (z:=(-78022)) (w:=36400) t423145_423146 t423146_423147
private theorem t423147_423148 : SumOk 7741795 129169 2782 961 192 (-51924) := Fast.checkedFast (by decide +kernel)
private theorem t423148_423149 : SumOk 7741795 129169 2782 1153 192 22942 := Fast.checkedFast (by decide +kernel)
private theorem t423147_423149 : SumOk 7741795 129169 2782 961 384 (-28982) := join (v:=7741795) (i:=129169) (s:=2782) (a:=961) (n:=192) (m:=192) (z:=(-51924)) (w:=22942) t423147_423148 t423148_423149
private theorem t423145_423149 : SumOk 7741795 129169 2782 577 768 (-70604) := join (v:=7741795) (i:=129169) (s:=2782) (a:=577) (n:=384) (m:=384) (z:=(-41622)) (w:=(-28982)) t423145_423147 t423147_423149
private theorem t423142_423149 : SumOk 7741795 129169 2782 1 1344 8832 := join (v:=7741795) (i:=129169) (s:=2782) (a:=1) (n:=576) (m:=768) (z:=79436) (w:=(-70604)) t423142_423145 t423145_423149
private theorem t423149_423150 : SumOk 7741795 129169 2782 1345 192 (-997) := Fast.checkedFast (by decide +kernel)
private theorem t423150_423151 : SumOk 7741795 129169 2782 1537 192 (-13584) := Fast.checkedFast (by decide +kernel)
private theorem t423149_423151 : SumOk 7741795 129169 2782 1345 384 (-14581) := join (v:=7741795) (i:=129169) (s:=2782) (a:=1345) (n:=192) (m:=192) (z:=(-997)) (w:=(-13584)) t423149_423150 t423150_423151
private theorem t423151_423152 : SumOk 7741795 129169 2782 1729 192 2190 := Fast.checkedFast (by decide +kernel)
private theorem t423152_423153 : SumOk 7741795 129169 2782 1921 192 5374 := Fast.checkedFast (by decide +kernel)
private theorem t423151_423153 : SumOk 7741795 129169 2782 1729 384 7564 := join (v:=7741795) (i:=129169) (s:=2782) (a:=1729) (n:=192) (m:=192) (z:=2190) (w:=5374) t423151_423152 t423152_423153
private theorem t423149_423153 : SumOk 7741795 129169 2782 1345 768 (-7017) := join (v:=7741795) (i:=129169) (s:=2782) (a:=1345) (n:=384) (m:=384) (z:=(-14581)) (w:=7564) t423149_423151 t423151_423153
private theorem t423153_423154 : SumOk 7741795 129169 2782 2113 192 665 := Fast.checkedFast (by decide +kernel)
private theorem t423154_423155 : SumOk 7741795 129169 2782 2305 192 973 := Fast.checkedFast (by decide +kernel)
private theorem t423153_423155 : SumOk 7741795 129169 2782 2113 384 1638 := join (v:=7741795) (i:=129169) (s:=2782) (a:=2113) (n:=192) (m:=192) (z:=665) (w:=973) t423153_423154 t423154_423155
private theorem t423155_423156 : SumOk 7741795 129169 2782 2497 192 (-225) := Fast.checkedFast (by decide +kernel)
private theorem t423156_423157 : SumOk 7741795 129169 2782 2689 94 (-3227) := Fast.checkedFast (by decide +kernel)
private theorem t423155_423157 : SumOk 7741795 129169 2782 2497 286 (-3452) := join (v:=7741795) (i:=129169) (s:=2782) (a:=2497) (n:=192) (m:=94) (z:=(-225)) (w:=(-3227)) t423155_423156 t423156_423157
private theorem t423153_423157 : SumOk 7741795 129169 2782 2113 670 (-1814) := join (v:=7741795) (i:=129169) (s:=2782) (a:=2113) (n:=384) (m:=286) (z:=1638) (w:=(-3452)) t423153_423155 t423155_423157
private theorem t423149_423157 : SumOk 7741795 129169 2782 1345 1438 (-8831) := join (v:=7741795) (i:=129169) (s:=2782) (a:=1345) (n:=768) (m:=670) (z:=(-7017)) (w:=(-1814)) t423149_423153 t423153_423157
private theorem t423142_423157 : SumOk 7741795 129169 2782 1 2782 1 := join (v:=7741795) (i:=129169) (s:=2782) (a:=1) (n:=1344) (m:=1438) (z:=8832) (w:=(-8831)) t423142_423149 t423149_423157
public theorem p24 : SumOk 7741795 129169 2782 1 2782 1 := t423142_423157
private theorem t423157_423158 : SumOk 7740716 129187 2782 1 192 (-106456) := Fast.checkedFast (by decide +kernel)
private theorem t423158_423159 : SumOk 7740716 129187 2782 193 192 112527 := Fast.checkedFast (by decide +kernel)
private theorem t423157_423159 : SumOk 7740716 129187 2782 1 384 6071 := join (v:=7740716) (i:=129187) (s:=2782) (a:=1) (n:=192) (m:=192) (z:=(-106456)) (w:=112527) t423157_423158 t423158_423159
private theorem t423159_423160 : SumOk 7740716 129187 2782 385 192 73346 := Fast.checkedFast (by decide +kernel)
private theorem t423160_423161 : SumOk 7740716 129187 2782 577 192 (-78004) := Fast.checkedFast (by decide +kernel)
private theorem t423161_423162 : SumOk 7740716 129187 2782 769 192 36399 := Fast.checkedFast (by decide +kernel)
private theorem t423160_423162 : SumOk 7740716 129187 2782 577 384 (-41605) := join (v:=7740716) (i:=129187) (s:=2782) (a:=577) (n:=192) (m:=192) (z:=(-78004)) (w:=36399) t423160_423161 t423161_423162
private theorem t423159_423162 : SumOk 7740716 129187 2782 385 576 31741 := join (v:=7740716) (i:=129187) (s:=2782) (a:=385) (n:=192) (m:=384) (z:=73346) (w:=(-41605)) t423159_423160 t423160_423162
private theorem t423157_423162 : SumOk 7740716 129187 2782 1 960 37812 := join (v:=7740716) (i:=129187) (s:=2782) (a:=1) (n:=384) (m:=576) (z:=6071) (w:=31741) t423157_423159 t423159_423162
private theorem t423162_423163 : SumOk 7740716 129187 2782 961 192 (-51915) := Fast.checkedFast (by decide +kernel)
private theorem t423163_423164 : SumOk 7740716 129187 2782 1153 192 22938 := Fast.checkedFast (by decide +kernel)
private theorem t423164_423165 : SumOk 7740716 129187 2782 1345 192 (-994) := Fast.checkedFast (by decide +kernel)
private theorem t423163_423165 : SumOk 7740716 129187 2782 1153 384 21944 := join (v:=7740716) (i:=129187) (s:=2782) (a:=1153) (n:=192) (m:=192) (z:=22938) (w:=(-994)) t423163_423164 t423164_423165
private theorem t423162_423165 : SumOk 7740716 129187 2782 961 576 (-29971) := join (v:=7740716) (i:=129187) (s:=2782) (a:=961) (n:=192) (m:=384) (z:=(-51915)) (w:=21944) t423162_423163 t423163_423165
private theorem t423165_423166 : SumOk 7740716 129187 2782 1537 192 (-13566) := Fast.checkedFast (by decide +kernel)
private theorem t423166_423167 : SumOk 7740716 129187 2782 1729 192 2193 := Fast.checkedFast (by decide +kernel)
private theorem t423167_423168 : SumOk 7740716 129187 2782 1921 192 5378 := Fast.checkedFast (by decide +kernel)
private theorem t423166_423168 : SumOk 7740716 129187 2782 1729 384 7571 := join (v:=7740716) (i:=129187) (s:=2782) (a:=1729) (n:=192) (m:=192) (z:=2193) (w:=5378) t423166_423167 t423167_423168
private theorem t423165_423168 : SumOk 7740716 129187 2782 1537 576 (-5995) := join (v:=7740716) (i:=129187) (s:=2782) (a:=1537) (n:=192) (m:=384) (z:=(-13566)) (w:=7571) t423165_423166 t423166_423168
private theorem t423162_423168 : SumOk 7740716 129187 2782 961 1152 (-35966) := join (v:=7740716) (i:=129187) (s:=2782) (a:=961) (n:=576) (m:=576) (z:=(-29971)) (w:=(-5995)) t423162_423165 t423165_423168
private theorem t423157_423168 : SumOk 7740716 129187 2782 1 2112 1846 := join (v:=7740716) (i:=129187) (s:=2782) (a:=1) (n:=960) (m:=1152) (z:=37812) (w:=(-35966)) t423157_423162 t423162_423168
public theorem p25 : SumOk 7740716 129187 2782 1 2112 1846 := t423157_423168
end ButheNumeric.SparseBlock1101
