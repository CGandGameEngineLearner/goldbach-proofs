module
public import FastNumeric
namespace ButheNumeric.SparseBlock1096
private theorem t420864_420865 : SumOk 7843937 127487 2800 385 192 74542 := Fast.checkedFast (by decide +kernel)
private theorem t420865_420866 : SumOk 7843937 127487 2800 577 192 (-78987) := Fast.checkedFast (by decide +kernel)
private theorem t420866_420867 : SumOk 7843937 127487 2800 769 192 36625 := Fast.checkedFast (by decide +kernel)
private theorem t420865_420867 : SumOk 7843937 127487 2800 577 384 (-42362) := join (v:=7843937) (i:=127487) (s:=2800) (a:=577) (n:=192) (m:=192) (z:=(-78987)) (w:=36625) t420865_420866 t420866_420867
private theorem t420864_420867 : SumOk 7843937 127487 2800 385 576 32180 := join (v:=7843937) (i:=127487) (s:=2800) (a:=385) (n:=192) (m:=384) (z:=74542) (w:=(-42362)) t420864_420865 t420865_420867
private theorem t420867_420868 : SumOk 7843937 127487 2800 961 192 (-52376) := Fast.checkedFast (by decide +kernel)
private theorem t420868_420869 : SumOk 7843937 127487 2800 1153 192 23028 := Fast.checkedFast (by decide +kernel)
private theorem t420869_420870 : SumOk 7843937 127487 2800 1345 192 (-870) := Fast.checkedFast (by decide +kernel)
private theorem t420868_420870 : SumOk 7843937 127487 2800 1153 384 22158 := join (v:=7843937) (i:=127487) (s:=2800) (a:=1153) (n:=192) (m:=192) (z:=23028) (w:=(-870)) t420868_420869 t420869_420870
private theorem t420867_420870 : SumOk 7843937 127487 2800 961 576 (-30218) := join (v:=7843937) (i:=127487) (s:=2800) (a:=961) (n:=192) (m:=384) (z:=(-52376)) (w:=22158) t420867_420868 t420868_420870
private theorem t420864_420870 : SumOk 7843937 127487 2800 385 1152 1962 := join (v:=7843937) (i:=127487) (s:=2800) (a:=385) (n:=576) (m:=576) (z:=32180) (w:=(-30218)) t420864_420867 t420867_420870
private theorem t420870_420871 : SumOk 7843937 127487 2800 1537 192 (-13819) := Fast.checkedFast (by decide +kernel)
private theorem t420871_420872 : SumOk 7843937 127487 2800 1729 192 2498 := Fast.checkedFast (by decide +kernel)
private theorem t420872_420873 : SumOk 7843937 127487 2800 1921 192 5401 := Fast.checkedFast (by decide +kernel)
private theorem t420871_420873 : SumOk 7843937 127487 2800 1729 384 7899 := join (v:=7843937) (i:=127487) (s:=2800) (a:=1729) (n:=192) (m:=192) (z:=2498) (w:=5401) t420871_420872 t420872_420873
private theorem t420870_420873 : SumOk 7843937 127487 2800 1537 576 (-5920) := join (v:=7843937) (i:=127487) (s:=2800) (a:=1537) (n:=192) (m:=384) (z:=(-13819)) (w:=7899) t420870_420871 t420871_420873
private theorem t420873_420874 : SumOk 7843937 127487 2800 2113 192 9 := Fast.checkedFast (by decide +kernel)
private theorem t420874_420875 : SumOk 7843937 127487 2800 2305 192 1218 := Fast.checkedFast (by decide +kernel)
private theorem t420873_420875 : SumOk 7843937 127487 2800 2113 384 1227 := join (v:=7843937) (i:=127487) (s:=2800) (a:=2113) (n:=192) (m:=192) (z:=9) (w:=1218) t420873_420874 t420874_420875
private theorem t420875_420876 : SumOk 7843937 127487 2800 2497 192 631 := Fast.checkedFast (by decide +kernel)
private theorem t420876_420877 : SumOk 7843937 127487 2800 2689 112 (-3935) := Fast.checkedFast (by decide +kernel)
private theorem t420875_420877 : SumOk 7843937 127487 2800 2497 304 (-3304) := join (v:=7843937) (i:=127487) (s:=2800) (a:=2497) (n:=192) (m:=112) (z:=631) (w:=(-3935)) t420875_420876 t420876_420877
private theorem t420873_420877 : SumOk 7843937 127487 2800 2113 688 (-2077) := join (v:=7843937) (i:=127487) (s:=2800) (a:=2113) (n:=384) (m:=304) (z:=1227) (w:=(-3304)) t420873_420875 t420875_420877
private theorem t420870_420877 : SumOk 7843937 127487 2800 1537 1264 (-7997) := join (v:=7843937) (i:=127487) (s:=2800) (a:=1537) (n:=576) (m:=688) (z:=(-5920)) (w:=(-2077)) t420870_420873 t420873_420877
private theorem t420864_420877 : SumOk 7843937 127487 2800 385 2416 (-6035) := join (v:=7843937) (i:=127487) (s:=2800) (a:=385) (n:=1152) (m:=1264) (z:=1962) (w:=(-7997)) t420864_420870 t420870_420877
public theorem p0 : SumOk 7843937 127487 2800 385 2416 (-6035) := t420864_420877
private theorem t420877_420878 : SumOk 7843567 127493 2800 1 192 (-107995) := Fast.checkedFast (by decide +kernel)
private theorem t420878_420879 : SumOk 7843567 127493 2800 193 192 114032 := Fast.checkedFast (by decide +kernel)
private theorem t420879_420880 : SumOk 7843567 127493 2800 385 192 74532 := Fast.checkedFast (by decide +kernel)
private theorem t420878_420880 : SumOk 7843567 127493 2800 193 384 188564 := join (v:=7843567) (i:=127493) (s:=2800) (a:=193) (n:=192) (m:=192) (z:=114032) (w:=74532) t420878_420879 t420879_420880
private theorem t420877_420880 : SumOk 7843567 127493 2800 1 576 80569 := join (v:=7843567) (i:=127493) (s:=2800) (a:=1) (n:=192) (m:=384) (z:=(-107995)) (w:=188564) t420877_420878 t420878_420880
private theorem t420880_420881 : SumOk 7843567 127493 2800 577 192 (-78985) := Fast.checkedFast (by decide +kernel)
private theorem t420881_420882 : SumOk 7843567 127493 2800 769 192 36625 := Fast.checkedFast (by decide +kernel)
private theorem t420880_420882 : SumOk 7843567 127493 2800 577 384 (-42360) := join (v:=7843567) (i:=127493) (s:=2800) (a:=577) (n:=192) (m:=192) (z:=(-78985)) (w:=36625) t420880_420881 t420881_420882
private theorem t420882_420883 : SumOk 7843567 127493 2800 961 192 (-52364) := Fast.checkedFast (by decide +kernel)
private theorem t420883_420884 : SumOk 7843567 127493 2800 1153 192 23034 := Fast.checkedFast (by decide +kernel)
private theorem t420882_420884 : SumOk 7843567 127493 2800 961 384 (-29330) := join (v:=7843567) (i:=127493) (s:=2800) (a:=961) (n:=192) (m:=192) (z:=(-52364)) (w:=23034) t420882_420883 t420883_420884
private theorem t420880_420884 : SumOk 7843567 127493 2800 577 768 (-71690) := join (v:=7843567) (i:=127493) (s:=2800) (a:=577) (n:=384) (m:=384) (z:=(-42360)) (w:=(-29330)) t420880_420882 t420882_420884
private theorem t420877_420884 : SumOk 7843567 127493 2800 1 1344 8879 := join (v:=7843567) (i:=127493) (s:=2800) (a:=1) (n:=576) (m:=768) (z:=80569) (w:=(-71690)) t420877_420880 t420880_420884
private theorem t420884_420885 : SumOk 7843567 127493 2800 1345 192 (-861) := Fast.checkedFast (by decide +kernel)
private theorem t420885_420886 : SumOk 7843567 127493 2800 1537 192 (-13832) := Fast.checkedFast (by decide +kernel)
private theorem t420884_420886 : SumOk 7843567 127493 2800 1345 384 (-14693) := join (v:=7843567) (i:=127493) (s:=2800) (a:=1345) (n:=192) (m:=192) (z:=(-861)) (w:=(-13832)) t420884_420885 t420885_420886
private theorem t420886_420887 : SumOk 7843567 127493 2800 1729 192 2497 := Fast.checkedFast (by decide +kernel)
private theorem t420887_420888 : SumOk 7843567 127493 2800 1921 192 5394 := Fast.checkedFast (by decide +kernel)
private theorem t420886_420888 : SumOk 7843567 127493 2800 1729 384 7891 := join (v:=7843567) (i:=127493) (s:=2800) (a:=1729) (n:=192) (m:=192) (z:=2497) (w:=5394) t420886_420887 t420887_420888
private theorem t420884_420888 : SumOk 7843567 127493 2800 1345 768 (-6802) := join (v:=7843567) (i:=127493) (s:=2800) (a:=1345) (n:=384) (m:=384) (z:=(-14693)) (w:=7891) t420884_420886 t420886_420888
private theorem t420888_420889 : SumOk 7843567 127493 2800 2113 192 13 := Fast.checkedFast (by decide +kernel)
private theorem t420889_420890 : SumOk 7843567 127493 2800 2305 192 1217 := Fast.checkedFast (by decide +kernel)
private theorem t420888_420890 : SumOk 7843567 127493 2800 2113 384 1230 := join (v:=7843567) (i:=127493) (s:=2800) (a:=2113) (n:=192) (m:=192) (z:=13) (w:=1217) t420888_420889 t420889_420890
private theorem t420890_420891 : SumOk 7843567 127493 2800 2497 192 631 := Fast.checkedFast (by decide +kernel)
private theorem t420891_420892 : SumOk 7843567 127493 2800 2689 112 (-3937) := Fast.checkedFast (by decide +kernel)
private theorem t420890_420892 : SumOk 7843567 127493 2800 2497 304 (-3306) := join (v:=7843567) (i:=127493) (s:=2800) (a:=2497) (n:=192) (m:=112) (z:=631) (w:=(-3937)) t420890_420891 t420891_420892
private theorem t420888_420892 : SumOk 7843567 127493 2800 2113 688 (-2076) := join (v:=7843567) (i:=127493) (s:=2800) (a:=2113) (n:=384) (m:=304) (z:=1230) (w:=(-3306)) t420888_420890 t420890_420892
private theorem t420884_420892 : SumOk 7843567 127493 2800 1345 1456 (-8878) := join (v:=7843567) (i:=127493) (s:=2800) (a:=1345) (n:=768) (m:=688) (z:=(-6802)) (w:=(-2076)) t420884_420888 t420888_420892
private theorem t420877_420892 : SumOk 7843567 127493 2800 1 2800 1 := join (v:=7843567) (i:=127493) (s:=2800) (a:=1) (n:=1344) (m:=1456) (z:=8879) (w:=(-8878)) t420877_420884 t420884_420892
public theorem p1 : SumOk 7843567 127493 2800 1 2800 1 := t420877_420892
private theorem t420892_420893 : SumOk 7842706 127507 2800 1 192 (-108007) := Fast.checkedFast (by decide +kernel)
private theorem t420893_420894 : SumOk 7842706 127507 2800 193 192 114012 := Fast.checkedFast (by decide +kernel)
private theorem t420894_420895 : SumOk 7842706 127507 2800 385 192 74529 := Fast.checkedFast (by decide +kernel)
private theorem t420893_420895 : SumOk 7842706 127507 2800 193 384 188541 := join (v:=7842706) (i:=127507) (s:=2800) (a:=193) (n:=192) (m:=192) (z:=114012) (w:=74529) t420893_420894 t420894_420895
private theorem t420892_420895 : SumOk 7842706 127507 2800 1 576 80534 := join (v:=7842706) (i:=127507) (s:=2800) (a:=1) (n:=192) (m:=384) (z:=(-108007)) (w:=188541) t420892_420893 t420893_420895
private theorem t420895_420896 : SumOk 7842706 127507 2800 577 192 (-78969) := Fast.checkedFast (by decide +kernel)
private theorem t420896_420897 : SumOk 7842706 127507 2800 769 192 36620 := Fast.checkedFast (by decide +kernel)
private theorem t420895_420897 : SumOk 7842706 127507 2800 577 384 (-42349) := join (v:=7842706) (i:=127507) (s:=2800) (a:=577) (n:=192) (m:=192) (z:=(-78969)) (w:=36620) t420895_420896 t420896_420897
private theorem t420897_420898 : SumOk 7842706 127507 2800 961 192 (-52358) := Fast.checkedFast (by decide +kernel)
private theorem t420898_420899 : SumOk 7842706 127507 2800 1153 192 23038 := Fast.checkedFast (by decide +kernel)
private theorem t420897_420899 : SumOk 7842706 127507 2800 961 384 (-29320) := join (v:=7842706) (i:=127507) (s:=2800) (a:=961) (n:=192) (m:=192) (z:=(-52358)) (w:=23038) t420897_420898 t420898_420899
private theorem t420895_420899 : SumOk 7842706 127507 2800 577 768 (-71669) := join (v:=7842706) (i:=127507) (s:=2800) (a:=577) (n:=384) (m:=384) (z:=(-42349)) (w:=(-29320)) t420895_420897 t420897_420899
private theorem t420892_420899 : SumOk 7842706 127507 2800 1 1344 8865 := join (v:=7842706) (i:=127507) (s:=2800) (a:=1) (n:=576) (m:=768) (z:=80534) (w:=(-71669)) t420892_420895 t420895_420899
private theorem t420899_420900 : SumOk 7842706 127507 2800 1345 192 (-874) := Fast.checkedFast (by decide +kernel)
private theorem t420900_420901 : SumOk 7842706 127507 2800 1537 192 (-13821) := Fast.checkedFast (by decide +kernel)
private theorem t420899_420901 : SumOk 7842706 127507 2800 1345 384 (-14695) := join (v:=7842706) (i:=127507) (s:=2800) (a:=1345) (n:=192) (m:=192) (z:=(-874)) (w:=(-13821)) t420899_420900 t420900_420901
private theorem t420901_420902 : SumOk 7842706 127507 2800 1729 192 2481 := Fast.checkedFast (by decide +kernel)
private theorem t420902_420903 : SumOk 7842706 127507 2800 1921 192 5380 := Fast.checkedFast (by decide +kernel)
private theorem t420901_420903 : SumOk 7842706 127507 2800 1729 384 7861 := join (v:=7842706) (i:=127507) (s:=2800) (a:=1729) (n:=192) (m:=192) (z:=2481) (w:=5380) t420901_420902 t420902_420903
private theorem t420899_420903 : SumOk 7842706 127507 2800 1345 768 (-6834) := join (v:=7842706) (i:=127507) (s:=2800) (a:=1345) (n:=384) (m:=384) (z:=(-14695)) (w:=7861) t420899_420901 t420901_420903
private theorem t420903_420904 : SumOk 7842706 127507 2800 2113 192 26 := Fast.checkedFast (by decide +kernel)
private theorem t420904_420905 : SumOk 7842706 127507 2800 2305 192 1229 := Fast.checkedFast (by decide +kernel)
private theorem t420903_420905 : SumOk 7842706 127507 2800 2113 384 1255 := join (v:=7842706) (i:=127507) (s:=2800) (a:=2113) (n:=192) (m:=192) (z:=26) (w:=1229) t420903_420904 t420904_420905
private theorem t420905_420906 : SumOk 7842706 127507 2800 2497 192 631 := Fast.checkedFast (by decide +kernel)
private theorem t420906_420907 : SumOk 7842706 127507 2800 2689 112 (-3916) := Fast.checkedFast (by decide +kernel)
private theorem t420905_420907 : SumOk 7842706 127507 2800 2497 304 (-3285) := join (v:=7842706) (i:=127507) (s:=2800) (a:=2497) (n:=192) (m:=112) (z:=631) (w:=(-3916)) t420905_420906 t420906_420907
private theorem t420903_420907 : SumOk 7842706 127507 2800 2113 688 (-2030) := join (v:=7842706) (i:=127507) (s:=2800) (a:=2113) (n:=384) (m:=304) (z:=1255) (w:=(-3285)) t420903_420905 t420905_420907
private theorem t420899_420907 : SumOk 7842706 127507 2800 1345 1456 (-8864) := join (v:=7842706) (i:=127507) (s:=2800) (a:=1345) (n:=768) (m:=688) (z:=(-6834)) (w:=(-2030)) t420899_420903 t420903_420907
private theorem t420892_420907 : SumOk 7842706 127507 2800 1 2800 1 := join (v:=7842706) (i:=127507) (s:=2800) (a:=1) (n:=1344) (m:=1456) (z:=8865) (w:=(-8864)) t420892_420899 t420899_420907
public theorem p2 : SumOk 7842706 127507 2800 1 2800 1 := t420892_420907
private theorem t420907_420908 : SumOk 7841353 127529 2800 1 192 (-107948) := Fast.checkedFast (by decide +kernel)
private theorem t420908_420909 : SumOk 7841353 127529 2800 193 192 113974 := Fast.checkedFast (by decide +kernel)
private theorem t420909_420910 : SumOk 7841353 127529 2800 385 192 74531 := Fast.checkedFast (by decide +kernel)
private theorem t420908_420910 : SumOk 7841353 127529 2800 193 384 188505 := join (v:=7841353) (i:=127529) (s:=2800) (a:=193) (n:=192) (m:=192) (z:=113974) (w:=74531) t420908_420909 t420909_420910
private theorem t420907_420910 : SumOk 7841353 127529 2800 1 576 80557 := join (v:=7841353) (i:=127529) (s:=2800) (a:=1) (n:=192) (m:=384) (z:=(-107948)) (w:=188505) t420907_420908 t420908_420910
private theorem t420910_420911 : SumOk 7841353 127529 2800 577 192 (-78947) := Fast.checkedFast (by decide +kernel)
private theorem t420911_420912 : SumOk 7841353 127529 2800 769 192 36630 := Fast.checkedFast (by decide +kernel)
private theorem t420910_420912 : SumOk 7841353 127529 2800 577 384 (-42317) := join (v:=7841353) (i:=127529) (s:=2800) (a:=577) (n:=192) (m:=192) (z:=(-78947)) (w:=36630) t420910_420911 t420911_420912
private theorem t420912_420913 : SumOk 7841353 127529 2800 961 192 (-52361) := Fast.checkedFast (by decide +kernel)
private theorem t420913_420914 : SumOk 7841353 127529 2800 1153 192 23031 := Fast.checkedFast (by decide +kernel)
private theorem t420912_420914 : SumOk 7841353 127529 2800 961 384 (-29330) := join (v:=7841353) (i:=127529) (s:=2800) (a:=961) (n:=192) (m:=192) (z:=(-52361)) (w:=23031) t420912_420913 t420913_420914
private theorem t420910_420914 : SumOk 7841353 127529 2800 577 768 (-71647) := join (v:=7841353) (i:=127529) (s:=2800) (a:=577) (n:=384) (m:=384) (z:=(-42317)) (w:=(-29330)) t420910_420912 t420912_420914
private theorem t420907_420914 : SumOk 7841353 127529 2800 1 1344 8910 := join (v:=7841353) (i:=127529) (s:=2800) (a:=1) (n:=576) (m:=768) (z:=80557) (w:=(-71647)) t420907_420910 t420910_420914
private theorem t420914_420915 : SumOk 7841353 127529 2800 1345 192 (-869) := Fast.checkedFast (by decide +kernel)
private theorem t420915_420916 : SumOk 7841353 127529 2800 1537 192 (-13821) := Fast.checkedFast (by decide +kernel)
private theorem t420914_420916 : SumOk 7841353 127529 2800 1345 384 (-14690) := join (v:=7841353) (i:=127529) (s:=2800) (a:=1345) (n:=192) (m:=192) (z:=(-869)) (w:=(-13821)) t420914_420915 t420915_420916
private theorem t420916_420917 : SumOk 7841353 127529 2800 1729 192 2472 := Fast.checkedFast (by decide +kernel)
private theorem t420917_420918 : SumOk 7841353 127529 2800 1921 192 5377 := Fast.checkedFast (by decide +kernel)
private theorem t420916_420918 : SumOk 7841353 127529 2800 1729 384 7849 := join (v:=7841353) (i:=127529) (s:=2800) (a:=1729) (n:=192) (m:=192) (z:=2472) (w:=5377) t420916_420917 t420917_420918
private theorem t420914_420918 : SumOk 7841353 127529 2800 1345 768 (-6841) := join (v:=7841353) (i:=127529) (s:=2800) (a:=1345) (n:=384) (m:=384) (z:=(-14690)) (w:=7849) t420914_420916 t420916_420918
private theorem t420918_420919 : SumOk 7841353 127529 2800 2113 192 32 := Fast.checkedFast (by decide +kernel)
private theorem t420919_420920 : SumOk 7841353 127529 2800 2305 192 1204 := Fast.checkedFast (by decide +kernel)
private theorem t420918_420920 : SumOk 7841353 127529 2800 2113 384 1236 := join (v:=7841353) (i:=127529) (s:=2800) (a:=2113) (n:=192) (m:=192) (z:=32) (w:=1204) t420918_420919 t420919_420920
private theorem t420920_420921 : SumOk 7841353 127529 2800 2497 192 608 := Fast.checkedFast (by decide +kernel)
private theorem t420921_420922 : SumOk 7841353 127529 2800 2689 112 (-3912) := Fast.checkedFast (by decide +kernel)
private theorem t420920_420922 : SumOk 7841353 127529 2800 2497 304 (-3304) := join (v:=7841353) (i:=127529) (s:=2800) (a:=2497) (n:=192) (m:=112) (z:=608) (w:=(-3912)) t420920_420921 t420921_420922
private theorem t420918_420922 : SumOk 7841353 127529 2800 2113 688 (-2068) := join (v:=7841353) (i:=127529) (s:=2800) (a:=2113) (n:=384) (m:=304) (z:=1236) (w:=(-3304)) t420918_420920 t420920_420922
private theorem t420914_420922 : SumOk 7841353 127529 2800 1345 1456 (-8909) := join (v:=7841353) (i:=127529) (s:=2800) (a:=1345) (n:=768) (m:=688) (z:=(-6841)) (w:=(-2068)) t420914_420918 t420918_420922
private theorem t420907_420922 : SumOk 7841353 127529 2800 1 2800 1 := join (v:=7841353) (i:=127529) (s:=2800) (a:=1) (n:=1344) (m:=1456) (z:=8910) (w:=(-8909)) t420907_420914 t420914_420922
public theorem p3 : SumOk 7841353 127529 2800 1 2800 1 := t420907_420922
private theorem t420922_420923 : SumOk 7840615 127541 2800 1 192 (-107915) := Fast.checkedFast (by decide +kernel)
private theorem t420923_420924 : SumOk 7840615 127541 2800 193 192 113913 := Fast.checkedFast (by decide +kernel)
private theorem t420924_420925 : SumOk 7840615 127541 2800 385 192 74535 := Fast.checkedFast (by decide +kernel)
private theorem t420923_420925 : SumOk 7840615 127541 2800 193 384 188448 := join (v:=7840615) (i:=127541) (s:=2800) (a:=193) (n:=192) (m:=192) (z:=113913) (w:=74535) t420923_420924 t420924_420925
private theorem t420922_420925 : SumOk 7840615 127541 2800 1 576 80533 := join (v:=7840615) (i:=127541) (s:=2800) (a:=1) (n:=192) (m:=384) (z:=(-107915)) (w:=188448) t420922_420923 t420923_420925
private theorem t420925_420926 : SumOk 7840615 127541 2800 577 192 (-78948) := Fast.checkedFast (by decide +kernel)
private theorem t420926_420927 : SumOk 7840615 127541 2800 769 192 36624 := Fast.checkedFast (by decide +kernel)
private theorem t420925_420927 : SumOk 7840615 127541 2800 577 384 (-42324) := join (v:=7840615) (i:=127541) (s:=2800) (a:=577) (n:=192) (m:=192) (z:=(-78948)) (w:=36624) t420925_420926 t420926_420927
private theorem t420927_420928 : SumOk 7840615 127541 2800 961 192 (-52345) := Fast.checkedFast (by decide +kernel)
private theorem t420928_420929 : SumOk 7840615 127541 2800 1153 192 23013 := Fast.checkedFast (by decide +kernel)
private theorem t420927_420929 : SumOk 7840615 127541 2800 961 384 (-29332) := join (v:=7840615) (i:=127541) (s:=2800) (a:=961) (n:=192) (m:=192) (z:=(-52345)) (w:=23013) t420927_420928 t420928_420929
private theorem t420925_420929 : SumOk 7840615 127541 2800 577 768 (-71656) := join (v:=7840615) (i:=127541) (s:=2800) (a:=577) (n:=384) (m:=384) (z:=(-42324)) (w:=(-29332)) t420925_420927 t420927_420929
private theorem t420922_420929 : SumOk 7840615 127541 2800 1 1344 8877 := join (v:=7840615) (i:=127541) (s:=2800) (a:=1) (n:=576) (m:=768) (z:=80533) (w:=(-71656)) t420922_420925 t420925_420929
private theorem t420929_420930 : SumOk 7840615 127541 2800 1345 192 (-866) := Fast.checkedFast (by decide +kernel)
private theorem t420930_420931 : SumOk 7840615 127541 2800 1537 192 (-13811) := Fast.checkedFast (by decide +kernel)
private theorem t420929_420931 : SumOk 7840615 127541 2800 1345 384 (-14677) := join (v:=7840615) (i:=127541) (s:=2800) (a:=1345) (n:=192) (m:=192) (z:=(-866)) (w:=(-13811)) t420929_420930 t420930_420931
private theorem t420931_420932 : SumOk 7840615 127541 2800 1729 192 2474 := Fast.checkedFast (by decide +kernel)
private theorem t420932_420933 : SumOk 7840615 127541 2800 1921 192 5394 := Fast.checkedFast (by decide +kernel)
private theorem t420931_420933 : SumOk 7840615 127541 2800 1729 384 7868 := join (v:=7840615) (i:=127541) (s:=2800) (a:=1729) (n:=192) (m:=192) (z:=2474) (w:=5394) t420931_420932 t420932_420933
private theorem t420929_420933 : SumOk 7840615 127541 2800 1345 768 (-6809) := join (v:=7840615) (i:=127541) (s:=2800) (a:=1345) (n:=384) (m:=384) (z:=(-14677)) (w:=7868) t420929_420931 t420931_420933
private theorem t420933_420934 : SumOk 7840615 127541 2800 2113 192 35 := Fast.checkedFast (by decide +kernel)
private theorem t420934_420935 : SumOk 7840615 127541 2800 2305 192 1206 := Fast.checkedFast (by decide +kernel)
private theorem t420933_420935 : SumOk 7840615 127541 2800 2113 384 1241 := join (v:=7840615) (i:=127541) (s:=2800) (a:=2113) (n:=192) (m:=192) (z:=35) (w:=1206) t420933_420934 t420934_420935
private theorem t420935_420936 : SumOk 7840615 127541 2800 2497 192 607 := Fast.checkedFast (by decide +kernel)
private theorem t420936_420937 : SumOk 7840615 127541 2800 2689 112 (-3915) := Fast.checkedFast (by decide +kernel)
private theorem t420935_420937 : SumOk 7840615 127541 2800 2497 304 (-3308) := join (v:=7840615) (i:=127541) (s:=2800) (a:=2497) (n:=192) (m:=112) (z:=607) (w:=(-3915)) t420935_420936 t420936_420937
private theorem t420933_420937 : SumOk 7840615 127541 2800 2113 688 (-2067) := join (v:=7840615) (i:=127541) (s:=2800) (a:=2113) (n:=384) (m:=304) (z:=1241) (w:=(-3308)) t420933_420935 t420935_420937
private theorem t420929_420937 : SumOk 7840615 127541 2800 1345 1456 (-8876) := join (v:=7840615) (i:=127541) (s:=2800) (a:=1345) (n:=768) (m:=688) (z:=(-6809)) (w:=(-2067)) t420929_420933 t420933_420937
private theorem t420922_420937 : SumOk 7840615 127541 2800 1 2800 1 := join (v:=7840615) (i:=127541) (s:=2800) (a:=1) (n:=1344) (m:=1456) (z:=8877) (w:=(-8876)) t420922_420929 t420929_420937
public theorem p4 : SumOk 7840615 127541 2800 1 2800 1 := t420922_420937
private theorem t420937_420938 : SumOk 7840124 127549 2800 1 192 (-107905) := Fast.checkedFast (by decide +kernel)
private theorem t420938_420939 : SumOk 7840124 127549 2800 193 192 113900 := Fast.checkedFast (by decide +kernel)
private theorem t420939_420940 : SumOk 7840124 127549 2800 385 192 74521 := Fast.checkedFast (by decide +kernel)
private theorem t420938_420940 : SumOk 7840124 127549 2800 193 384 188421 := join (v:=7840124) (i:=127549) (s:=2800) (a:=193) (n:=192) (m:=192) (z:=113900) (w:=74521) t420938_420939 t420939_420940
private theorem t420937_420940 : SumOk 7840124 127549 2800 1 576 80516 := join (v:=7840124) (i:=127549) (s:=2800) (a:=1) (n:=192) (m:=384) (z:=(-107905)) (w:=188421) t420937_420938 t420938_420940
private theorem t420940_420941 : SumOk 7840124 127549 2800 577 192 (-78953) := Fast.checkedFast (by decide +kernel)
private theorem t420941_420942 : SumOk 7840124 127549 2800 769 192 36619 := Fast.checkedFast (by decide +kernel)
private theorem t420940_420942 : SumOk 7840124 127549 2800 577 384 (-42334) := join (v:=7840124) (i:=127549) (s:=2800) (a:=577) (n:=192) (m:=192) (z:=(-78953)) (w:=36619) t420940_420941 t420941_420942
private theorem t420942_420943 : SumOk 7840124 127549 2800 961 192 (-52335) := Fast.checkedFast (by decide +kernel)
private theorem t420943_420944 : SumOk 7840124 127549 2800 1153 192 23009 := Fast.checkedFast (by decide +kernel)
private theorem t420942_420944 : SumOk 7840124 127549 2800 961 384 (-29326) := join (v:=7840124) (i:=127549) (s:=2800) (a:=961) (n:=192) (m:=192) (z:=(-52335)) (w:=23009) t420942_420943 t420943_420944
private theorem t420940_420944 : SumOk 7840124 127549 2800 577 768 (-71660) := join (v:=7840124) (i:=127549) (s:=2800) (a:=577) (n:=384) (m:=384) (z:=(-42334)) (w:=(-29326)) t420940_420942 t420942_420944
private theorem t420937_420944 : SumOk 7840124 127549 2800 1 1344 8856 := join (v:=7840124) (i:=127549) (s:=2800) (a:=1) (n:=576) (m:=768) (z:=80516) (w:=(-71660)) t420937_420940 t420940_420944
private theorem t420944_420945 : SumOk 7840124 127549 2800 1345 192 (-874) := Fast.checkedFast (by decide +kernel)
private theorem t420945_420946 : SumOk 7840124 127549 2800 1537 192 (-13821) := Fast.checkedFast (by decide +kernel)
private theorem t420944_420946 : SumOk 7840124 127549 2800 1345 384 (-14695) := join (v:=7840124) (i:=127549) (s:=2800) (a:=1345) (n:=192) (m:=192) (z:=(-874)) (w:=(-13821)) t420944_420945 t420945_420946
private theorem t420946_420947 : SumOk 7840124 127549 2800 1729 192 2478 := Fast.checkedFast (by decide +kernel)
private theorem t420947_420948 : SumOk 7840124 127549 2800 1921 192 5396 := Fast.checkedFast (by decide +kernel)
private theorem t420946_420948 : SumOk 7840124 127549 2800 1729 384 7874 := join (v:=7840124) (i:=127549) (s:=2800) (a:=1729) (n:=192) (m:=192) (z:=2478) (w:=5396) t420946_420947 t420947_420948
private theorem t420944_420948 : SumOk 7840124 127549 2800 1345 768 (-6821) := join (v:=7840124) (i:=127549) (s:=2800) (a:=1345) (n:=384) (m:=384) (z:=(-14695)) (w:=7874) t420944_420946 t420946_420948
private theorem t420948_420949 : SumOk 7840124 127549 2800 2113 192 44 := Fast.checkedFast (by decide +kernel)
private theorem t420949_420950 : SumOk 7840124 127549 2800 2305 192 1214 := Fast.checkedFast (by decide +kernel)
private theorem t420948_420950 : SumOk 7840124 127549 2800 2113 384 1258 := join (v:=7840124) (i:=127549) (s:=2800) (a:=2113) (n:=192) (m:=192) (z:=44) (w:=1214) t420948_420949 t420949_420950
private theorem t420950_420951 : SumOk 7840124 127549 2800 2497 192 610 := Fast.checkedFast (by decide +kernel)
private theorem t420951_420952 : SumOk 7840124 127549 2800 2689 112 (-3902) := Fast.checkedFast (by decide +kernel)
private theorem t420950_420952 : SumOk 7840124 127549 2800 2497 304 (-3292) := join (v:=7840124) (i:=127549) (s:=2800) (a:=2497) (n:=192) (m:=112) (z:=610) (w:=(-3902)) t420950_420951 t420951_420952
private theorem t420948_420952 : SumOk 7840124 127549 2800 2113 688 (-2034) := join (v:=7840124) (i:=127549) (s:=2800) (a:=2113) (n:=384) (m:=304) (z:=1258) (w:=(-3292)) t420948_420950 t420950_420952
private theorem t420944_420952 : SumOk 7840124 127549 2800 1345 1456 (-8855) := join (v:=7840124) (i:=127549) (s:=2800) (a:=1345) (n:=768) (m:=688) (z:=(-6821)) (w:=(-2034)) t420944_420948 t420948_420952
private theorem t420937_420952 : SumOk 7840124 127549 2800 1 2800 1 := join (v:=7840124) (i:=127549) (s:=2800) (a:=1) (n:=1344) (m:=1456) (z:=8856) (w:=(-8855)) t420937_420944 t420944_420952
public theorem p5 : SumOk 7840124 127549 2800 1 2800 1 := t420937_420952
private theorem t420952_420953 : SumOk 7838280 127579 2799 1 192 (-107868) := Fast.checkedFast (by decide +kernel)
private theorem t420953_420954 : SumOk 7838280 127579 2799 193 192 113876 := Fast.checkedFast (by decide +kernel)
private theorem t420954_420955 : SumOk 7838280 127579 2799 385 192 74495 := Fast.checkedFast (by decide +kernel)
private theorem t420953_420955 : SumOk 7838280 127579 2799 193 384 188371 := join (v:=7838280) (i:=127579) (s:=2799) (a:=193) (n:=192) (m:=192) (z:=113876) (w:=74495) t420953_420954 t420954_420955
private theorem t420952_420955 : SumOk 7838280 127579 2799 1 576 80503 := join (v:=7838280) (i:=127579) (s:=2799) (a:=1) (n:=192) (m:=384) (z:=(-107868)) (w:=188371) t420952_420953 t420953_420955
private theorem t420955_420956 : SumOk 7838280 127579 2799 577 192 (-78947) := Fast.checkedFast (by decide +kernel)
private theorem t420956_420957 : SumOk 7838280 127579 2799 769 192 36649 := Fast.checkedFast (by decide +kernel)
private theorem t420955_420957 : SumOk 7838280 127579 2799 577 384 (-42298) := join (v:=7838280) (i:=127579) (s:=2799) (a:=577) (n:=192) (m:=192) (z:=(-78947)) (w:=36649) t420955_420956 t420956_420957
private theorem t420957_420958 : SumOk 7838280 127579 2799 961 192 (-52335) := Fast.checkedFast (by decide +kernel)
private theorem t420958_420959 : SumOk 7838280 127579 2799 1153 192 23029 := Fast.checkedFast (by decide +kernel)
private theorem t420957_420959 : SumOk 7838280 127579 2799 961 384 (-29306) := join (v:=7838280) (i:=127579) (s:=2799) (a:=961) (n:=192) (m:=192) (z:=(-52335)) (w:=23029) t420957_420958 t420958_420959
private theorem t420955_420959 : SumOk 7838280 127579 2799 577 768 (-71604) := join (v:=7838280) (i:=127579) (s:=2799) (a:=577) (n:=384) (m:=384) (z:=(-42298)) (w:=(-29306)) t420955_420957 t420957_420959
private theorem t420952_420959 : SumOk 7838280 127579 2799 1 1344 8899 := join (v:=7838280) (i:=127579) (s:=2799) (a:=1) (n:=576) (m:=768) (z:=80503) (w:=(-71604)) t420952_420955 t420955_420959
private theorem t420959_420960 : SumOk 7838280 127579 2799 1345 192 (-865) := Fast.checkedFast (by decide +kernel)
private theorem t420960_420961 : SumOk 7838280 127579 2799 1537 192 (-13819) := Fast.checkedFast (by decide +kernel)
private theorem t420959_420961 : SumOk 7838280 127579 2799 1345 384 (-14684) := join (v:=7838280) (i:=127579) (s:=2799) (a:=1345) (n:=192) (m:=192) (z:=(-865)) (w:=(-13819)) t420959_420960 t420960_420961
private theorem t420961_420962 : SumOk 7838280 127579 2799 1729 192 2465 := Fast.checkedFast (by decide +kernel)
private theorem t420962_420963 : SumOk 7838280 127579 2799 1921 192 5378 := Fast.checkedFast (by decide +kernel)
private theorem t420961_420963 : SumOk 7838280 127579 2799 1729 384 7843 := join (v:=7838280) (i:=127579) (s:=2799) (a:=1729) (n:=192) (m:=192) (z:=2465) (w:=5378) t420961_420962 t420962_420963
private theorem t420959_420963 : SumOk 7838280 127579 2799 1345 768 (-6841) := join (v:=7838280) (i:=127579) (s:=2799) (a:=1345) (n:=384) (m:=384) (z:=(-14684)) (w:=7843) t420959_420961 t420961_420963
private theorem t420963_420964 : SumOk 7838280 127579 2799 2113 192 59 := Fast.checkedFast (by decide +kernel)
private theorem t420964_420965 : SumOk 7838280 127579 2799 2305 192 1195 := Fast.checkedFast (by decide +kernel)
private theorem t420963_420965 : SumOk 7838280 127579 2799 2113 384 1254 := join (v:=7838280) (i:=127579) (s:=2799) (a:=2113) (n:=192) (m:=192) (z:=59) (w:=1195) t420963_420964 t420964_420965
private theorem t420965_420966 : SumOk 7838280 127579 2799 2497 192 590 := Fast.checkedFast (by decide +kernel)
private theorem t420966_420967 : SumOk 7838280 127579 2799 2689 111 (-3901) := Fast.checkedFast (by decide +kernel)
private theorem t420965_420967 : SumOk 7838280 127579 2799 2497 303 (-3311) := join (v:=7838280) (i:=127579) (s:=2799) (a:=2497) (n:=192) (m:=111) (z:=590) (w:=(-3901)) t420965_420966 t420966_420967
private theorem t420963_420967 : SumOk 7838280 127579 2799 2113 687 (-2057) := join (v:=7838280) (i:=127579) (s:=2799) (a:=2113) (n:=384) (m:=303) (z:=1254) (w:=(-3311)) t420963_420965 t420965_420967
private theorem t420959_420967 : SumOk 7838280 127579 2799 1345 1455 (-8898) := join (v:=7838280) (i:=127579) (s:=2799) (a:=1345) (n:=768) (m:=687) (z:=(-6841)) (w:=(-2057)) t420959_420963 t420963_420967
private theorem t420952_420967 : SumOk 7838280 127579 2799 1 2799 1 := join (v:=7838280) (i:=127579) (s:=2799) (a:=1) (n:=1344) (m:=1455) (z:=8899) (w:=(-8898)) t420952_420959 t420959_420967
public theorem p6 : SumOk 7838280 127579 2799 1 2799 1 := t420952_420967
private theorem t420967_420968 : SumOk 7838034 127583 2799 1 192 (-107859) := Fast.checkedFast (by decide +kernel)
private theorem t420968_420969 : SumOk 7838034 127583 2799 193 192 113892 := Fast.checkedFast (by decide +kernel)
private theorem t420969_420970 : SumOk 7838034 127583 2799 385 192 74486 := Fast.checkedFast (by decide +kernel)
private theorem t420968_420970 : SumOk 7838034 127583 2799 193 384 188378 := join (v:=7838034) (i:=127583) (s:=2799) (a:=193) (n:=192) (m:=192) (z:=113892) (w:=74486) t420968_420969 t420969_420970
private theorem t420967_420970 : SumOk 7838034 127583 2799 1 576 80519 := join (v:=7838034) (i:=127583) (s:=2799) (a:=1) (n:=192) (m:=384) (z:=(-107859)) (w:=188378) t420967_420968 t420968_420970
private theorem t420970_420971 : SumOk 7838034 127583 2799 577 192 (-78949) := Fast.checkedFast (by decide +kernel)
private theorem t420971_420972 : SumOk 7838034 127583 2799 769 192 36646 := Fast.checkedFast (by decide +kernel)
private theorem t420970_420972 : SumOk 7838034 127583 2799 577 384 (-42303) := join (v:=7838034) (i:=127583) (s:=2799) (a:=577) (n:=192) (m:=192) (z:=(-78949)) (w:=36646) t420970_420971 t420971_420972
private theorem t420972_420973 : SumOk 7838034 127583 2799 961 192 (-52338) := Fast.checkedFast (by decide +kernel)
private theorem t420973_420974 : SumOk 7838034 127583 2799 1153 192 23021 := Fast.checkedFast (by decide +kernel)
private theorem t420972_420974 : SumOk 7838034 127583 2799 961 384 (-29317) := join (v:=7838034) (i:=127583) (s:=2799) (a:=961) (n:=192) (m:=192) (z:=(-52338)) (w:=23021) t420972_420973 t420973_420974
private theorem t420970_420974 : SumOk 7838034 127583 2799 577 768 (-71620) := join (v:=7838034) (i:=127583) (s:=2799) (a:=577) (n:=384) (m:=384) (z:=(-42303)) (w:=(-29317)) t420970_420972 t420972_420974
private theorem t420967_420974 : SumOk 7838034 127583 2799 1 1344 8899 := join (v:=7838034) (i:=127583) (s:=2799) (a:=1) (n:=576) (m:=768) (z:=80519) (w:=(-71620)) t420967_420970 t420970_420974
private theorem t420974_420975 : SumOk 7838034 127583 2799 1345 192 (-855) := Fast.checkedFast (by decide +kernel)
private theorem t420975_420976 : SumOk 7838034 127583 2799 1537 192 (-13819) := Fast.checkedFast (by decide +kernel)
private theorem t420974_420976 : SumOk 7838034 127583 2799 1345 384 (-14674) := join (v:=7838034) (i:=127583) (s:=2799) (a:=1345) (n:=192) (m:=192) (z:=(-855)) (w:=(-13819)) t420974_420975 t420975_420976
private theorem t420976_420977 : SumOk 7838034 127583 2799 1729 192 2456 := Fast.checkedFast (by decide +kernel)
private theorem t420977_420978 : SumOk 7838034 127583 2799 1921 192 5376 := Fast.checkedFast (by decide +kernel)
private theorem t420976_420978 : SumOk 7838034 127583 2799 1729 384 7832 := join (v:=7838034) (i:=127583) (s:=2799) (a:=1729) (n:=192) (m:=192) (z:=2456) (w:=5376) t420976_420977 t420977_420978
private theorem t420974_420978 : SumOk 7838034 127583 2799 1345 768 (-6842) := join (v:=7838034) (i:=127583) (s:=2799) (a:=1345) (n:=384) (m:=384) (z:=(-14674)) (w:=7832) t420974_420976 t420976_420978
private theorem t420978_420979 : SumOk 7838034 127583 2799 2113 192 60 := Fast.checkedFast (by decide +kernel)
private theorem t420979_420980 : SumOk 7838034 127583 2799 2305 192 1197 := Fast.checkedFast (by decide +kernel)
private theorem t420978_420980 : SumOk 7838034 127583 2799 2113 384 1257 := join (v:=7838034) (i:=127583) (s:=2799) (a:=2113) (n:=192) (m:=192) (z:=60) (w:=1197) t420978_420979 t420979_420980
private theorem t420980_420981 : SumOk 7838034 127583 2799 2497 192 586 := Fast.checkedFast (by decide +kernel)
private theorem t420981_420982 : SumOk 7838034 127583 2799 2689 111 (-3899) := Fast.checkedFast (by decide +kernel)
private theorem t420980_420982 : SumOk 7838034 127583 2799 2497 303 (-3313) := join (v:=7838034) (i:=127583) (s:=2799) (a:=2497) (n:=192) (m:=111) (z:=586) (w:=(-3899)) t420980_420981 t420981_420982
private theorem t420978_420982 : SumOk 7838034 127583 2799 2113 687 (-2056) := join (v:=7838034) (i:=127583) (s:=2799) (a:=2113) (n:=384) (m:=303) (z:=1257) (w:=(-3313)) t420978_420980 t420980_420982
private theorem t420974_420982 : SumOk 7838034 127583 2799 1345 1455 (-8898) := join (v:=7838034) (i:=127583) (s:=2799) (a:=1345) (n:=768) (m:=687) (z:=(-6842)) (w:=(-2056)) t420974_420978 t420978_420982
private theorem t420967_420982 : SumOk 7838034 127583 2799 1 2799 1 := join (v:=7838034) (i:=127583) (s:=2799) (a:=1) (n:=1344) (m:=1455) (z:=8899) (w:=(-8898)) t420967_420974 t420974_420982
public theorem p7 : SumOk 7838034 127583 2799 1 2799 1 := t420967_420982
private theorem t420982_420983 : SumOk 7837543 127591 2799 1 192 (-107832) := Fast.checkedFast (by decide +kernel)
private theorem t420983_420984 : SumOk 7837543 127591 2799 193 192 113857 := Fast.checkedFast (by decide +kernel)
private theorem t420984_420985 : SumOk 7837543 127591 2799 385 192 74483 := Fast.checkedFast (by decide +kernel)
private theorem t420983_420985 : SumOk 7837543 127591 2799 193 384 188340 := join (v:=7837543) (i:=127591) (s:=2799) (a:=193) (n:=192) (m:=192) (z:=113857) (w:=74483) t420983_420984 t420984_420985
private theorem t420982_420985 : SumOk 7837543 127591 2799 1 576 80508 := join (v:=7837543) (i:=127591) (s:=2799) (a:=1) (n:=192) (m:=384) (z:=(-107832)) (w:=188340) t420982_420983 t420983_420985
private theorem t420985_420986 : SumOk 7837543 127591 2799 577 192 (-78942) := Fast.checkedFast (by decide +kernel)
private theorem t420986_420987 : SumOk 7837543 127591 2799 769 192 36641 := Fast.checkedFast (by decide +kernel)
private theorem t420985_420987 : SumOk 7837543 127591 2799 577 384 (-42301) := join (v:=7837543) (i:=127591) (s:=2799) (a:=577) (n:=192) (m:=192) (z:=(-78942)) (w:=36641) t420985_420986 t420986_420987
private theorem t420987_420988 : SumOk 7837543 127591 2799 961 192 (-52339) := Fast.checkedFast (by decide +kernel)
private theorem t420988_420989 : SumOk 7837543 127591 2799 1153 192 23022 := Fast.checkedFast (by decide +kernel)
private theorem t420987_420989 : SumOk 7837543 127591 2799 961 384 (-29317) := join (v:=7837543) (i:=127591) (s:=2799) (a:=961) (n:=192) (m:=192) (z:=(-52339)) (w:=23022) t420987_420988 t420988_420989
private theorem t420985_420989 : SumOk 7837543 127591 2799 577 768 (-71618) := join (v:=7837543) (i:=127591) (s:=2799) (a:=577) (n:=384) (m:=384) (z:=(-42301)) (w:=(-29317)) t420985_420987 t420987_420989
private theorem t420982_420989 : SumOk 7837543 127591 2799 1 1344 8890 := join (v:=7837543) (i:=127591) (s:=2799) (a:=1) (n:=576) (m:=768) (z:=80508) (w:=(-71618)) t420982_420985 t420985_420989
private theorem t420989_420990 : SumOk 7837543 127591 2799 1345 192 (-870) := Fast.checkedFast (by decide +kernel)
private theorem t420990_420991 : SumOk 7837543 127591 2799 1537 192 (-13810) := Fast.checkedFast (by decide +kernel)
private theorem t420989_420991 : SumOk 7837543 127591 2799 1345 384 (-14680) := join (v:=7837543) (i:=127591) (s:=2799) (a:=1345) (n:=192) (m:=192) (z:=(-870)) (w:=(-13810)) t420989_420990 t420990_420991
private theorem t420991_420992 : SumOk 7837543 127591 2799 1729 192 2452 := Fast.checkedFast (by decide +kernel)
private theorem t420992_420993 : SumOk 7837543 127591 2799 1921 192 5378 := Fast.checkedFast (by decide +kernel)
private theorem t420991_420993 : SumOk 7837543 127591 2799 1729 384 7830 := join (v:=7837543) (i:=127591) (s:=2799) (a:=1729) (n:=192) (m:=192) (z:=2452) (w:=5378) t420991_420992 t420992_420993
private theorem t420989_420993 : SumOk 7837543 127591 2799 1345 768 (-6850) := join (v:=7837543) (i:=127591) (s:=2799) (a:=1345) (n:=384) (m:=384) (z:=(-14680)) (w:=7830) t420989_420991 t420991_420993
private theorem t420993_420994 : SumOk 7837543 127591 2799 2113 192 63 := Fast.checkedFast (by decide +kernel)
private theorem t420994_420995 : SumOk 7837543 127591 2799 2305 192 1199 := Fast.checkedFast (by decide +kernel)
private theorem t420993_420995 : SumOk 7837543 127591 2799 2113 384 1262 := join (v:=7837543) (i:=127591) (s:=2799) (a:=2113) (n:=192) (m:=192) (z:=63) (w:=1199) t420993_420994 t420994_420995
private theorem t420995_420996 : SumOk 7837543 127591 2799 2497 192 588 := Fast.checkedFast (by decide +kernel)
private theorem t420996_420997 : SumOk 7837543 127591 2799 2689 111 (-3889) := Fast.checkedFast (by decide +kernel)
private theorem t420995_420997 : SumOk 7837543 127591 2799 2497 303 (-3301) := join (v:=7837543) (i:=127591) (s:=2799) (a:=2497) (n:=192) (m:=111) (z:=588) (w:=(-3889)) t420995_420996 t420996_420997
private theorem t420993_420997 : SumOk 7837543 127591 2799 2113 687 (-2039) := join (v:=7837543) (i:=127591) (s:=2799) (a:=2113) (n:=384) (m:=303) (z:=1262) (w:=(-3301)) t420993_420995 t420995_420997
private theorem t420989_420997 : SumOk 7837543 127591 2799 1345 1455 (-8889) := join (v:=7837543) (i:=127591) (s:=2799) (a:=1345) (n:=768) (m:=687) (z:=(-6850)) (w:=(-2039)) t420989_420993 t420993_420997
private theorem t420982_420997 : SumOk 7837543 127591 2799 1 2799 1 := join (v:=7837543) (i:=127591) (s:=2799) (a:=1) (n:=1344) (m:=1455) (z:=8890) (w:=(-8889)) t420982_420989 t420989_420997
public theorem p8 : SumOk 7837543 127591 2799 1 2799 1 := t420982_420997
private theorem t420997_420998 : SumOk 7837174 127597 2799 1 192 (-107817) := Fast.checkedFast (by decide +kernel)
private theorem t420998_420999 : SumOk 7837174 127597 2799 193 192 113844 := Fast.checkedFast (by decide +kernel)
private theorem t420999_421000 : SumOk 7837174 127597 2799 385 192 74486 := Fast.checkedFast (by decide +kernel)
private theorem t420998_421000 : SumOk 7837174 127597 2799 193 384 188330 := join (v:=7837174) (i:=127597) (s:=2799) (a:=193) (n:=192) (m:=192) (z:=113844) (w:=74486) t420998_420999 t420999_421000
private theorem t420997_421000 : SumOk 7837174 127597 2799 1 576 80513 := join (v:=7837174) (i:=127597) (s:=2799) (a:=1) (n:=192) (m:=384) (z:=(-107817)) (w:=188330) t420997_420998 t420998_421000
private theorem t421000_421001 : SumOk 7837174 127597 2799 577 192 (-78944) := Fast.checkedFast (by decide +kernel)
private theorem t421001_421002 : SumOk 7837174 127597 2799 769 192 36633 := Fast.checkedFast (by decide +kernel)
private theorem t421000_421002 : SumOk 7837174 127597 2799 577 384 (-42311) := join (v:=7837174) (i:=127597) (s:=2799) (a:=577) (n:=192) (m:=192) (z:=(-78944)) (w:=36633) t421000_421001 t421001_421002
private theorem t421002_421003 : SumOk 7837174 127597 2799 961 192 (-52348) := Fast.checkedFast (by decide +kernel)
private theorem t421003_421004 : SumOk 7837174 127597 2799 1153 192 23026 := Fast.checkedFast (by decide +kernel)
private theorem t421002_421004 : SumOk 7837174 127597 2799 961 384 (-29322) := join (v:=7837174) (i:=127597) (s:=2799) (a:=961) (n:=192) (m:=192) (z:=(-52348)) (w:=23026) t421002_421003 t421003_421004
private theorem t421000_421004 : SumOk 7837174 127597 2799 577 768 (-71633) := join (v:=7837174) (i:=127597) (s:=2799) (a:=577) (n:=384) (m:=384) (z:=(-42311)) (w:=(-29322)) t421000_421002 t421002_421004
private theorem t420997_421004 : SumOk 7837174 127597 2799 1 1344 8880 := join (v:=7837174) (i:=127597) (s:=2799) (a:=1) (n:=576) (m:=768) (z:=80513) (w:=(-71633)) t420997_421000 t421000_421004
private theorem t421004_421005 : SumOk 7837174 127597 2799 1345 192 (-872) := Fast.checkedFast (by decide +kernel)
private theorem t421005_421006 : SumOk 7837174 127597 2799 1537 192 (-13810) := Fast.checkedFast (by decide +kernel)
private theorem t421004_421006 : SumOk 7837174 127597 2799 1345 384 (-14682) := join (v:=7837174) (i:=127597) (s:=2799) (a:=1345) (n:=192) (m:=192) (z:=(-872)) (w:=(-13810)) t421004_421005 t421005_421006
private theorem t421006_421007 : SumOk 7837174 127597 2799 1729 192 2453 := Fast.checkedFast (by decide +kernel)
private theorem t421007_421008 : SumOk 7837174 127597 2799 1921 192 5381 := Fast.checkedFast (by decide +kernel)
private theorem t421006_421008 : SumOk 7837174 127597 2799 1729 384 7834 := join (v:=7837174) (i:=127597) (s:=2799) (a:=1729) (n:=192) (m:=192) (z:=2453) (w:=5381) t421006_421007 t421007_421008
private theorem t421004_421008 : SumOk 7837174 127597 2799 1345 768 (-6848) := join (v:=7837174) (i:=127597) (s:=2799) (a:=1345) (n:=384) (m:=384) (z:=(-14682)) (w:=7834) t421004_421006 t421006_421008
private theorem t421008_421009 : SumOk 7837174 127597 2799 2113 192 57 := Fast.checkedFast (by decide +kernel)
private theorem t421009_421010 : SumOk 7837174 127597 2799 2305 192 1202 := Fast.checkedFast (by decide +kernel)
private theorem t421008_421010 : SumOk 7837174 127597 2799 2113 384 1259 := join (v:=7837174) (i:=127597) (s:=2799) (a:=2113) (n:=192) (m:=192) (z:=57) (w:=1202) t421008_421009 t421009_421010
private theorem t421010_421011 : SumOk 7837174 127597 2799 2497 192 590 := Fast.checkedFast (by decide +kernel)
private theorem t421011_421012 : SumOk 7837174 127597 2799 2689 111 (-3880) := Fast.checkedFast (by decide +kernel)
private theorem t421010_421012 : SumOk 7837174 127597 2799 2497 303 (-3290) := join (v:=7837174) (i:=127597) (s:=2799) (a:=2497) (n:=192) (m:=111) (z:=590) (w:=(-3880)) t421010_421011 t421011_421012
private theorem t421008_421012 : SumOk 7837174 127597 2799 2113 687 (-2031) := join (v:=7837174) (i:=127597) (s:=2799) (a:=2113) (n:=384) (m:=303) (z:=1259) (w:=(-3290)) t421008_421010 t421010_421012
private theorem t421004_421012 : SumOk 7837174 127597 2799 1345 1455 (-8879) := join (v:=7837174) (i:=127597) (s:=2799) (a:=1345) (n:=768) (m:=687) (z:=(-6848)) (w:=(-2031)) t421004_421008 t421008_421012
private theorem t420997_421012 : SumOk 7837174 127597 2799 1 2799 1 := join (v:=7837174) (i:=127597) (s:=2799) (a:=1) (n:=1344) (m:=1455) (z:=8880) (w:=(-8879)) t420997_421004 t421004_421012
public theorem p9 : SumOk 7837174 127597 2799 1 2799 1 := t420997_421012
private theorem t421012_421013 : SumOk 7836929 127601 2799 1 192 (-107814) := Fast.checkedFast (by decide +kernel)
private theorem t421013_421014 : SumOk 7836929 127601 2799 193 192 113843 := Fast.checkedFast (by decide +kernel)
private theorem t421014_421015 : SumOk 7836929 127601 2799 385 192 74474 := Fast.checkedFast (by decide +kernel)
private theorem t421013_421015 : SumOk 7836929 127601 2799 193 384 188317 := join (v:=7836929) (i:=127601) (s:=2799) (a:=193) (n:=192) (m:=192) (z:=113843) (w:=74474) t421013_421014 t421014_421015
private theorem t421012_421015 : SumOk 7836929 127601 2799 1 576 80503 := join (v:=7836929) (i:=127601) (s:=2799) (a:=1) (n:=192) (m:=384) (z:=(-107814)) (w:=188317) t421012_421013 t421013_421015
private theorem t421015_421016 : SumOk 7836929 127601 2799 577 192 (-78944) := Fast.checkedFast (by decide +kernel)
private theorem t421016_421017 : SumOk 7836929 127601 2799 769 192 36640 := Fast.checkedFast (by decide +kernel)
private theorem t421015_421017 : SumOk 7836929 127601 2799 577 384 (-42304) := join (v:=7836929) (i:=127601) (s:=2799) (a:=577) (n:=192) (m:=192) (z:=(-78944)) (w:=36640) t421015_421016 t421016_421017
private theorem t421017_421018 : SumOk 7836929 127601 2799 961 192 (-52349) := Fast.checkedFast (by decide +kernel)
private theorem t421018_421019 : SumOk 7836929 127601 2799 1153 192 23022 := Fast.checkedFast (by decide +kernel)
private theorem t421017_421019 : SumOk 7836929 127601 2799 961 384 (-29327) := join (v:=7836929) (i:=127601) (s:=2799) (a:=961) (n:=192) (m:=192) (z:=(-52349)) (w:=23022) t421017_421018 t421018_421019
private theorem t421015_421019 : SumOk 7836929 127601 2799 577 768 (-71631) := join (v:=7836929) (i:=127601) (s:=2799) (a:=577) (n:=384) (m:=384) (z:=(-42304)) (w:=(-29327)) t421015_421017 t421017_421019
private theorem t421012_421019 : SumOk 7836929 127601 2799 1 1344 8872 := join (v:=7836929) (i:=127601) (s:=2799) (a:=1) (n:=576) (m:=768) (z:=80503) (w:=(-71631)) t421012_421015 t421015_421019
private theorem t421019_421020 : SumOk 7836929 127601 2799 1345 192 (-862) := Fast.checkedFast (by decide +kernel)
private theorem t421020_421021 : SumOk 7836929 127601 2799 1537 192 (-13813) := Fast.checkedFast (by decide +kernel)
private theorem t421019_421021 : SumOk 7836929 127601 2799 1345 384 (-14675) := join (v:=7836929) (i:=127601) (s:=2799) (a:=1345) (n:=192) (m:=192) (z:=(-862)) (w:=(-13813)) t421019_421020 t421020_421021
private theorem t421021_421022 : SumOk 7836929 127601 2799 1729 192 2451 := Fast.checkedFast (by decide +kernel)
private theorem t421022_421023 : SumOk 7836929 127601 2799 1921 192 5389 := Fast.checkedFast (by decide +kernel)
private theorem t421021_421023 : SumOk 7836929 127601 2799 1729 384 7840 := join (v:=7836929) (i:=127601) (s:=2799) (a:=1729) (n:=192) (m:=192) (z:=2451) (w:=5389) t421021_421022 t421022_421023
private theorem t421019_421023 : SumOk 7836929 127601 2799 1345 768 (-6835) := join (v:=7836929) (i:=127601) (s:=2799) (a:=1345) (n:=384) (m:=384) (z:=(-14675)) (w:=7840) t421019_421021 t421021_421023
private theorem t421023_421024 : SumOk 7836929 127601 2799 2113 192 60 := Fast.checkedFast (by decide +kernel)
private theorem t421024_421025 : SumOk 7836929 127601 2799 2305 192 1209 := Fast.checkedFast (by decide +kernel)
private theorem t421023_421025 : SumOk 7836929 127601 2799 2113 384 1269 := join (v:=7836929) (i:=127601) (s:=2799) (a:=2113) (n:=192) (m:=192) (z:=60) (w:=1209) t421023_421024 t421024_421025
private theorem t421025_421026 : SumOk 7836929 127601 2799 2497 192 581 := Fast.checkedFast (by decide +kernel)
private theorem t421026_421027 : SumOk 7836929 127601 2799 2689 111 (-3886) := Fast.checkedFast (by decide +kernel)
private theorem t421025_421027 : SumOk 7836929 127601 2799 2497 303 (-3305) := join (v:=7836929) (i:=127601) (s:=2799) (a:=2497) (n:=192) (m:=111) (z:=581) (w:=(-3886)) t421025_421026 t421026_421027
private theorem t421023_421027 : SumOk 7836929 127601 2799 2113 687 (-2036) := join (v:=7836929) (i:=127601) (s:=2799) (a:=2113) (n:=384) (m:=303) (z:=1269) (w:=(-3305)) t421023_421025 t421025_421027
private theorem t421019_421027 : SumOk 7836929 127601 2799 1345 1455 (-8871) := join (v:=7836929) (i:=127601) (s:=2799) (a:=1345) (n:=768) (m:=687) (z:=(-6835)) (w:=(-2036)) t421019_421023 t421023_421027
private theorem t421012_421027 : SumOk 7836929 127601 2799 1 2799 1 := join (v:=7836929) (i:=127601) (s:=2799) (a:=1) (n:=1344) (m:=1455) (z:=8872) (w:=(-8871)) t421012_421019 t421019_421027
public theorem p10 : SumOk 7836929 127601 2799 1 2799 1 := t421012_421027
private theorem t421027_421028 : SumOk 7836560 127607 2799 1 192 (-107818) := Fast.checkedFast (by decide +kernel)
private theorem t421028_421029 : SumOk 7836560 127607 2799 193 192 113846 := Fast.checkedFast (by decide +kernel)
private theorem t421029_421030 : SumOk 7836560 127607 2799 385 192 74462 := Fast.checkedFast (by decide +kernel)
private theorem t421028_421030 : SumOk 7836560 127607 2799 193 384 188308 := join (v:=7836560) (i:=127607) (s:=2799) (a:=193) (n:=192) (m:=192) (z:=113846) (w:=74462) t421028_421029 t421029_421030
private theorem t421027_421030 : SumOk 7836560 127607 2799 1 576 80490 := join (v:=7836560) (i:=127607) (s:=2799) (a:=1) (n:=192) (m:=384) (z:=(-107818)) (w:=188308) t421027_421028 t421028_421030
private theorem t421030_421031 : SumOk 7836560 127607 2799 577 192 (-78950) := Fast.checkedFast (by decide +kernel)
private theorem t421031_421032 : SumOk 7836560 127607 2799 769 192 36638 := Fast.checkedFast (by decide +kernel)
private theorem t421030_421032 : SumOk 7836560 127607 2799 577 384 (-42312) := join (v:=7836560) (i:=127607) (s:=2799) (a:=577) (n:=192) (m:=192) (z:=(-78950)) (w:=36638) t421030_421031 t421031_421032
private theorem t421032_421033 : SumOk 7836560 127607 2799 961 192 (-52342) := Fast.checkedFast (by decide +kernel)
private theorem t421033_421034 : SumOk 7836560 127607 2799 1153 192 23025 := Fast.checkedFast (by decide +kernel)
private theorem t421032_421034 : SumOk 7836560 127607 2799 961 384 (-29317) := join (v:=7836560) (i:=127607) (s:=2799) (a:=961) (n:=192) (m:=192) (z:=(-52342)) (w:=23025) t421032_421033 t421033_421034
private theorem t421030_421034 : SumOk 7836560 127607 2799 577 768 (-71629) := join (v:=7836560) (i:=127607) (s:=2799) (a:=577) (n:=384) (m:=384) (z:=(-42312)) (w:=(-29317)) t421030_421032 t421032_421034
private theorem t421027_421034 : SumOk 7836560 127607 2799 1 1344 8861 := join (v:=7836560) (i:=127607) (s:=2799) (a:=1) (n:=576) (m:=768) (z:=80490) (w:=(-71629)) t421027_421030 t421030_421034
private theorem t421034_421035 : SumOk 7836560 127607 2799 1345 192 (-874) := Fast.checkedFast (by decide +kernel)
private theorem t421035_421036 : SumOk 7836560 127607 2799 1537 192 (-13805) := Fast.checkedFast (by decide +kernel)
private theorem t421034_421036 : SumOk 7836560 127607 2799 1345 384 (-14679) := join (v:=7836560) (i:=127607) (s:=2799) (a:=1345) (n:=192) (m:=192) (z:=(-874)) (w:=(-13805)) t421034_421035 t421035_421036
private theorem t421036_421037 : SumOk 7836560 127607 2799 1729 192 2461 := Fast.checkedFast (by decide +kernel)
private theorem t421037_421038 : SumOk 7836560 127607 2799 1921 192 5395 := Fast.checkedFast (by decide +kernel)
private theorem t421036_421038 : SumOk 7836560 127607 2799 1729 384 7856 := join (v:=7836560) (i:=127607) (s:=2799) (a:=1729) (n:=192) (m:=192) (z:=2461) (w:=5395) t421036_421037 t421037_421038
private theorem t421034_421038 : SumOk 7836560 127607 2799 1345 768 (-6823) := join (v:=7836560) (i:=127607) (s:=2799) (a:=1345) (n:=384) (m:=384) (z:=(-14679)) (w:=7856) t421034_421036 t421036_421038
private theorem t421038_421039 : SumOk 7836560 127607 2799 2113 192 63 := Fast.checkedFast (by decide +kernel)
private theorem t421039_421040 : SumOk 7836560 127607 2799 2305 192 1205 := Fast.checkedFast (by decide +kernel)
private theorem t421038_421040 : SumOk 7836560 127607 2799 2113 384 1268 := join (v:=7836560) (i:=127607) (s:=2799) (a:=2113) (n:=192) (m:=192) (z:=63) (w:=1205) t421038_421039 t421039_421040
private theorem t421040_421041 : SumOk 7836560 127607 2799 2497 192 577 := Fast.checkedFast (by decide +kernel)
private theorem t421041_421042 : SumOk 7836560 127607 2799 2689 111 (-3882) := Fast.checkedFast (by decide +kernel)
private theorem t421040_421042 : SumOk 7836560 127607 2799 2497 303 (-3305) := join (v:=7836560) (i:=127607) (s:=2799) (a:=2497) (n:=192) (m:=111) (z:=577) (w:=(-3882)) t421040_421041 t421041_421042
private theorem t421038_421042 : SumOk 7836560 127607 2799 2113 687 (-2037) := join (v:=7836560) (i:=127607) (s:=2799) (a:=2113) (n:=384) (m:=303) (z:=1268) (w:=(-3305)) t421038_421040 t421040_421042
private theorem t421034_421042 : SumOk 7836560 127607 2799 1345 1455 (-8860) := join (v:=7836560) (i:=127607) (s:=2799) (a:=1345) (n:=768) (m:=687) (z:=(-6823)) (w:=(-2037)) t421034_421038 t421038_421042
private theorem t421027_421042 : SumOk 7836560 127607 2799 1 2799 1 := join (v:=7836560) (i:=127607) (s:=2799) (a:=1) (n:=1344) (m:=1455) (z:=8861) (w:=(-8860)) t421027_421034 t421034_421042
public theorem p11 : SumOk 7836560 127607 2799 1 2799 1 := t421027_421042
private theorem t421042_421043 : SumOk 7836437 127609 2799 1 192 (-107817) := Fast.checkedFast (by decide +kernel)
private theorem t421043_421044 : SumOk 7836437 127609 2799 193 192 113844 := Fast.checkedFast (by decide +kernel)
private theorem t421044_421045 : SumOk 7836437 127609 2799 385 192 74456 := Fast.checkedFast (by decide +kernel)
private theorem t421043_421045 : SumOk 7836437 127609 2799 193 384 188300 := join (v:=7836437) (i:=127609) (s:=2799) (a:=193) (n:=192) (m:=192) (z:=113844) (w:=74456) t421043_421044 t421044_421045
private theorem t421042_421045 : SumOk 7836437 127609 2799 1 576 80483 := join (v:=7836437) (i:=127609) (s:=2799) (a:=1) (n:=192) (m:=384) (z:=(-107817)) (w:=188300) t421042_421043 t421043_421045
private theorem t421045_421046 : SumOk 7836437 127609 2799 577 192 (-78953) := Fast.checkedFast (by decide +kernel)
private theorem t421046_421047 : SumOk 7836437 127609 2799 769 192 36639 := Fast.checkedFast (by decide +kernel)
private theorem t421045_421047 : SumOk 7836437 127609 2799 577 384 (-42314) := join (v:=7836437) (i:=127609) (s:=2799) (a:=577) (n:=192) (m:=192) (z:=(-78953)) (w:=36639) t421045_421046 t421046_421047
private theorem t421047_421048 : SumOk 7836437 127609 2799 961 192 (-52340) := Fast.checkedFast (by decide +kernel)
private theorem t421048_421049 : SumOk 7836437 127609 2799 1153 192 23029 := Fast.checkedFast (by decide +kernel)
private theorem t421047_421049 : SumOk 7836437 127609 2799 961 384 (-29311) := join (v:=7836437) (i:=127609) (s:=2799) (a:=961) (n:=192) (m:=192) (z:=(-52340)) (w:=23029) t421047_421048 t421048_421049
private theorem t421045_421049 : SumOk 7836437 127609 2799 577 768 (-71625) := join (v:=7836437) (i:=127609) (s:=2799) (a:=577) (n:=384) (m:=384) (z:=(-42314)) (w:=(-29311)) t421045_421047 t421047_421049
private theorem t421042_421049 : SumOk 7836437 127609 2799 1 1344 8858 := join (v:=7836437) (i:=127609) (s:=2799) (a:=1) (n:=576) (m:=768) (z:=80483) (w:=(-71625)) t421042_421045 t421045_421049
private theorem t421049_421050 : SumOk 7836437 127609 2799 1345 192 (-868) := Fast.checkedFast (by decide +kernel)
private theorem t421050_421051 : SumOk 7836437 127609 2799 1537 192 (-13801) := Fast.checkedFast (by decide +kernel)
private theorem t421049_421051 : SumOk 7836437 127609 2799 1345 384 (-14669) := join (v:=7836437) (i:=127609) (s:=2799) (a:=1345) (n:=192) (m:=192) (z:=(-868)) (w:=(-13801)) t421049_421050 t421050_421051
private theorem t421051_421052 : SumOk 7836437 127609 2799 1729 192 2456 := Fast.checkedFast (by decide +kernel)
private theorem t421052_421053 : SumOk 7836437 127609 2799 1921 192 5396 := Fast.checkedFast (by decide +kernel)
private theorem t421051_421053 : SumOk 7836437 127609 2799 1729 384 7852 := join (v:=7836437) (i:=127609) (s:=2799) (a:=1729) (n:=192) (m:=192) (z:=2456) (w:=5396) t421051_421052 t421052_421053
private theorem t421049_421053 : SumOk 7836437 127609 2799 1345 768 (-6817) := join (v:=7836437) (i:=127609) (s:=2799) (a:=1345) (n:=384) (m:=384) (z:=(-14669)) (w:=7852) t421049_421051 t421051_421053
private theorem t421053_421054 : SumOk 7836437 127609 2799 2113 192 65 := Fast.checkedFast (by decide +kernel)
private theorem t421054_421055 : SumOk 7836437 127609 2799 2305 192 1208 := Fast.checkedFast (by decide +kernel)
private theorem t421053_421055 : SumOk 7836437 127609 2799 2113 384 1273 := join (v:=7836437) (i:=127609) (s:=2799) (a:=2113) (n:=192) (m:=192) (z:=65) (w:=1208) t421053_421054 t421054_421055
private theorem t421055_421056 : SumOk 7836437 127609 2799 2497 192 571 := Fast.checkedFast (by decide +kernel)
private theorem t421056_421057 : SumOk 7836437 127609 2799 2689 111 (-3884) := Fast.checkedFast (by decide +kernel)
private theorem t421055_421057 : SumOk 7836437 127609 2799 2497 303 (-3313) := join (v:=7836437) (i:=127609) (s:=2799) (a:=2497) (n:=192) (m:=111) (z:=571) (w:=(-3884)) t421055_421056 t421056_421057
private theorem t421053_421057 : SumOk 7836437 127609 2799 2113 687 (-2040) := join (v:=7836437) (i:=127609) (s:=2799) (a:=2113) (n:=384) (m:=303) (z:=1273) (w:=(-3313)) t421053_421055 t421055_421057
private theorem t421049_421057 : SumOk 7836437 127609 2799 1345 1455 (-8857) := join (v:=7836437) (i:=127609) (s:=2799) (a:=1345) (n:=768) (m:=687) (z:=(-6817)) (w:=(-2040)) t421049_421053 t421053_421057
private theorem t421042_421057 : SumOk 7836437 127609 2799 1 2799 1 := join (v:=7836437) (i:=127609) (s:=2799) (a:=1) (n:=1344) (m:=1455) (z:=8858) (w:=(-8857)) t421042_421049 t421049_421057
public theorem p12 : SumOk 7836437 127609 2799 1 2799 1 := t421042_421057
private theorem t421057_421058 : SumOk 7834718 127637 2799 1 192 (-107743) := Fast.checkedFast (by decide +kernel)
private theorem t421058_421059 : SumOk 7834718 127637 2799 193 192 113800 := Fast.checkedFast (by decide +kernel)
private theorem t421059_421060 : SumOk 7834718 127637 2799 385 192 74426 := Fast.checkedFast (by decide +kernel)
private theorem t421058_421060 : SumOk 7834718 127637 2799 193 384 188226 := join (v:=7834718) (i:=127637) (s:=2799) (a:=193) (n:=192) (m:=192) (z:=113800) (w:=74426) t421058_421059 t421059_421060
private theorem t421057_421060 : SumOk 7834718 127637 2799 1 576 80483 := join (v:=7834718) (i:=127637) (s:=2799) (a:=1) (n:=192) (m:=384) (z:=(-107743)) (w:=188226) t421057_421058 t421058_421060
private theorem t421060_421061 : SumOk 7834718 127637 2799 577 192 (-78920) := Fast.checkedFast (by decide +kernel)
private theorem t421061_421062 : SumOk 7834718 127637 2799 769 192 36620 := Fast.checkedFast (by decide +kernel)
private theorem t421060_421062 : SumOk 7834718 127637 2799 577 384 (-42300) := join (v:=7834718) (i:=127637) (s:=2799) (a:=577) (n:=192) (m:=192) (z:=(-78920)) (w:=36620) t421060_421061 t421061_421062
private theorem t421062_421063 : SumOk 7834718 127637 2799 961 192 (-52331) := Fast.checkedFast (by decide +kernel)
private theorem t421063_421064 : SumOk 7834718 127637 2799 1153 192 23020 := Fast.checkedFast (by decide +kernel)
private theorem t421062_421064 : SumOk 7834718 127637 2799 961 384 (-29311) := join (v:=7834718) (i:=127637) (s:=2799) (a:=961) (n:=192) (m:=192) (z:=(-52331)) (w:=23020) t421062_421063 t421063_421064
private theorem t421060_421064 : SumOk 7834718 127637 2799 577 768 (-71611) := join (v:=7834718) (i:=127637) (s:=2799) (a:=577) (n:=384) (m:=384) (z:=(-42300)) (w:=(-29311)) t421060_421062 t421062_421064
private theorem t421057_421064 : SumOk 7834718 127637 2799 1 1344 8872 := join (v:=7834718) (i:=127637) (s:=2799) (a:=1) (n:=576) (m:=768) (z:=80483) (w:=(-71611)) t421057_421060 t421060_421064
private theorem t421064_421065 : SumOk 7834718 127637 2799 1345 192 (-879) := Fast.checkedFast (by decide +kernel)
private theorem t421065_421066 : SumOk 7834718 127637 2799 1537 192 (-13801) := Fast.checkedFast (by decide +kernel)
private theorem t421064_421066 : SumOk 7834718 127637 2799 1345 384 (-14680) := join (v:=7834718) (i:=127637) (s:=2799) (a:=1345) (n:=192) (m:=192) (z:=(-879)) (w:=(-13801)) t421064_421065 t421065_421066
private theorem t421066_421067 : SumOk 7834718 127637 2799 1729 192 2467 := Fast.checkedFast (by decide +kernel)
private theorem t421067_421068 : SumOk 7834718 127637 2799 1921 192 5375 := Fast.checkedFast (by decide +kernel)
private theorem t421066_421068 : SumOk 7834718 127637 2799 1729 384 7842 := join (v:=7834718) (i:=127637) (s:=2799) (a:=1729) (n:=192) (m:=192) (z:=2467) (w:=5375) t421066_421067 t421067_421068
private theorem t421064_421068 : SumOk 7834718 127637 2799 1345 768 (-6838) := join (v:=7834718) (i:=127637) (s:=2799) (a:=1345) (n:=384) (m:=384) (z:=(-14680)) (w:=7842) t421064_421066 t421066_421068
private theorem t421068_421069 : SumOk 7834718 127637 2799 2113 192 87 := Fast.checkedFast (by decide +kernel)
private theorem t421069_421070 : SumOk 7834718 127637 2799 2305 192 1187 := Fast.checkedFast (by decide +kernel)
private theorem t421068_421070 : SumOk 7834718 127637 2799 2113 384 1274 := join (v:=7834718) (i:=127637) (s:=2799) (a:=2113) (n:=192) (m:=192) (z:=87) (w:=1187) t421068_421069 t421069_421070
private theorem t421070_421071 : SumOk 7834718 127637 2799 2497 192 563 := Fast.checkedFast (by decide +kernel)
private theorem t421071_421072 : SumOk 7834718 127637 2799 2689 111 (-3870) := Fast.checkedFast (by decide +kernel)
private theorem t421070_421072 : SumOk 7834718 127637 2799 2497 303 (-3307) := join (v:=7834718) (i:=127637) (s:=2799) (a:=2497) (n:=192) (m:=111) (z:=563) (w:=(-3870)) t421070_421071 t421071_421072
private theorem t421068_421072 : SumOk 7834718 127637 2799 2113 687 (-2033) := join (v:=7834718) (i:=127637) (s:=2799) (a:=2113) (n:=384) (m:=303) (z:=1274) (w:=(-3307)) t421068_421070 t421070_421072
private theorem t421064_421072 : SumOk 7834718 127637 2799 1345 1455 (-8871) := join (v:=7834718) (i:=127637) (s:=2799) (a:=1345) (n:=768) (m:=687) (z:=(-6838)) (w:=(-2033)) t421064_421068 t421068_421072
private theorem t421057_421072 : SumOk 7834718 127637 2799 1 2799 1 := join (v:=7834718) (i:=127637) (s:=2799) (a:=1) (n:=1344) (m:=1455) (z:=8872) (w:=(-8871)) t421057_421064 t421064_421072
public theorem p13 : SumOk 7834718 127637 2799 1 2799 1 := t421057_421072
private theorem t421072_421073 : SumOk 7834350 127643 2798 1 192 (-107740) := Fast.checkedFast (by decide +kernel)
private theorem t421073_421074 : SumOk 7834350 127643 2798 193 192 113819 := Fast.checkedFast (by decide +kernel)
private theorem t421074_421075 : SumOk 7834350 127643 2798 385 192 74439 := Fast.checkedFast (by decide +kernel)
private theorem t421073_421075 : SumOk 7834350 127643 2798 193 384 188258 := join (v:=7834350) (i:=127643) (s:=2798) (a:=193) (n:=192) (m:=192) (z:=113819) (w:=74439) t421073_421074 t421074_421075
private theorem t421072_421075 : SumOk 7834350 127643 2798 1 576 80518 := join (v:=7834350) (i:=127643) (s:=2798) (a:=1) (n:=192) (m:=384) (z:=(-107740)) (w:=188258) t421072_421073 t421073_421075
private theorem t421075_421076 : SumOk 7834350 127643 2798 577 192 (-78926) := Fast.checkedFast (by decide +kernel)
private theorem t421076_421077 : SumOk 7834350 127643 2798 769 192 36623 := Fast.checkedFast (by decide +kernel)
private theorem t421075_421077 : SumOk 7834350 127643 2798 577 384 (-42303) := join (v:=7834350) (i:=127643) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78926)) (w:=36623) t421075_421076 t421076_421077
private theorem t421077_421078 : SumOk 7834350 127643 2798 961 192 (-52343) := Fast.checkedFast (by decide +kernel)
private theorem t421078_421079 : SumOk 7834350 127643 2798 1153 192 23019 := Fast.checkedFast (by decide +kernel)
private theorem t421077_421079 : SumOk 7834350 127643 2798 961 384 (-29324) := join (v:=7834350) (i:=127643) (s:=2798) (a:=961) (n:=192) (m:=192) (z:=(-52343)) (w:=23019) t421077_421078 t421078_421079
private theorem t421075_421079 : SumOk 7834350 127643 2798 577 768 (-71627) := join (v:=7834350) (i:=127643) (s:=2798) (a:=577) (n:=384) (m:=384) (z:=(-42303)) (w:=(-29324)) t421075_421077 t421077_421079
private theorem t421072_421079 : SumOk 7834350 127643 2798 1 1344 8891 := join (v:=7834350) (i:=127643) (s:=2798) (a:=1) (n:=576) (m:=768) (z:=80518) (w:=(-71627)) t421072_421075 t421075_421079
private theorem t421079_421080 : SumOk 7834350 127643 2798 1345 192 (-880) := Fast.checkedFast (by decide +kernel)
private theorem t421080_421081 : SumOk 7834350 127643 2798 1537 192 (-13812) := Fast.checkedFast (by decide +kernel)
private theorem t421079_421081 : SumOk 7834350 127643 2798 1345 384 (-14692) := join (v:=7834350) (i:=127643) (s:=2798) (a:=1345) (n:=192) (m:=192) (z:=(-880)) (w:=(-13812)) t421079_421080 t421080_421081
private theorem t421081_421082 : SumOk 7834350 127643 2798 1729 192 2455 := Fast.checkedFast (by decide +kernel)
private theorem t421082_421083 : SumOk 7834350 127643 2798 1921 192 5375 := Fast.checkedFast (by decide +kernel)
private theorem t421081_421083 : SumOk 7834350 127643 2798 1729 384 7830 := join (v:=7834350) (i:=127643) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2455) (w:=5375) t421081_421082 t421082_421083
private theorem t421079_421083 : SumOk 7834350 127643 2798 1345 768 (-6862) := join (v:=7834350) (i:=127643) (s:=2798) (a:=1345) (n:=384) (m:=384) (z:=(-14692)) (w:=7830) t421079_421081 t421081_421083
private theorem t421083_421084 : SumOk 7834350 127643 2798 2113 192 81 := Fast.checkedFast (by decide +kernel)
private theorem t421084_421085 : SumOk 7834350 127643 2798 2305 192 1190 := Fast.checkedFast (by decide +kernel)
private theorem t421083_421085 : SumOk 7834350 127643 2798 2113 384 1271 := join (v:=7834350) (i:=127643) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=81) (w:=1190) t421083_421084 t421084_421085
private theorem t421085_421086 : SumOk 7834350 127643 2798 2497 192 564 := Fast.checkedFast (by decide +kernel)
private theorem t421086_421087 : SumOk 7834350 127643 2798 2689 110 (-3863) := Fast.checkedFast (by decide +kernel)
private theorem t421085_421087 : SumOk 7834350 127643 2798 2497 302 (-3299) := join (v:=7834350) (i:=127643) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=564) (w:=(-3863)) t421085_421086 t421086_421087
private theorem t421083_421087 : SumOk 7834350 127643 2798 2113 686 (-2028) := join (v:=7834350) (i:=127643) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1271) (w:=(-3299)) t421083_421085 t421085_421087
private theorem t421079_421087 : SumOk 7834350 127643 2798 1345 1454 (-8890) := join (v:=7834350) (i:=127643) (s:=2798) (a:=1345) (n:=768) (m:=686) (z:=(-6862)) (w:=(-2028)) t421079_421083 t421083_421087
private theorem t421072_421087 : SumOk 7834350 127643 2798 1 2798 1 := join (v:=7834350) (i:=127643) (s:=2798) (a:=1) (n:=1344) (m:=1454) (z:=8891) (w:=(-8890)) t421072_421079 t421079_421087
public theorem p14 : SumOk 7834350 127643 2798 1 2798 1 := t421072_421087
private theorem t421087_421088 : SumOk 7833982 127649 2798 1 192 (-107753) := Fast.checkedFast (by decide +kernel)
private theorem t421088_421089 : SumOk 7833982 127649 2798 193 192 113829 := Fast.checkedFast (by decide +kernel)
private theorem t421089_421090 : SumOk 7833982 127649 2798 385 192 74427 := Fast.checkedFast (by decide +kernel)
private theorem t421088_421090 : SumOk 7833982 127649 2798 193 384 188256 := join (v:=7833982) (i:=127649) (s:=2798) (a:=193) (n:=192) (m:=192) (z:=113829) (w:=74427) t421088_421089 t421089_421090
private theorem t421087_421090 : SumOk 7833982 127649 2798 1 576 80503 := join (v:=7833982) (i:=127649) (s:=2798) (a:=1) (n:=192) (m:=384) (z:=(-107753)) (w:=188256) t421087_421088 t421088_421090
private theorem t421090_421091 : SumOk 7833982 127649 2798 577 192 (-78910) := Fast.checkedFast (by decide +kernel)
private theorem t421091_421092 : SumOk 7833982 127649 2798 769 192 36628 := Fast.checkedFast (by decide +kernel)
private theorem t421090_421092 : SumOk 7833982 127649 2798 577 384 (-42282) := join (v:=7833982) (i:=127649) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78910)) (w:=36628) t421090_421091 t421091_421092
private theorem t421092_421093 : SumOk 7833982 127649 2798 961 192 (-52336) := Fast.checkedFast (by decide +kernel)
private theorem t421093_421094 : SumOk 7833982 127649 2798 1153 192 23010 := Fast.checkedFast (by decide +kernel)
private theorem t421092_421094 : SumOk 7833982 127649 2798 961 384 (-29326) := join (v:=7833982) (i:=127649) (s:=2798) (a:=961) (n:=192) (m:=192) (z:=(-52336)) (w:=23010) t421092_421093 t421093_421094
private theorem t421090_421094 : SumOk 7833982 127649 2798 577 768 (-71608) := join (v:=7833982) (i:=127649) (s:=2798) (a:=577) (n:=384) (m:=384) (z:=(-42282)) (w:=(-29326)) t421090_421092 t421092_421094
private theorem t421087_421094 : SumOk 7833982 127649 2798 1 1344 8895 := join (v:=7833982) (i:=127649) (s:=2798) (a:=1) (n:=576) (m:=768) (z:=80503) (w:=(-71608)) t421087_421090 t421090_421094
private theorem t421094_421095 : SumOk 7833982 127649 2798 1345 192 (-867) := Fast.checkedFast (by decide +kernel)
private theorem t421095_421096 : SumOk 7833982 127649 2798 1537 192 (-13805) := Fast.checkedFast (by decide +kernel)
private theorem t421094_421096 : SumOk 7833982 127649 2798 1345 384 (-14672) := join (v:=7833982) (i:=127649) (s:=2798) (a:=1345) (n:=192) (m:=192) (z:=(-867)) (w:=(-13805)) t421094_421095 t421095_421096
private theorem t421096_421097 : SumOk 7833982 127649 2798 1729 192 2451 := Fast.checkedFast (by decide +kernel)
private theorem t421097_421098 : SumOk 7833982 127649 2798 1921 192 5374 := Fast.checkedFast (by decide +kernel)
private theorem t421096_421098 : SumOk 7833982 127649 2798 1729 384 7825 := join (v:=7833982) (i:=127649) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2451) (w:=5374) t421096_421097 t421097_421098
private theorem t421094_421098 : SumOk 7833982 127649 2798 1345 768 (-6847) := join (v:=7833982) (i:=127649) (s:=2798) (a:=1345) (n:=384) (m:=384) (z:=(-14672)) (w:=7825) t421094_421096 t421096_421098
private theorem t421098_421099 : SumOk 7833982 127649 2798 2113 192 79 := Fast.checkedFast (by decide +kernel)
private theorem t421099_421100 : SumOk 7833982 127649 2798 2305 192 1187 := Fast.checkedFast (by decide +kernel)
private theorem t421098_421100 : SumOk 7833982 127649 2798 2113 384 1266 := join (v:=7833982) (i:=127649) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=79) (w:=1187) t421098_421099 t421099_421100
private theorem t421100_421101 : SumOk 7833982 127649 2798 2497 192 557 := Fast.checkedFast (by decide +kernel)
private theorem t421101_421102 : SumOk 7833982 127649 2798 2689 110 (-3870) := Fast.checkedFast (by decide +kernel)
private theorem t421100_421102 : SumOk 7833982 127649 2798 2497 302 (-3313) := join (v:=7833982) (i:=127649) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=557) (w:=(-3870)) t421100_421101 t421101_421102
private theorem t421098_421102 : SumOk 7833982 127649 2798 2113 686 (-2047) := join (v:=7833982) (i:=127649) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1266) (w:=(-3313)) t421098_421100 t421100_421102
private theorem t421094_421102 : SumOk 7833982 127649 2798 1345 1454 (-8894) := join (v:=7833982) (i:=127649) (s:=2798) (a:=1345) (n:=768) (m:=686) (z:=(-6847)) (w:=(-2047)) t421094_421098 t421098_421102
private theorem t421087_421102 : SumOk 7833982 127649 2798 1 2798 1 := join (v:=7833982) (i:=127649) (s:=2798) (a:=1) (n:=1344) (m:=1454) (z:=8895) (w:=(-8894)) t421087_421094 t421094_421102
public theorem p15 : SumOk 7833982 127649 2798 1 2798 1 := t421087_421102
private theorem t421102_421103 : SumOk 7833491 127657 2798 1 192 (-107736) := Fast.checkedFast (by decide +kernel)
private theorem t421103_421104 : SumOk 7833491 127657 2798 193 192 113823 := Fast.checkedFast (by decide +kernel)
private theorem t421104_421105 : SumOk 7833491 127657 2798 385 192 74397 := Fast.checkedFast (by decide +kernel)
private theorem t421103_421105 : SumOk 7833491 127657 2798 193 384 188220 := join (v:=7833491) (i:=127657) (s:=2798) (a:=193) (n:=192) (m:=192) (z:=113823) (w:=74397) t421103_421104 t421104_421105
private theorem t421102_421105 : SumOk 7833491 127657 2798 1 576 80484 := join (v:=7833491) (i:=127657) (s:=2798) (a:=1) (n:=192) (m:=384) (z:=(-107736)) (w:=188220) t421102_421103 t421103_421105
private theorem t421105_421106 : SumOk 7833491 127657 2798 577 192 (-78898) := Fast.checkedFast (by decide +kernel)
private theorem t421106_421107 : SumOk 7833491 127657 2798 769 192 36633 := Fast.checkedFast (by decide +kernel)
private theorem t421105_421107 : SumOk 7833491 127657 2798 577 384 (-42265) := join (v:=7833491) (i:=127657) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78898)) (w:=36633) t421105_421106 t421106_421107
private theorem t421107_421108 : SumOk 7833491 127657 2798 961 192 (-52329) := Fast.checkedFast (by decide +kernel)
private theorem t421108_421109 : SumOk 7833491 127657 2798 1153 192 23007 := Fast.checkedFast (by decide +kernel)
private theorem t421107_421109 : SumOk 7833491 127657 2798 961 384 (-29322) := join (v:=7833491) (i:=127657) (s:=2798) (a:=961) (n:=192) (m:=192) (z:=(-52329)) (w:=23007) t421107_421108 t421108_421109
private theorem t421105_421109 : SumOk 7833491 127657 2798 577 768 (-71587) := join (v:=7833491) (i:=127657) (s:=2798) (a:=577) (n:=384) (m:=384) (z:=(-42265)) (w:=(-29322)) t421105_421107 t421107_421109
private theorem t421102_421109 : SumOk 7833491 127657 2798 1 1344 8897 := join (v:=7833491) (i:=127657) (s:=2798) (a:=1) (n:=576) (m:=768) (z:=80484) (w:=(-71587)) t421102_421105 t421105_421109
private theorem t421109_421110 : SumOk 7833491 127657 2798 1345 192 (-862) := Fast.checkedFast (by decide +kernel)
private theorem t421110_421111 : SumOk 7833491 127657 2798 1537 192 (-13813) := Fast.checkedFast (by decide +kernel)
private theorem t421109_421111 : SumOk 7833491 127657 2798 1345 384 (-14675) := join (v:=7833491) (i:=127657) (s:=2798) (a:=1345) (n:=192) (m:=192) (z:=(-862)) (w:=(-13813)) t421109_421110 t421110_421111
private theorem t421111_421112 : SumOk 7833491 127657 2798 1729 192 2445 := Fast.checkedFast (by decide +kernel)
private theorem t421112_421113 : SumOk 7833491 127657 2798 1921 192 5376 := Fast.checkedFast (by decide +kernel)
private theorem t421111_421113 : SumOk 7833491 127657 2798 1729 384 7821 := join (v:=7833491) (i:=127657) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2445) (w:=5376) t421111_421112 t421112_421113
private theorem t421109_421113 : SumOk 7833491 127657 2798 1345 768 (-6854) := join (v:=7833491) (i:=127657) (s:=2798) (a:=1345) (n:=384) (m:=384) (z:=(-14675)) (w:=7821) t421109_421111 t421111_421113
private theorem t421113_421114 : SumOk 7833491 127657 2798 2113 192 87 := Fast.checkedFast (by decide +kernel)
private theorem t421114_421115 : SumOk 7833491 127657 2798 2305 192 1190 := Fast.checkedFast (by decide +kernel)
private theorem t421113_421115 : SumOk 7833491 127657 2798 2113 384 1277 := join (v:=7833491) (i:=127657) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=87) (w:=1190) t421113_421114 t421114_421115
private theorem t421115_421116 : SumOk 7833491 127657 2798 2497 192 548 := Fast.checkedFast (by decide +kernel)
private theorem t421116_421117 : SumOk 7833491 127657 2798 2689 110 (-3867) := Fast.checkedFast (by decide +kernel)
private theorem t421115_421117 : SumOk 7833491 127657 2798 2497 302 (-3319) := join (v:=7833491) (i:=127657) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=548) (w:=(-3867)) t421115_421116 t421116_421117
private theorem t421113_421117 : SumOk 7833491 127657 2798 2113 686 (-2042) := join (v:=7833491) (i:=127657) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1277) (w:=(-3319)) t421113_421115 t421115_421117
private theorem t421109_421117 : SumOk 7833491 127657 2798 1345 1454 (-8896) := join (v:=7833491) (i:=127657) (s:=2798) (a:=1345) (n:=768) (m:=686) (z:=(-6854)) (w:=(-2042)) t421109_421113 t421113_421117
private theorem t421102_421117 : SumOk 7833491 127657 2798 1 2798 1 := join (v:=7833491) (i:=127657) (s:=2798) (a:=1) (n:=1344) (m:=1454) (z:=8897) (w:=(-8896)) t421102_421109 t421109_421117
public theorem p16 : SumOk 7833491 127657 2798 1 2798 1 := t421102_421117
private theorem t421117_421118 : SumOk 7833123 127663 2798 1 192 (-107720) := Fast.checkedFast (by decide +kernel)
private theorem t421118_421119 : SumOk 7833123 127663 2798 193 192 113805 := Fast.checkedFast (by decide +kernel)
private theorem t421119_421120 : SumOk 7833123 127663 2798 385 192 74373 := Fast.checkedFast (by decide +kernel)
private theorem t421118_421120 : SumOk 7833123 127663 2798 193 384 188178 := join (v:=7833123) (i:=127663) (s:=2798) (a:=193) (n:=192) (m:=192) (z:=113805) (w:=74373) t421118_421119 t421119_421120
private theorem t421117_421120 : SumOk 7833123 127663 2798 1 576 80458 := join (v:=7833123) (i:=127663) (s:=2798) (a:=1) (n:=192) (m:=384) (z:=(-107720)) (w:=188178) t421117_421118 t421118_421120
private theorem t421120_421121 : SumOk 7833123 127663 2798 577 192 (-78902) := Fast.checkedFast (by decide +kernel)
private theorem t421121_421122 : SumOk 7833123 127663 2798 769 192 36626 := Fast.checkedFast (by decide +kernel)
private theorem t421120_421122 : SumOk 7833123 127663 2798 577 384 (-42276) := join (v:=7833123) (i:=127663) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78902)) (w:=36626) t421120_421121 t421121_421122
private theorem t421122_421123 : SumOk 7833123 127663 2798 961 192 (-52319) := Fast.checkedFast (by decide +kernel)
private theorem t421123_421124 : SumOk 7833123 127663 2798 1153 192 22999 := Fast.checkedFast (by decide +kernel)
private theorem t421122_421124 : SumOk 7833123 127663 2798 961 384 (-29320) := join (v:=7833123) (i:=127663) (s:=2798) (a:=961) (n:=192) (m:=192) (z:=(-52319)) (w:=22999) t421122_421123 t421123_421124
private theorem t421120_421124 : SumOk 7833123 127663 2798 577 768 (-71596) := join (v:=7833123) (i:=127663) (s:=2798) (a:=577) (n:=384) (m:=384) (z:=(-42276)) (w:=(-29320)) t421120_421122 t421122_421124
private theorem t421117_421124 : SumOk 7833123 127663 2798 1 1344 8862 := join (v:=7833123) (i:=127663) (s:=2798) (a:=1) (n:=576) (m:=768) (z:=80458) (w:=(-71596)) t421117_421120 t421120_421124
private theorem t421124_421125 : SumOk 7833123 127663 2798 1345 192 (-868) := Fast.checkedFast (by decide +kernel)
private theorem t421125_421126 : SumOk 7833123 127663 2798 1537 192 (-13802) := Fast.checkedFast (by decide +kernel)
private theorem t421124_421126 : SumOk 7833123 127663 2798 1345 384 (-14670) := join (v:=7833123) (i:=127663) (s:=2798) (a:=1345) (n:=192) (m:=192) (z:=(-868)) (w:=(-13802)) t421124_421125 t421125_421126
private theorem t421126_421127 : SumOk 7833123 127663 2798 1729 192 2440 := Fast.checkedFast (by decide +kernel)
private theorem t421127_421128 : SumOk 7833123 127663 2798 1921 192 5388 := Fast.checkedFast (by decide +kernel)
private theorem t421126_421128 : SumOk 7833123 127663 2798 1729 384 7828 := join (v:=7833123) (i:=127663) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2440) (w:=5388) t421126_421127 t421127_421128
private theorem t421124_421128 : SumOk 7833123 127663 2798 1345 768 (-6842) := join (v:=7833123) (i:=127663) (s:=2798) (a:=1345) (n:=384) (m:=384) (z:=(-14670)) (w:=7828) t421124_421126 t421126_421128
private theorem t421128_421129 : SumOk 7833123 127663 2798 2113 192 91 := Fast.checkedFast (by decide +kernel)
private theorem t421129_421130 : SumOk 7833123 127663 2798 2305 192 1200 := Fast.checkedFast (by decide +kernel)
private theorem t421128_421130 : SumOk 7833123 127663 2798 2113 384 1291 := join (v:=7833123) (i:=127663) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=91) (w:=1200) t421128_421129 t421129_421130
private theorem t421130_421131 : SumOk 7833123 127663 2798 2497 192 547 := Fast.checkedFast (by decide +kernel)
private theorem t421131_421132 : SumOk 7833123 127663 2798 2689 110 (-3857) := Fast.checkedFast (by decide +kernel)
private theorem t421130_421132 : SumOk 7833123 127663 2798 2497 302 (-3310) := join (v:=7833123) (i:=127663) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=547) (w:=(-3857)) t421130_421131 t421131_421132
private theorem t421128_421132 : SumOk 7833123 127663 2798 2113 686 (-2019) := join (v:=7833123) (i:=127663) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1291) (w:=(-3310)) t421128_421130 t421130_421132
private theorem t421124_421132 : SumOk 7833123 127663 2798 1345 1454 (-8861) := join (v:=7833123) (i:=127663) (s:=2798) (a:=1345) (n:=768) (m:=686) (z:=(-6842)) (w:=(-2019)) t421124_421128 t421128_421132
private theorem t421117_421132 : SumOk 7833123 127663 2798 1 2798 1 := join (v:=7833123) (i:=127663) (s:=2798) (a:=1) (n:=1344) (m:=1454) (z:=8862) (w:=(-8861)) t421117_421124 t421124_421132
public theorem p17 : SumOk 7833123 127663 2798 1 2798 1 := t421117_421132
private theorem t421132_421133 : SumOk 7832755 127669 2798 1 192 (-107706) := Fast.checkedFast (by decide +kernel)
private theorem t421133_421134 : SumOk 7832755 127669 2798 193 192 113780 := Fast.checkedFast (by decide +kernel)
private theorem t421134_421135 : SumOk 7832755 127669 2798 385 192 74377 := Fast.checkedFast (by decide +kernel)
private theorem t421133_421135 : SumOk 7832755 127669 2798 193 384 188157 := join (v:=7832755) (i:=127669) (s:=2798) (a:=193) (n:=192) (m:=192) (z:=113780) (w:=74377) t421133_421134 t421134_421135
private theorem t421132_421135 : SumOk 7832755 127669 2798 1 576 80451 := join (v:=7832755) (i:=127669) (s:=2798) (a:=1) (n:=192) (m:=384) (z:=(-107706)) (w:=188157) t421132_421133 t421133_421135
private theorem t421135_421136 : SumOk 7832755 127669 2798 577 192 (-78888) := Fast.checkedFast (by decide +kernel)
private theorem t421136_421137 : SumOk 7832755 127669 2798 769 192 36620 := Fast.checkedFast (by decide +kernel)
private theorem t421135_421137 : SumOk 7832755 127669 2798 577 384 (-42268) := join (v:=7832755) (i:=127669) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78888)) (w:=36620) t421135_421136 t421136_421137
private theorem t421137_421138 : SumOk 7832755 127669 2798 961 192 (-52320) := Fast.checkedFast (by decide +kernel)
private theorem t421138_421139 : SumOk 7832755 127669 2798 1153 192 23009 := Fast.checkedFast (by decide +kernel)
private theorem t421137_421139 : SumOk 7832755 127669 2798 961 384 (-29311) := join (v:=7832755) (i:=127669) (s:=2798) (a:=961) (n:=192) (m:=192) (z:=(-52320)) (w:=23009) t421137_421138 t421138_421139
private theorem t421135_421139 : SumOk 7832755 127669 2798 577 768 (-71579) := join (v:=7832755) (i:=127669) (s:=2798) (a:=577) (n:=384) (m:=384) (z:=(-42268)) (w:=(-29311)) t421135_421137 t421137_421139
private theorem t421132_421139 : SumOk 7832755 127669 2798 1 1344 8872 := join (v:=7832755) (i:=127669) (s:=2798) (a:=1) (n:=576) (m:=768) (z:=80451) (w:=(-71579)) t421132_421135 t421135_421139
private theorem t421139_421140 : SumOk 7832755 127669 2798 1345 192 (-863) := Fast.checkedFast (by decide +kernel)
private theorem t421140_421141 : SumOk 7832755 127669 2798 1537 192 (-13810) := Fast.checkedFast (by decide +kernel)
private theorem t421139_421141 : SumOk 7832755 127669 2798 1345 384 (-14673) := join (v:=7832755) (i:=127669) (s:=2798) (a:=1345) (n:=192) (m:=192) (z:=(-863)) (w:=(-13810)) t421139_421140 t421140_421141
private theorem t421141_421142 : SumOk 7832755 127669 2798 1729 192 2441 := Fast.checkedFast (by decide +kernel)
private theorem t421142_421143 : SumOk 7832755 127669 2798 1921 192 5395 := Fast.checkedFast (by decide +kernel)
private theorem t421141_421143 : SumOk 7832755 127669 2798 1729 384 7836 := join (v:=7832755) (i:=127669) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2441) (w:=5395) t421141_421142 t421142_421143
private theorem t421139_421143 : SumOk 7832755 127669 2798 1345 768 (-6837) := join (v:=7832755) (i:=127669) (s:=2798) (a:=1345) (n:=384) (m:=384) (z:=(-14673)) (w:=7836) t421139_421141 t421141_421143
private theorem t421143_421144 : SumOk 7832755 127669 2798 2113 192 86 := Fast.checkedFast (by decide +kernel)
private theorem t421144_421145 : SumOk 7832755 127669 2798 2305 192 1197 := Fast.checkedFast (by decide +kernel)
private theorem t421143_421145 : SumOk 7832755 127669 2798 2113 384 1283 := join (v:=7832755) (i:=127669) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=86) (w:=1197) t421143_421144 t421144_421145
private theorem t421145_421146 : SumOk 7832755 127669 2798 2497 192 547 := Fast.checkedFast (by decide +kernel)
private theorem t421146_421147 : SumOk 7832755 127669 2798 2689 110 (-3864) := Fast.checkedFast (by decide +kernel)
private theorem t421145_421147 : SumOk 7832755 127669 2798 2497 302 (-3317) := join (v:=7832755) (i:=127669) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=547) (w:=(-3864)) t421145_421146 t421146_421147
private theorem t421143_421147 : SumOk 7832755 127669 2798 2113 686 (-2034) := join (v:=7832755) (i:=127669) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1283) (w:=(-3317)) t421143_421145 t421145_421147
private theorem t421139_421147 : SumOk 7832755 127669 2798 1345 1454 (-8871) := join (v:=7832755) (i:=127669) (s:=2798) (a:=1345) (n:=768) (m:=686) (z:=(-6837)) (w:=(-2034)) t421139_421143 t421143_421147
private theorem t421132_421147 : SumOk 7832755 127669 2798 1 2798 1 := join (v:=7832755) (i:=127669) (s:=2798) (a:=1) (n:=1344) (m:=1454) (z:=8872) (w:=(-8871)) t421132_421139 t421139_421147
public theorem p18 : SumOk 7832755 127669 2798 1 2798 1 := t421132_421147
private theorem t421147_421148 : SumOk 7832141 127679 2798 1 192 (-107722) := Fast.checkedFast (by decide +kernel)
private theorem t421148_421149 : SumOk 7832141 127679 2798 193 192 113765 := Fast.checkedFast (by decide +kernel)
private theorem t421149_421150 : SumOk 7832141 127679 2798 385 192 74379 := Fast.checkedFast (by decide +kernel)
private theorem t421148_421150 : SumOk 7832141 127679 2798 193 384 188144 := join (v:=7832141) (i:=127679) (s:=2798) (a:=193) (n:=192) (m:=192) (z:=113765) (w:=74379) t421148_421149 t421149_421150
private theorem t421147_421150 : SumOk 7832141 127679 2798 1 576 80422 := join (v:=7832141) (i:=127679) (s:=2798) (a:=1) (n:=192) (m:=384) (z:=(-107722)) (w:=188144) t421147_421148 t421148_421150
private theorem t421150_421151 : SumOk 7832141 127679 2798 577 192 (-78882) := Fast.checkedFast (by decide +kernel)
private theorem t421151_421152 : SumOk 7832141 127679 2798 769 192 36617 := Fast.checkedFast (by decide +kernel)
private theorem t421150_421152 : SumOk 7832141 127679 2798 577 384 (-42265) := join (v:=7832141) (i:=127679) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78882)) (w:=36617) t421150_421151 t421151_421152
private theorem t421152_421153 : SumOk 7832141 127679 2798 961 192 (-52325) := Fast.checkedFast (by decide +kernel)
private theorem t421153_421154 : SumOk 7832141 127679 2798 1153 192 23016 := Fast.checkedFast (by decide +kernel)
private theorem t421152_421154 : SumOk 7832141 127679 2798 961 384 (-29309) := join (v:=7832141) (i:=127679) (s:=2798) (a:=961) (n:=192) (m:=192) (z:=(-52325)) (w:=23016) t421152_421153 t421153_421154
private theorem t421150_421154 : SumOk 7832141 127679 2798 577 768 (-71574) := join (v:=7832141) (i:=127679) (s:=2798) (a:=577) (n:=384) (m:=384) (z:=(-42265)) (w:=(-29309)) t421150_421152 t421152_421154
private theorem t421147_421154 : SumOk 7832141 127679 2798 1 1344 8848 := join (v:=7832141) (i:=127679) (s:=2798) (a:=1) (n:=576) (m:=768) (z:=80422) (w:=(-71574)) t421147_421150 t421150_421154
private theorem t421154_421155 : SumOk 7832141 127679 2798 1345 192 (-862) := Fast.checkedFast (by decide +kernel)
private theorem t421155_421156 : SumOk 7832141 127679 2798 1537 192 (-13801) := Fast.checkedFast (by decide +kernel)
private theorem t421154_421156 : SumOk 7832141 127679 2798 1345 384 (-14663) := join (v:=7832141) (i:=127679) (s:=2798) (a:=1345) (n:=192) (m:=192) (z:=(-862)) (w:=(-13801)) t421154_421155 t421155_421156
private theorem t421156_421157 : SumOk 7832141 127679 2798 1729 192 2444 := Fast.checkedFast (by decide +kernel)
private theorem t421157_421158 : SumOk 7832141 127679 2798 1921 192 5397 := Fast.checkedFast (by decide +kernel)
private theorem t421156_421158 : SumOk 7832141 127679 2798 1729 384 7841 := join (v:=7832141) (i:=127679) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2444) (w:=5397) t421156_421157 t421157_421158
private theorem t421154_421158 : SumOk 7832141 127679 2798 1345 768 (-6822) := join (v:=7832141) (i:=127679) (s:=2798) (a:=1345) (n:=384) (m:=384) (z:=(-14663)) (w:=7841) t421154_421156 t421156_421158
private theorem t421158_421159 : SumOk 7832141 127679 2798 2113 192 96 := Fast.checkedFast (by decide +kernel)
private theorem t421159_421160 : SumOk 7832141 127679 2798 2305 192 1187 := Fast.checkedFast (by decide +kernel)
private theorem t421158_421160 : SumOk 7832141 127679 2798 2113 384 1283 := join (v:=7832141) (i:=127679) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=96) (w:=1187) t421158_421159 t421159_421160
private theorem t421160_421161 : SumOk 7832141 127679 2798 2497 192 553 := Fast.checkedFast (by decide +kernel)
private theorem t421161_421162 : SumOk 7832141 127679 2798 2689 110 (-3861) := Fast.checkedFast (by decide +kernel)
private theorem t421160_421162 : SumOk 7832141 127679 2798 2497 302 (-3308) := join (v:=7832141) (i:=127679) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=553) (w:=(-3861)) t421160_421161 t421161_421162
private theorem t421158_421162 : SumOk 7832141 127679 2798 2113 686 (-2025) := join (v:=7832141) (i:=127679) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1283) (w:=(-3308)) t421158_421160 t421160_421162
private theorem t421154_421162 : SumOk 7832141 127679 2798 1345 1454 (-8847) := join (v:=7832141) (i:=127679) (s:=2798) (a:=1345) (n:=768) (m:=686) (z:=(-6822)) (w:=(-2025)) t421154_421158 t421158_421162
private theorem t421147_421162 : SumOk 7832141 127679 2798 1 2798 1 := join (v:=7832141) (i:=127679) (s:=2798) (a:=1) (n:=1344) (m:=1454) (z:=8848) (w:=(-8847)) t421147_421154 t421154_421162
public theorem p19 : SumOk 7832141 127679 2798 1 2798 1 := t421147_421162
private theorem t421162_421163 : SumOk 7832018 127681 2798 1 192 (-107707) := Fast.checkedFast (by decide +kernel)
private theorem t421163_421164 : SumOk 7832018 127681 2798 193 192 113758 := Fast.checkedFast (by decide +kernel)
private theorem t421164_421165 : SumOk 7832018 127681 2798 385 192 74368 := Fast.checkedFast (by decide +kernel)
private theorem t421163_421165 : SumOk 7832018 127681 2798 193 384 188126 := join (v:=7832018) (i:=127681) (s:=2798) (a:=193) (n:=192) (m:=192) (z:=113758) (w:=74368) t421163_421164 t421164_421165
private theorem t421162_421165 : SumOk 7832018 127681 2798 1 576 80419 := join (v:=7832018) (i:=127681) (s:=2798) (a:=1) (n:=192) (m:=384) (z:=(-107707)) (w:=188126) t421162_421163 t421163_421165
private theorem t421165_421166 : SumOk 7832018 127681 2798 577 192 (-78880) := Fast.checkedFast (by decide +kernel)
private theorem t421166_421167 : SumOk 7832018 127681 2798 769 192 36613 := Fast.checkedFast (by decide +kernel)
private theorem t421165_421167 : SumOk 7832018 127681 2798 577 384 (-42267) := join (v:=7832018) (i:=127681) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78880)) (w:=36613) t421165_421166 t421166_421167
private theorem t421167_421168 : SumOk 7832018 127681 2798 961 192 (-52322) := Fast.checkedFast (by decide +kernel)
private theorem t421168_421169 : SumOk 7832018 127681 2798 1153 192 23018 := Fast.checkedFast (by decide +kernel)
private theorem t421167_421169 : SumOk 7832018 127681 2798 961 384 (-29304) := join (v:=7832018) (i:=127681) (s:=2798) (a:=961) (n:=192) (m:=192) (z:=(-52322)) (w:=23018) t421167_421168 t421168_421169
private theorem t421165_421169 : SumOk 7832018 127681 2798 577 768 (-71571) := join (v:=7832018) (i:=127681) (s:=2798) (a:=577) (n:=384) (m:=384) (z:=(-42267)) (w:=(-29304)) t421165_421167 t421167_421169
private theorem t421162_421169 : SumOk 7832018 127681 2798 1 1344 8848 := join (v:=7832018) (i:=127681) (s:=2798) (a:=1) (n:=576) (m:=768) (z:=80419) (w:=(-71571)) t421162_421165 t421165_421169
private theorem t421169_421170 : SumOk 7832018 127681 2798 1345 192 (-859) := Fast.checkedFast (by decide +kernel)
private theorem t421170_421171 : SumOk 7832018 127681 2798 1537 192 (-13800) := Fast.checkedFast (by decide +kernel)
private theorem t421169_421171 : SumOk 7832018 127681 2798 1345 384 (-14659) := join (v:=7832018) (i:=127681) (s:=2798) (a:=1345) (n:=192) (m:=192) (z:=(-859)) (w:=(-13800)) t421169_421170 t421170_421171
private theorem t421171_421172 : SumOk 7832018 127681 2798 1729 192 2448 := Fast.checkedFast (by decide +kernel)
private theorem t421172_421173 : SumOk 7832018 127681 2798 1921 192 5392 := Fast.checkedFast (by decide +kernel)
private theorem t421171_421173 : SumOk 7832018 127681 2798 1729 384 7840 := join (v:=7832018) (i:=127681) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2448) (w:=5392) t421171_421172 t421172_421173
private theorem t421169_421173 : SumOk 7832018 127681 2798 1345 768 (-6819) := join (v:=7832018) (i:=127681) (s:=2798) (a:=1345) (n:=384) (m:=384) (z:=(-14659)) (w:=7840) t421169_421171 t421171_421173
private theorem t421173_421174 : SumOk 7832018 127681 2798 2113 192 96 := Fast.checkedFast (by decide +kernel)
private theorem t421174_421175 : SumOk 7832018 127681 2798 2305 192 1187 := Fast.checkedFast (by decide +kernel)
private theorem t421173_421175 : SumOk 7832018 127681 2798 2113 384 1283 := join (v:=7832018) (i:=127681) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=96) (w:=1187) t421173_421174 t421174_421175
private theorem t421175_421176 : SumOk 7832018 127681 2798 2497 192 546 := Fast.checkedFast (by decide +kernel)
private theorem t421176_421177 : SumOk 7832018 127681 2798 2689 110 (-3857) := Fast.checkedFast (by decide +kernel)
private theorem t421175_421177 : SumOk 7832018 127681 2798 2497 302 (-3311) := join (v:=7832018) (i:=127681) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=546) (w:=(-3857)) t421175_421176 t421176_421177
private theorem t421173_421177 : SumOk 7832018 127681 2798 2113 686 (-2028) := join (v:=7832018) (i:=127681) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1283) (w:=(-3311)) t421173_421175 t421175_421177
private theorem t421169_421177 : SumOk 7832018 127681 2798 1345 1454 (-8847) := join (v:=7832018) (i:=127681) (s:=2798) (a:=1345) (n:=768) (m:=686) (z:=(-6819)) (w:=(-2028)) t421169_421173 t421173_421177
private theorem t421162_421177 : SumOk 7832018 127681 2798 1 2798 1 := join (v:=7832018) (i:=127681) (s:=2798) (a:=1) (n:=1344) (m:=1454) (z:=8848) (w:=(-8847)) t421162_421169 t421169_421177
public theorem p20 : SumOk 7832018 127681 2798 1 2798 1 := t421162_421177
private theorem t421177_421178 : SumOk 7831405 127691 2798 1 192 (-107702) := Fast.checkedFast (by decide +kernel)
private theorem t421178_421179 : SumOk 7831405 127691 2798 193 192 113739 := Fast.checkedFast (by decide +kernel)
private theorem t421179_421180 : SumOk 7831405 127691 2798 385 192 74377 := Fast.checkedFast (by decide +kernel)
private theorem t421178_421180 : SumOk 7831405 127691 2798 193 384 188116 := join (v:=7831405) (i:=127691) (s:=2798) (a:=193) (n:=192) (m:=192) (z:=113739) (w:=74377) t421178_421179 t421179_421180
private theorem t421177_421180 : SumOk 7831405 127691 2798 1 576 80414 := join (v:=7831405) (i:=127691) (s:=2798) (a:=1) (n:=192) (m:=384) (z:=(-107702)) (w:=188116) t421177_421178 t421178_421180
private theorem t421180_421181 : SumOk 7831405 127691 2798 577 192 (-78877) := Fast.checkedFast (by decide +kernel)
private theorem t421181_421182 : SumOk 7831405 127691 2798 769 192 36615 := Fast.checkedFast (by decide +kernel)
private theorem t421180_421182 : SumOk 7831405 127691 2798 577 384 (-42262) := join (v:=7831405) (i:=127691) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78877)) (w:=36615) t421180_421181 t421181_421182
private theorem t421182_421183 : SumOk 7831405 127691 2798 961 192 (-52321) := Fast.checkedFast (by decide +kernel)
private theorem t421183_421184 : SumOk 7831405 127691 2798 1153 192 23016 := Fast.checkedFast (by decide +kernel)
private theorem t421182_421184 : SumOk 7831405 127691 2798 961 384 (-29305) := join (v:=7831405) (i:=127691) (s:=2798) (a:=961) (n:=192) (m:=192) (z:=(-52321)) (w:=23016) t421182_421183 t421183_421184
private theorem t421180_421184 : SumOk 7831405 127691 2798 577 768 (-71567) := join (v:=7831405) (i:=127691) (s:=2798) (a:=577) (n:=384) (m:=384) (z:=(-42262)) (w:=(-29305)) t421180_421182 t421182_421184
private theorem t421177_421184 : SumOk 7831405 127691 2798 1 1344 8847 := join (v:=7831405) (i:=127691) (s:=2798) (a:=1) (n:=576) (m:=768) (z:=80414) (w:=(-71567)) t421177_421180 t421180_421184
private theorem t421184_421185 : SumOk 7831405 127691 2798 1345 192 (-872) := Fast.checkedFast (by decide +kernel)
private theorem t421185_421186 : SumOk 7831405 127691 2798 1537 192 (-13789) := Fast.checkedFast (by decide +kernel)
private theorem t421184_421186 : SumOk 7831405 127691 2798 1345 384 (-14661) := join (v:=7831405) (i:=127691) (s:=2798) (a:=1345) (n:=192) (m:=192) (z:=(-872)) (w:=(-13789)) t421184_421185 t421185_421186
private theorem t421186_421187 : SumOk 7831405 127691 2798 1729 192 2460 := Fast.checkedFast (by decide +kernel)
private theorem t421187_421188 : SumOk 7831405 127691 2798 1921 192 5384 := Fast.checkedFast (by decide +kernel)
private theorem t421186_421188 : SumOk 7831405 127691 2798 1729 384 7844 := join (v:=7831405) (i:=127691) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2460) (w:=5384) t421186_421187 t421187_421188
private theorem t421184_421188 : SumOk 7831405 127691 2798 1345 768 (-6817) := join (v:=7831405) (i:=127691) (s:=2798) (a:=1345) (n:=384) (m:=384) (z:=(-14661)) (w:=7844) t421184_421186 t421186_421188
private theorem t421188_421189 : SumOk 7831405 127691 2798 2113 192 116 := Fast.checkedFast (by decide +kernel)
private theorem t421189_421190 : SumOk 7831405 127691 2798 2305 192 1167 := Fast.checkedFast (by decide +kernel)
private theorem t421188_421190 : SumOk 7831405 127691 2798 2113 384 1283 := join (v:=7831405) (i:=127691) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=116) (w:=1167) t421188_421189 t421189_421190
private theorem t421190_421191 : SumOk 7831405 127691 2798 2497 192 535 := Fast.checkedFast (by decide +kernel)
private theorem t421191_421192 : SumOk 7831405 127691 2798 2689 110 (-3847) := Fast.checkedFast (by decide +kernel)
private theorem t421190_421192 : SumOk 7831405 127691 2798 2497 302 (-3312) := join (v:=7831405) (i:=127691) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=535) (w:=(-3847)) t421190_421191 t421191_421192
private theorem t421188_421192 : SumOk 7831405 127691 2798 2113 686 (-2029) := join (v:=7831405) (i:=127691) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1283) (w:=(-3312)) t421188_421190 t421190_421192
private theorem t421184_421192 : SumOk 7831405 127691 2798 1345 1454 (-8846) := join (v:=7831405) (i:=127691) (s:=2798) (a:=1345) (n:=768) (m:=686) (z:=(-6817)) (w:=(-2029)) t421184_421188 t421188_421192
private theorem t421177_421192 : SumOk 7831405 127691 2798 1 2798 1 := join (v:=7831405) (i:=127691) (s:=2798) (a:=1) (n:=1344) (m:=1454) (z:=8847) (w:=(-8846)) t421177_421184 t421184_421192
public theorem p21 : SumOk 7831405 127691 2798 1 2798 1 := t421177_421192
private theorem t421192_421193 : SumOk 7830669 127703 2798 1 192 (-107667) := Fast.checkedFast (by decide +kernel)
private theorem t421193_421194 : SumOk 7830669 127703 2798 193 192 113746 := Fast.checkedFast (by decide +kernel)
private theorem t421194_421195 : SumOk 7830669 127703 2798 385 192 74346 := Fast.checkedFast (by decide +kernel)
private theorem t421193_421195 : SumOk 7830669 127703 2798 193 384 188092 := join (v:=7830669) (i:=127703) (s:=2798) (a:=193) (n:=192) (m:=192) (z:=113746) (w:=74346) t421193_421194 t421194_421195
private theorem t421192_421195 : SumOk 7830669 127703 2798 1 576 80425 := join (v:=7830669) (i:=127703) (s:=2798) (a:=1) (n:=192) (m:=384) (z:=(-107667)) (w:=188092) t421192_421193 t421193_421195
private theorem t421195_421196 : SumOk 7830669 127703 2798 577 192 (-78884) := Fast.checkedFast (by decide +kernel)
private theorem t421196_421197 : SumOk 7830669 127703 2798 769 192 36619 := Fast.checkedFast (by decide +kernel)
private theorem t421195_421197 : SumOk 7830669 127703 2798 577 384 (-42265) := join (v:=7830669) (i:=127703) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78884)) (w:=36619) t421195_421196 t421196_421197
private theorem t421197_421198 : SumOk 7830669 127703 2798 961 192 (-52307) := Fast.checkedFast (by decide +kernel)
private theorem t421198_421199 : SumOk 7830669 127703 2798 1153 192 23017 := Fast.checkedFast (by decide +kernel)
private theorem t421197_421199 : SumOk 7830669 127703 2798 961 384 (-29290) := join (v:=7830669) (i:=127703) (s:=2798) (a:=961) (n:=192) (m:=192) (z:=(-52307)) (w:=23017) t421197_421198 t421198_421199
private theorem t421195_421199 : SumOk 7830669 127703 2798 577 768 (-71555) := join (v:=7830669) (i:=127703) (s:=2798) (a:=577) (n:=384) (m:=384) (z:=(-42265)) (w:=(-29290)) t421195_421197 t421197_421199
private theorem t421192_421199 : SumOk 7830669 127703 2798 1 1344 8870 := join (v:=7830669) (i:=127703) (s:=2798) (a:=1) (n:=576) (m:=768) (z:=80425) (w:=(-71555)) t421192_421195 t421195_421199
private theorem t421199_421200 : SumOk 7830669 127703 2798 1345 192 (-868) := Fast.checkedFast (by decide +kernel)
private theorem t421200_421201 : SumOk 7830669 127703 2798 1537 192 (-13797) := Fast.checkedFast (by decide +kernel)
private theorem t421199_421201 : SumOk 7830669 127703 2798 1345 384 (-14665) := join (v:=7830669) (i:=127703) (s:=2798) (a:=1345) (n:=192) (m:=192) (z:=(-868)) (w:=(-13797)) t421199_421200 t421200_421201
private theorem t421201_421202 : SumOk 7830669 127703 2798 1729 192 2454 := Fast.checkedFast (by decide +kernel)
private theorem t421202_421203 : SumOk 7830669 127703 2798 1921 192 5373 := Fast.checkedFast (by decide +kernel)
private theorem t421201_421203 : SumOk 7830669 127703 2798 1729 384 7827 := join (v:=7830669) (i:=127703) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2454) (w:=5373) t421201_421202 t421202_421203
private theorem t421199_421203 : SumOk 7830669 127703 2798 1345 768 (-6838) := join (v:=7830669) (i:=127703) (s:=2798) (a:=1345) (n:=384) (m:=384) (z:=(-14665)) (w:=7827) t421199_421201 t421201_421203
private theorem t421203_421204 : SumOk 7830669 127703 2798 2113 192 112 := Fast.checkedFast (by decide +kernel)
private theorem t421204_421205 : SumOk 7830669 127703 2798 2305 192 1179 := Fast.checkedFast (by decide +kernel)
private theorem t421203_421205 : SumOk 7830669 127703 2798 2113 384 1291 := join (v:=7830669) (i:=127703) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=112) (w:=1179) t421203_421204 t421204_421205
private theorem t421205_421206 : SumOk 7830669 127703 2798 2497 192 527 := Fast.checkedFast (by decide +kernel)
private theorem t421206_421207 : SumOk 7830669 127703 2798 2689 110 (-3849) := Fast.checkedFast (by decide +kernel)
private theorem t421205_421207 : SumOk 7830669 127703 2798 2497 302 (-3322) := join (v:=7830669) (i:=127703) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=527) (w:=(-3849)) t421205_421206 t421206_421207
private theorem t421203_421207 : SumOk 7830669 127703 2798 2113 686 (-2031) := join (v:=7830669) (i:=127703) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1291) (w:=(-3322)) t421203_421205 t421205_421207
private theorem t421199_421207 : SumOk 7830669 127703 2798 1345 1454 (-8869) := join (v:=7830669) (i:=127703) (s:=2798) (a:=1345) (n:=768) (m:=686) (z:=(-6838)) (w:=(-2031)) t421199_421203 t421203_421207
private theorem t421192_421207 : SumOk 7830669 127703 2798 1 2798 1 := join (v:=7830669) (i:=127703) (s:=2798) (a:=1) (n:=1344) (m:=1454) (z:=8870) (w:=(-8869)) t421192_421199 t421199_421207
public theorem p22 : SumOk 7830669 127703 2798 1 2798 1 := t421192_421207
private theorem t421207_421208 : SumOk 7830301 127709 2798 1 192 (-107664) := Fast.checkedFast (by decide +kernel)
private theorem t421208_421209 : SumOk 7830301 127709 2798 193 192 113754 := Fast.checkedFast (by decide +kernel)
private theorem t421209_421210 : SumOk 7830301 127709 2798 385 192 74345 := Fast.checkedFast (by decide +kernel)
private theorem t421208_421210 : SumOk 7830301 127709 2798 193 384 188099 := join (v:=7830301) (i:=127709) (s:=2798) (a:=193) (n:=192) (m:=192) (z:=113754) (w:=74345) t421208_421209 t421209_421210
private theorem t421207_421210 : SumOk 7830301 127709 2798 1 576 80435 := join (v:=7830301) (i:=127709) (s:=2798) (a:=1) (n:=192) (m:=384) (z:=(-107664)) (w:=188099) t421207_421208 t421208_421210
private theorem t421210_421211 : SumOk 7830301 127709 2798 577 192 (-78876) := Fast.checkedFast (by decide +kernel)
private theorem t421211_421212 : SumOk 7830301 127709 2798 769 192 36613 := Fast.checkedFast (by decide +kernel)
private theorem t421210_421212 : SumOk 7830301 127709 2798 577 384 (-42263) := join (v:=7830301) (i:=127709) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78876)) (w:=36613) t421210_421211 t421211_421212
private theorem t421212_421213 : SumOk 7830301 127709 2798 961 192 (-52311) := Fast.checkedFast (by decide +kernel)
private theorem t421213_421214 : SumOk 7830301 127709 2798 1153 192 23017 := Fast.checkedFast (by decide +kernel)
private theorem t421212_421214 : SumOk 7830301 127709 2798 961 384 (-29294) := join (v:=7830301) (i:=127709) (s:=2798) (a:=961) (n:=192) (m:=192) (z:=(-52311)) (w:=23017) t421212_421213 t421213_421214
private theorem t421210_421214 : SumOk 7830301 127709 2798 577 768 (-71557) := join (v:=7830301) (i:=127709) (s:=2798) (a:=577) (n:=384) (m:=384) (z:=(-42263)) (w:=(-29294)) t421210_421212 t421212_421214
private theorem t421207_421214 : SumOk 7830301 127709 2798 1 1344 8878 := join (v:=7830301) (i:=127709) (s:=2798) (a:=1) (n:=576) (m:=768) (z:=80435) (w:=(-71557)) t421207_421210 t421210_421214
private theorem t421214_421215 : SumOk 7830301 127709 2798 1345 192 (-874) := Fast.checkedFast (by decide +kernel)
private theorem t421215_421216 : SumOk 7830301 127709 2798 1537 192 (-13799) := Fast.checkedFast (by decide +kernel)
private theorem t421214_421216 : SumOk 7830301 127709 2798 1345 384 (-14673) := join (v:=7830301) (i:=127709) (s:=2798) (a:=1345) (n:=192) (m:=192) (z:=(-874)) (w:=(-13799)) t421214_421215 t421215_421216
private theorem t421216_421217 : SumOk 7830301 127709 2798 1729 192 2443 := Fast.checkedFast (by decide +kernel)
private theorem t421217_421218 : SumOk 7830301 127709 2798 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t421216_421218 : SumOk 7830301 127709 2798 1729 384 7810 := join (v:=7830301) (i:=127709) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2443) (w:=5367) t421216_421217 t421217_421218
private theorem t421214_421218 : SumOk 7830301 127709 2798 1345 768 (-6863) := join (v:=7830301) (i:=127709) (s:=2798) (a:=1345) (n:=384) (m:=384) (z:=(-14673)) (w:=7810) t421214_421216 t421216_421218
private theorem t421218_421219 : SumOk 7830301 127709 2798 2113 192 111 := Fast.checkedFast (by decide +kernel)
private theorem t421219_421220 : SumOk 7830301 127709 2798 2305 192 1190 := Fast.checkedFast (by decide +kernel)
private theorem t421218_421220 : SumOk 7830301 127709 2798 2113 384 1301 := join (v:=7830301) (i:=127709) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=111) (w:=1190) t421218_421219 t421219_421220
private theorem t421220_421221 : SumOk 7830301 127709 2798 2497 192 524 := Fast.checkedFast (by decide +kernel)
private theorem t421221_421222 : SumOk 7830301 127709 2798 2689 110 (-3839) := Fast.checkedFast (by decide +kernel)
private theorem t421220_421222 : SumOk 7830301 127709 2798 2497 302 (-3315) := join (v:=7830301) (i:=127709) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=524) (w:=(-3839)) t421220_421221 t421221_421222
private theorem t421218_421222 : SumOk 7830301 127709 2798 2113 686 (-2014) := join (v:=7830301) (i:=127709) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1301) (w:=(-3315)) t421218_421220 t421220_421222
private theorem t421214_421222 : SumOk 7830301 127709 2798 1345 1454 (-8877) := join (v:=7830301) (i:=127709) (s:=2798) (a:=1345) (n:=768) (m:=686) (z:=(-6863)) (w:=(-2014)) t421214_421218 t421218_421222
private theorem t421207_421222 : SumOk 7830301 127709 2798 1 2798 1 := join (v:=7830301) (i:=127709) (s:=2798) (a:=1) (n:=1344) (m:=1454) (z:=8878) (w:=(-8877)) t421207_421214 t421214_421222
public theorem p23 : SumOk 7830301 127709 2798 1 2798 1 := t421207_421222
private theorem t421222_421223 : SumOk 7830179 127711 2798 1 192 (-107680) := Fast.checkedFast (by decide +kernel)
private theorem t421223_421224 : SumOk 7830179 127711 2798 193 192 113763 := Fast.checkedFast (by decide +kernel)
private theorem t421224_421225 : SumOk 7830179 127711 2798 385 192 74347 := Fast.checkedFast (by decide +kernel)
private theorem t421223_421225 : SumOk 7830179 127711 2798 193 384 188110 := join (v:=7830179) (i:=127711) (s:=2798) (a:=193) (n:=192) (m:=192) (z:=113763) (w:=74347) t421223_421224 t421224_421225
private theorem t421222_421225 : SumOk 7830179 127711 2798 1 576 80430 := join (v:=7830179) (i:=127711) (s:=2798) (a:=1) (n:=192) (m:=384) (z:=(-107680)) (w:=188110) t421222_421223 t421223_421225
private theorem t421225_421226 : SumOk 7830179 127711 2798 577 192 (-78868) := Fast.checkedFast (by decide +kernel)
private theorem t421226_421227 : SumOk 7830179 127711 2798 769 192 36612 := Fast.checkedFast (by decide +kernel)
private theorem t421225_421227 : SumOk 7830179 127711 2798 577 384 (-42256) := join (v:=7830179) (i:=127711) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78868)) (w:=36612) t421225_421226 t421226_421227
private theorem t421227_421228 : SumOk 7830179 127711 2798 961 192 (-52323) := Fast.checkedFast (by decide +kernel)
private theorem t421228_421229 : SumOk 7830179 127711 2798 1153 192 23021 := Fast.checkedFast (by decide +kernel)
private theorem t421227_421229 : SumOk 7830179 127711 2798 961 384 (-29302) := join (v:=7830179) (i:=127711) (s:=2798) (a:=961) (n:=192) (m:=192) (z:=(-52323)) (w:=23021) t421227_421228 t421228_421229
private theorem t421225_421229 : SumOk 7830179 127711 2798 577 768 (-71558) := join (v:=7830179) (i:=127711) (s:=2798) (a:=577) (n:=384) (m:=384) (z:=(-42256)) (w:=(-29302)) t421225_421227 t421227_421229
private theorem t421222_421229 : SumOk 7830179 127711 2798 1 1344 8872 := join (v:=7830179) (i:=127711) (s:=2798) (a:=1) (n:=576) (m:=768) (z:=80430) (w:=(-71558)) t421222_421225 t421225_421229
private theorem t421229_421230 : SumOk 7830179 127711 2798 1345 192 (-872) := Fast.checkedFast (by decide +kernel)
private theorem t421230_421231 : SumOk 7830179 127711 2798 1537 192 (-13801) := Fast.checkedFast (by decide +kernel)
private theorem t421229_421231 : SumOk 7830179 127711 2798 1345 384 (-14673) := join (v:=7830179) (i:=127711) (s:=2798) (a:=1345) (n:=192) (m:=192) (z:=(-872)) (w:=(-13801)) t421229_421230 t421230_421231
private theorem t421231_421232 : SumOk 7830179 127711 2798 1729 192 2447 := Fast.checkedFast (by decide +kernel)
private theorem t421232_421233 : SumOk 7830179 127711 2798 1921 192 5366 := Fast.checkedFast (by decide +kernel)
private theorem t421231_421233 : SumOk 7830179 127711 2798 1729 384 7813 := join (v:=7830179) (i:=127711) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2447) (w:=5366) t421231_421232 t421232_421233
private theorem t421229_421233 : SumOk 7830179 127711 2798 1345 768 (-6860) := join (v:=7830179) (i:=127711) (s:=2798) (a:=1345) (n:=384) (m:=384) (z:=(-14673)) (w:=7813) t421229_421231 t421231_421233
private theorem t421233_421234 : SumOk 7830179 127711 2798 2113 192 118 := Fast.checkedFast (by decide +kernel)
private theorem t421234_421235 : SumOk 7830179 127711 2798 2305 192 1191 := Fast.checkedFast (by decide +kernel)
private theorem t421233_421235 : SumOk 7830179 127711 2798 2113 384 1309 := join (v:=7830179) (i:=127711) (s:=2798) (a:=2113) (n:=192) (m:=192) (z:=118) (w:=1191) t421233_421234 t421234_421235
private theorem t421235_421236 : SumOk 7830179 127711 2798 2497 192 523 := Fast.checkedFast (by decide +kernel)
private theorem t421236_421237 : SumOk 7830179 127711 2798 2689 110 (-3843) := Fast.checkedFast (by decide +kernel)
private theorem t421235_421237 : SumOk 7830179 127711 2798 2497 302 (-3320) := join (v:=7830179) (i:=127711) (s:=2798) (a:=2497) (n:=192) (m:=110) (z:=523) (w:=(-3843)) t421235_421236 t421236_421237
private theorem t421233_421237 : SumOk 7830179 127711 2798 2113 686 (-2011) := join (v:=7830179) (i:=127711) (s:=2798) (a:=2113) (n:=384) (m:=302) (z:=1309) (w:=(-3320)) t421233_421235 t421235_421237
private theorem t421229_421237 : SumOk 7830179 127711 2798 1345 1454 (-8871) := join (v:=7830179) (i:=127711) (s:=2798) (a:=1345) (n:=768) (m:=686) (z:=(-6860)) (w:=(-2011)) t421229_421233 t421233_421237
private theorem t421222_421237 : SumOk 7830179 127711 2798 1 2798 1 := join (v:=7830179) (i:=127711) (s:=2798) (a:=1) (n:=1344) (m:=1454) (z:=8872) (w:=(-8871)) t421222_421229 t421229_421237
public theorem p24 : SumOk 7830179 127711 2798 1 2798 1 := t421222_421237
private theorem t421237_421238 : SumOk 7829811 127717 2798 1 192 (-107696) := Fast.checkedFast (by decide +kernel)
private theorem t421238_421239 : SumOk 7829811 127717 2798 193 192 113743 := Fast.checkedFast (by decide +kernel)
private theorem t421237_421239 : SumOk 7829811 127717 2798 1 384 6047 := join (v:=7829811) (i:=127717) (s:=2798) (a:=1) (n:=192) (m:=192) (z:=(-107696)) (w:=113743) t421237_421238 t421238_421239
private theorem t421239_421240 : SumOk 7829811 127717 2798 385 192 74342 := Fast.checkedFast (by decide +kernel)
private theorem t421240_421241 : SumOk 7829811 127717 2798 577 192 (-78851) := Fast.checkedFast (by decide +kernel)
private theorem t421241_421242 : SumOk 7829811 127717 2798 769 192 36622 := Fast.checkedFast (by decide +kernel)
private theorem t421240_421242 : SumOk 7829811 127717 2798 577 384 (-42229) := join (v:=7829811) (i:=127717) (s:=2798) (a:=577) (n:=192) (m:=192) (z:=(-78851)) (w:=36622) t421240_421241 t421241_421242
private theorem t421239_421242 : SumOk 7829811 127717 2798 385 576 32113 := join (v:=7829811) (i:=127717) (s:=2798) (a:=385) (n:=192) (m:=384) (z:=74342) (w:=(-42229)) t421239_421240 t421240_421242
private theorem t421237_421242 : SumOk 7829811 127717 2798 1 960 38160 := join (v:=7829811) (i:=127717) (s:=2798) (a:=1) (n:=384) (m:=576) (z:=6047) (w:=32113) t421237_421239 t421239_421242
private theorem t421242_421243 : SumOk 7829811 127717 2798 961 192 (-52305) := Fast.checkedFast (by decide +kernel)
private theorem t421243_421244 : SumOk 7829811 127717 2798 1153 192 23013 := Fast.checkedFast (by decide +kernel)
private theorem t421244_421245 : SumOk 7829811 127717 2798 1345 192 (-873) := Fast.checkedFast (by decide +kernel)
private theorem t421243_421245 : SumOk 7829811 127717 2798 1153 384 22140 := join (v:=7829811) (i:=127717) (s:=2798) (a:=1153) (n:=192) (m:=192) (z:=23013) (w:=(-873)) t421243_421244 t421244_421245
private theorem t421242_421245 : SumOk 7829811 127717 2798 961 576 (-30165) := join (v:=7829811) (i:=127717) (s:=2798) (a:=961) (n:=192) (m:=384) (z:=(-52305)) (w:=22140) t421242_421243 t421243_421245
private theorem t421245_421246 : SumOk 7829811 127717 2798 1537 192 (-13797) := Fast.checkedFast (by decide +kernel)
private theorem t421246_421247 : SumOk 7829811 127717 2798 1729 192 2442 := Fast.checkedFast (by decide +kernel)
private theorem t421247_421248 : SumOk 7829811 127717 2798 1921 192 5374 := Fast.checkedFast (by decide +kernel)
private theorem t421246_421248 : SumOk 7829811 127717 2798 1729 384 7816 := join (v:=7829811) (i:=127717) (s:=2798) (a:=1729) (n:=192) (m:=192) (z:=2442) (w:=5374) t421246_421247 t421247_421248
private theorem t421245_421248 : SumOk 7829811 127717 2798 1537 576 (-5981) := join (v:=7829811) (i:=127717) (s:=2798) (a:=1537) (n:=192) (m:=384) (z:=(-13797)) (w:=7816) t421245_421246 t421246_421248
private theorem t421242_421248 : SumOk 7829811 127717 2798 961 1152 (-36146) := join (v:=7829811) (i:=127717) (s:=2798) (a:=961) (n:=576) (m:=576) (z:=(-30165)) (w:=(-5981)) t421242_421245 t421245_421248
private theorem t421237_421248 : SumOk 7829811 127717 2798 1 2112 2014 := join (v:=7829811) (i:=127717) (s:=2798) (a:=1) (n:=960) (m:=1152) (z:=38160) (w:=(-36146)) t421237_421242 t421242_421248
public theorem p25 : SumOk 7829811 127717 2798 1 2112 2014 := t421237_421248
end ButheNumeric.SparseBlock1096
