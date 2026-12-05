module
public import FastNumeric
namespace ButheNumeric.SparseBlock1104
private theorem t423936_423937 : SumOk 7707188 129749 2776 2689 88 (-2985) := Fast.checkedFast (by decide +kernel)
public theorem p0 : SumOk 7707188 129749 2776 2689 88 (-2985) := t423936_423937
private theorem t423937_423938 : SumOk 7706713 129757 2776 1 192 (-105942) := Fast.checkedFast (by decide +kernel)
private theorem t423938_423939 : SumOk 7706713 129757 2776 193 192 112054 := Fast.checkedFast (by decide +kernel)
private theorem t423939_423940 : SumOk 7706713 129757 2776 385 192 72936 := Fast.checkedFast (by decide +kernel)
private theorem t423938_423940 : SumOk 7706713 129757 2776 193 384 184990 := join (v:=7706713) (i:=129757) (s:=2776) (a:=193) (n:=192) (m:=192) (z:=112054) (w:=72936) t423938_423939 t423939_423940
private theorem t423937_423940 : SumOk 7706713 129757 2776 1 576 79048 := join (v:=7706713) (i:=129757) (s:=2776) (a:=1) (n:=192) (m:=384) (z:=(-105942)) (w:=184990) t423937_423938 t423938_423940
private theorem t423940_423941 : SumOk 7706713 129757 2776 577 192 (-77658) := Fast.checkedFast (by decide +kernel)
private theorem t423941_423942 : SumOk 7706713 129757 2776 769 192 36288 := Fast.checkedFast (by decide +kernel)
private theorem t423940_423942 : SumOk 7706713 129757 2776 577 384 (-41370) := join (v:=7706713) (i:=129757) (s:=2776) (a:=577) (n:=192) (m:=192) (z:=(-77658)) (w:=36288) t423940_423941 t423941_423942
private theorem t423942_423943 : SumOk 7706713 129757 2776 961 192 (-51750) := Fast.checkedFast (by decide +kernel)
private theorem t423943_423944 : SumOk 7706713 129757 2776 1153 192 22905 := Fast.checkedFast (by decide +kernel)
private theorem t423942_423944 : SumOk 7706713 129757 2776 961 384 (-28845) := join (v:=7706713) (i:=129757) (s:=2776) (a:=961) (n:=192) (m:=192) (z:=(-51750)) (w:=22905) t423942_423943 t423943_423944
private theorem t423940_423944 : SumOk 7706713 129757 2776 577 768 (-70215) := join (v:=7706713) (i:=129757) (s:=2776) (a:=577) (n:=384) (m:=384) (z:=(-41370)) (w:=(-28845)) t423940_423942 t423942_423944
private theorem t423937_423944 : SumOk 7706713 129757 2776 1 1344 8833 := join (v:=7706713) (i:=129757) (s:=2776) (a:=1) (n:=576) (m:=768) (z:=79048) (w:=(-70215)) t423937_423940 t423940_423944
private theorem t423944_423945 : SumOk 7706713 129757 2776 1345 192 (-1017) := Fast.checkedFast (by decide +kernel)
private theorem t423945_423946 : SumOk 7706713 129757 2776 1537 192 (-13526) := Fast.checkedFast (by decide +kernel)
private theorem t423944_423946 : SumOk 7706713 129757 2776 1345 384 (-14543) := join (v:=7706713) (i:=129757) (s:=2776) (a:=1345) (n:=192) (m:=192) (z:=(-1017)) (w:=(-13526)) t423944_423945 t423945_423946
private theorem t423946_423947 : SumOk 7706713 129757 2776 1729 192 2106 := Fast.checkedFast (by decide +kernel)
private theorem t423947_423948 : SumOk 7706713 129757 2776 1921 192 5386 := Fast.checkedFast (by decide +kernel)
private theorem t423946_423948 : SumOk 7706713 129757 2776 1729 384 7492 := join (v:=7706713) (i:=129757) (s:=2776) (a:=1729) (n:=192) (m:=192) (z:=2106) (w:=5386) t423946_423947 t423947_423948
private theorem t423944_423948 : SumOk 7706713 129757 2776 1345 768 (-7051) := join (v:=7706713) (i:=129757) (s:=2776) (a:=1345) (n:=384) (m:=384) (z:=(-14543)) (w:=7492) t423944_423946 t423946_423948
private theorem t423948_423949 : SumOk 7706713 129757 2776 2113 192 895 := Fast.checkedFast (by decide +kernel)
private theorem t423949_423950 : SumOk 7706713 129757 2776 2305 192 781 := Fast.checkedFast (by decide +kernel)
private theorem t423948_423950 : SumOk 7706713 129757 2776 2113 384 1676 := join (v:=7706713) (i:=129757) (s:=2776) (a:=2113) (n:=192) (m:=192) (z:=895) (w:=781) t423948_423949 t423949_423950
private theorem t423950_423951 : SumOk 7706713 129757 2776 2497 192 (-476) := Fast.checkedFast (by decide +kernel)
private theorem t423951_423952 : SumOk 7706713 129757 2776 2689 88 (-2981) := Fast.checkedFast (by decide +kernel)
private theorem t423950_423952 : SumOk 7706713 129757 2776 2497 280 (-3457) := join (v:=7706713) (i:=129757) (s:=2776) (a:=2497) (n:=192) (m:=88) (z:=(-476)) (w:=(-2981)) t423950_423951 t423951_423952
private theorem t423948_423952 : SumOk 7706713 129757 2776 2113 664 (-1781) := join (v:=7706713) (i:=129757) (s:=2776) (a:=2113) (n:=384) (m:=280) (z:=1676) (w:=(-3457)) t423948_423950 t423950_423952
private theorem t423944_423952 : SumOk 7706713 129757 2776 1345 1432 (-8832) := join (v:=7706713) (i:=129757) (s:=2776) (a:=1345) (n:=768) (m:=664) (z:=(-7051)) (w:=(-1781)) t423944_423948 t423948_423952
private theorem t423937_423952 : SumOk 7706713 129757 2776 1 2776 1 := join (v:=7706713) (i:=129757) (s:=2776) (a:=1) (n:=1344) (m:=1432) (z:=8833) (w:=(-8832)) t423937_423944 t423944_423952
public theorem p1 : SumOk 7706713 129757 2776 1 2776 1 := t423937_423952
private theorem t423952_423953 : SumOk 7706356 129763 2776 1 192 (-105938) := Fast.checkedFast (by decide +kernel)
private theorem t423953_423954 : SumOk 7706356 129763 2776 193 192 112075 := Fast.checkedFast (by decide +kernel)
private theorem t423954_423955 : SumOk 7706356 129763 2776 385 192 72908 := Fast.checkedFast (by decide +kernel)
private theorem t423953_423955 : SumOk 7706356 129763 2776 193 384 184983 := join (v:=7706356) (i:=129763) (s:=2776) (a:=193) (n:=192) (m:=192) (z:=112075) (w:=72908) t423953_423954 t423954_423955
private theorem t423952_423955 : SumOk 7706356 129763 2776 1 576 79045 := join (v:=7706356) (i:=129763) (s:=2776) (a:=1) (n:=192) (m:=384) (z:=(-105938)) (w:=184983) t423952_423953 t423953_423955
private theorem t423955_423956 : SumOk 7706356 129763 2776 577 192 (-77649) := Fast.checkedFast (by decide +kernel)
private theorem t423956_423957 : SumOk 7706356 129763 2776 769 192 36286 := Fast.checkedFast (by decide +kernel)
private theorem t423955_423957 : SumOk 7706356 129763 2776 577 384 (-41363) := join (v:=7706356) (i:=129763) (s:=2776) (a:=577) (n:=192) (m:=192) (z:=(-77649)) (w:=36286) t423955_423956 t423956_423957
private theorem t423957_423958 : SumOk 7706356 129763 2776 961 192 (-51738) := Fast.checkedFast (by decide +kernel)
private theorem t423958_423959 : SumOk 7706356 129763 2776 1153 192 22901 := Fast.checkedFast (by decide +kernel)
private theorem t423957_423959 : SumOk 7706356 129763 2776 961 384 (-28837) := join (v:=7706356) (i:=129763) (s:=2776) (a:=961) (n:=192) (m:=192) (z:=(-51738)) (w:=22901) t423957_423958 t423958_423959
private theorem t423955_423959 : SumOk 7706356 129763 2776 577 768 (-70200) := join (v:=7706356) (i:=129763) (s:=2776) (a:=577) (n:=384) (m:=384) (z:=(-41363)) (w:=(-28837)) t423955_423957 t423957_423959
private theorem t423952_423959 : SumOk 7706356 129763 2776 1 1344 8845 := join (v:=7706356) (i:=129763) (s:=2776) (a:=1) (n:=576) (m:=768) (z:=79045) (w:=(-70200)) t423952_423955 t423955_423959
private theorem t423959_423960 : SumOk 7706356 129763 2776 1345 192 (-1023) := Fast.checkedFast (by decide +kernel)
private theorem t423960_423961 : SumOk 7706356 129763 2776 1537 192 (-13532) := Fast.checkedFast (by decide +kernel)
private theorem t423959_423961 : SumOk 7706356 129763 2776 1345 384 (-14555) := join (v:=7706356) (i:=129763) (s:=2776) (a:=1345) (n:=192) (m:=192) (z:=(-1023)) (w:=(-13532)) t423959_423960 t423960_423961
private theorem t423961_423962 : SumOk 7706356 129763 2776 1729 192 2102 := Fast.checkedFast (by decide +kernel)
private theorem t423962_423963 : SumOk 7706356 129763 2776 1921 192 5385 := Fast.checkedFast (by decide +kernel)
private theorem t423961_423963 : SumOk 7706356 129763 2776 1729 384 7487 := join (v:=7706356) (i:=129763) (s:=2776) (a:=1729) (n:=192) (m:=192) (z:=2102) (w:=5385) t423961_423962 t423962_423963
private theorem t423959_423963 : SumOk 7706356 129763 2776 1345 768 (-7068) := join (v:=7706356) (i:=129763) (s:=2776) (a:=1345) (n:=384) (m:=384) (z:=(-14555)) (w:=7487) t423959_423961 t423961_423963
private theorem t423963_423964 : SumOk 7706356 129763 2776 2113 192 900 := Fast.checkedFast (by decide +kernel)
private theorem t423964_423965 : SumOk 7706356 129763 2776 2305 192 784 := Fast.checkedFast (by decide +kernel)
private theorem t423963_423965 : SumOk 7706356 129763 2776 2113 384 1684 := join (v:=7706356) (i:=129763) (s:=2776) (a:=2113) (n:=192) (m:=192) (z:=900) (w:=784) t423963_423964 t423964_423965
private theorem t423965_423966 : SumOk 7706356 129763 2776 2497 192 (-479) := Fast.checkedFast (by decide +kernel)
private theorem t423966_423967 : SumOk 7706356 129763 2776 2689 88 (-2981) := Fast.checkedFast (by decide +kernel)
private theorem t423965_423967 : SumOk 7706356 129763 2776 2497 280 (-3460) := join (v:=7706356) (i:=129763) (s:=2776) (a:=2497) (n:=192) (m:=88) (z:=(-479)) (w:=(-2981)) t423965_423966 t423966_423967
private theorem t423963_423967 : SumOk 7706356 129763 2776 2113 664 (-1776) := join (v:=7706356) (i:=129763) (s:=2776) (a:=2113) (n:=384) (m:=280) (z:=1684) (w:=(-3460)) t423963_423965 t423965_423967
private theorem t423959_423967 : SumOk 7706356 129763 2776 1345 1432 (-8844) := join (v:=7706356) (i:=129763) (s:=2776) (a:=1345) (n:=768) (m:=664) (z:=(-7068)) (w:=(-1776)) t423959_423963 t423963_423967
private theorem t423952_423967 : SumOk 7706356 129763 2776 1 2776 1 := join (v:=7706356) (i:=129763) (s:=2776) (a:=1) (n:=1344) (m:=1432) (z:=8845) (w:=(-8844)) t423952_423959 t423959_423967
public theorem p2 : SumOk 7706356 129763 2776 1 2776 1 := t423952_423967
private theorem t423967_423968 : SumOk 7706000 129769 2775 1 192 (-105944) := Fast.checkedFast (by decide +kernel)
private theorem t423968_423969 : SumOk 7706000 129769 2775 193 192 112071 := Fast.checkedFast (by decide +kernel)
private theorem t423969_423970 : SumOk 7706000 129769 2775 385 192 72908 := Fast.checkedFast (by decide +kernel)
private theorem t423968_423970 : SumOk 7706000 129769 2775 193 384 184979 := join (v:=7706000) (i:=129769) (s:=2775) (a:=193) (n:=192) (m:=192) (z:=112071) (w:=72908) t423968_423969 t423969_423970
private theorem t423967_423970 : SumOk 7706000 129769 2775 1 576 79035 := join (v:=7706000) (i:=129769) (s:=2775) (a:=1) (n:=192) (m:=384) (z:=(-105944)) (w:=184979) t423967_423968 t423968_423970
private theorem t423970_423971 : SumOk 7706000 129769 2775 577 192 (-77651) := Fast.checkedFast (by decide +kernel)
private theorem t423971_423972 : SumOk 7706000 129769 2775 769 192 36285 := Fast.checkedFast (by decide +kernel)
private theorem t423970_423972 : SumOk 7706000 129769 2775 577 384 (-41366) := join (v:=7706000) (i:=129769) (s:=2775) (a:=577) (n:=192) (m:=192) (z:=(-77651)) (w:=36285) t423970_423971 t423971_423972
private theorem t423972_423973 : SumOk 7706000 129769 2775 961 192 (-51740) := Fast.checkedFast (by decide +kernel)
private theorem t423973_423974 : SumOk 7706000 129769 2775 1153 192 22906 := Fast.checkedFast (by decide +kernel)
private theorem t423972_423974 : SumOk 7706000 129769 2775 961 384 (-28834) := join (v:=7706000) (i:=129769) (s:=2775) (a:=961) (n:=192) (m:=192) (z:=(-51740)) (w:=22906) t423972_423973 t423973_423974
private theorem t423970_423974 : SumOk 7706000 129769 2775 577 768 (-70200) := join (v:=7706000) (i:=129769) (s:=2775) (a:=577) (n:=384) (m:=384) (z:=(-41366)) (w:=(-28834)) t423970_423972 t423972_423974
private theorem t423967_423974 : SumOk 7706000 129769 2775 1 1344 8835 := join (v:=7706000) (i:=129769) (s:=2775) (a:=1) (n:=576) (m:=768) (z:=79035) (w:=(-70200)) t423967_423970 t423970_423974
private theorem t423974_423975 : SumOk 7706000 129769 2775 1345 192 (-1025) := Fast.checkedFast (by decide +kernel)
private theorem t423975_423976 : SumOk 7706000 129769 2775 1537 192 (-13538) := Fast.checkedFast (by decide +kernel)
private theorem t423974_423976 : SumOk 7706000 129769 2775 1345 384 (-14563) := join (v:=7706000) (i:=129769) (s:=2775) (a:=1345) (n:=192) (m:=192) (z:=(-1025)) (w:=(-13538)) t423974_423975 t423975_423976
private theorem t423976_423977 : SumOk 7706000 129769 2775 1729 192 2099 := Fast.checkedFast (by decide +kernel)
private theorem t423977_423978 : SumOk 7706000 129769 2775 1921 192 5399 := Fast.checkedFast (by decide +kernel)
private theorem t423976_423978 : SumOk 7706000 129769 2775 1729 384 7498 := join (v:=7706000) (i:=129769) (s:=2775) (a:=1729) (n:=192) (m:=192) (z:=2099) (w:=5399) t423976_423977 t423977_423978
private theorem t423974_423978 : SumOk 7706000 129769 2775 1345 768 (-7065) := join (v:=7706000) (i:=129769) (s:=2775) (a:=1345) (n:=384) (m:=384) (z:=(-14563)) (w:=7498) t423974_423976 t423976_423978
private theorem t423978_423979 : SumOk 7706000 129769 2775 2113 192 903 := Fast.checkedFast (by decide +kernel)
private theorem t423979_423980 : SumOk 7706000 129769 2775 2305 192 781 := Fast.checkedFast (by decide +kernel)
private theorem t423978_423980 : SumOk 7706000 129769 2775 2113 384 1684 := join (v:=7706000) (i:=129769) (s:=2775) (a:=2113) (n:=192) (m:=192) (z:=903) (w:=781) t423978_423979 t423979_423980
private theorem t423980_423981 : SumOk 7706000 129769 2775 2497 192 (-481) := Fast.checkedFast (by decide +kernel)
private theorem t423981_423982 : SumOk 7706000 129769 2775 2689 87 (-2972) := Fast.checkedFast (by decide +kernel)
private theorem t423980_423982 : SumOk 7706000 129769 2775 2497 279 (-3453) := join (v:=7706000) (i:=129769) (s:=2775) (a:=2497) (n:=192) (m:=87) (z:=(-481)) (w:=(-2972)) t423980_423981 t423981_423982
private theorem t423978_423982 : SumOk 7706000 129769 2775 2113 663 (-1769) := join (v:=7706000) (i:=129769) (s:=2775) (a:=2113) (n:=384) (m:=279) (z:=1684) (w:=(-3453)) t423978_423980 t423980_423982
private theorem t423974_423982 : SumOk 7706000 129769 2775 1345 1431 (-8834) := join (v:=7706000) (i:=129769) (s:=2775) (a:=1345) (n:=768) (m:=663) (z:=(-7065)) (w:=(-1769)) t423974_423978 t423978_423982
private theorem t423967_423982 : SumOk 7706000 129769 2775 1 2775 1 := join (v:=7706000) (i:=129769) (s:=2775) (a:=1) (n:=1344) (m:=1431) (z:=8835) (w:=(-8834)) t423967_423974 t423974_423982
public theorem p3 : SumOk 7706000 129769 2775 1 2775 1 := t423967_423982
private theorem t423982_423983 : SumOk 7704575 129793 2775 1 192 (-105916) := Fast.checkedFast (by decide +kernel)
private theorem t423983_423984 : SumOk 7704575 129793 2775 193 192 112029 := Fast.checkedFast (by decide +kernel)
private theorem t423984_423985 : SumOk 7704575 129793 2775 385 192 72881 := Fast.checkedFast (by decide +kernel)
private theorem t423983_423985 : SumOk 7704575 129793 2775 193 384 184910 := join (v:=7704575) (i:=129793) (s:=2775) (a:=193) (n:=192) (m:=192) (z:=112029) (w:=72881) t423983_423984 t423984_423985
private theorem t423982_423985 : SumOk 7704575 129793 2775 1 576 78994 := join (v:=7704575) (i:=129793) (s:=2775) (a:=1) (n:=192) (m:=384) (z:=(-105916)) (w:=184910) t423982_423983 t423983_423985
private theorem t423985_423986 : SumOk 7704575 129793 2775 577 192 (-77642) := Fast.checkedFast (by decide +kernel)
private theorem t423986_423987 : SumOk 7704575 129793 2775 769 192 36291 := Fast.checkedFast (by decide +kernel)
private theorem t423985_423987 : SumOk 7704575 129793 2775 577 384 (-41351) := join (v:=7704575) (i:=129793) (s:=2775) (a:=577) (n:=192) (m:=192) (z:=(-77642)) (w:=36291) t423985_423986 t423986_423987
private theorem t423987_423988 : SumOk 7704575 129793 2775 961 192 (-51735) := Fast.checkedFast (by decide +kernel)
private theorem t423988_423989 : SumOk 7704575 129793 2775 1153 192 22916 := Fast.checkedFast (by decide +kernel)
private theorem t423987_423989 : SumOk 7704575 129793 2775 961 384 (-28819) := join (v:=7704575) (i:=129793) (s:=2775) (a:=961) (n:=192) (m:=192) (z:=(-51735)) (w:=22916) t423987_423988 t423988_423989
private theorem t423985_423989 : SumOk 7704575 129793 2775 577 768 (-70170) := join (v:=7704575) (i:=129793) (s:=2775) (a:=577) (n:=384) (m:=384) (z:=(-41351)) (w:=(-28819)) t423985_423987 t423987_423989
private theorem t423982_423989 : SumOk 7704575 129793 2775 1 1344 8824 := join (v:=7704575) (i:=129793) (s:=2775) (a:=1) (n:=576) (m:=768) (z:=78994) (w:=(-70170)) t423982_423985 t423985_423989
private theorem t423989_423990 : SumOk 7704575 129793 2775 1345 192 (-1020) := Fast.checkedFast (by decide +kernel)
private theorem t423990_423991 : SumOk 7704575 129793 2775 1537 192 (-13541) := Fast.checkedFast (by decide +kernel)
private theorem t423989_423991 : SumOk 7704575 129793 2775 1345 384 (-14561) := join (v:=7704575) (i:=129793) (s:=2775) (a:=1345) (n:=192) (m:=192) (z:=(-1020)) (w:=(-13541)) t423989_423990 t423990_423991
private theorem t423991_423992 : SumOk 7704575 129793 2775 1729 192 2108 := Fast.checkedFast (by decide +kernel)
private theorem t423992_423993 : SumOk 7704575 129793 2775 1921 192 5402 := Fast.checkedFast (by decide +kernel)
private theorem t423991_423993 : SumOk 7704575 129793 2775 1729 384 7510 := join (v:=7704575) (i:=129793) (s:=2775) (a:=1729) (n:=192) (m:=192) (z:=2108) (w:=5402) t423991_423992 t423992_423993
private theorem t423989_423993 : SumOk 7704575 129793 2775 1345 768 (-7051) := join (v:=7704575) (i:=129793) (s:=2775) (a:=1345) (n:=384) (m:=384) (z:=(-14561)) (w:=7510) t423989_423991 t423991_423993
private theorem t423993_423994 : SumOk 7704575 129793 2775 2113 192 920 := Fast.checkedFast (by decide +kernel)
private theorem t423994_423995 : SumOk 7704575 129793 2775 2305 192 772 := Fast.checkedFast (by decide +kernel)
private theorem t423993_423995 : SumOk 7704575 129793 2775 2113 384 1692 := join (v:=7704575) (i:=129793) (s:=2775) (a:=2113) (n:=192) (m:=192) (z:=920) (w:=772) t423993_423994 t423994_423995
private theorem t423995_423996 : SumOk 7704575 129793 2775 2497 192 (-501) := Fast.checkedFast (by decide +kernel)
private theorem t423996_423997 : SumOk 7704575 129793 2775 2689 87 (-2963) := Fast.checkedFast (by decide +kernel)
private theorem t423995_423997 : SumOk 7704575 129793 2775 2497 279 (-3464) := join (v:=7704575) (i:=129793) (s:=2775) (a:=2497) (n:=192) (m:=87) (z:=(-501)) (w:=(-2963)) t423995_423996 t423996_423997
private theorem t423993_423997 : SumOk 7704575 129793 2775 2113 663 (-1772) := join (v:=7704575) (i:=129793) (s:=2775) (a:=2113) (n:=384) (m:=279) (z:=1692) (w:=(-3464)) t423993_423995 t423995_423997
private theorem t423989_423997 : SumOk 7704575 129793 2775 1345 1431 (-8823) := join (v:=7704575) (i:=129793) (s:=2775) (a:=1345) (n:=768) (m:=663) (z:=(-7051)) (w:=(-1772)) t423989_423993 t423993_423997
private theorem t423982_423997 : SumOk 7704575 129793 2775 1 2775 1 := join (v:=7704575) (i:=129793) (s:=2775) (a:=1) (n:=1344) (m:=1431) (z:=8824) (w:=(-8823)) t423982_423989 t423989_423997
public theorem p4 : SumOk 7704575 129793 2775 1 2775 1 := t423982_423997
private theorem t423997_423998 : SumOk 7703982 129803 2775 1 192 (-105907) := Fast.checkedFast (by decide +kernel)
private theorem t423998_423999 : SumOk 7703982 129803 2775 193 192 112020 := Fast.checkedFast (by decide +kernel)
private theorem t423999_424000 : SumOk 7703982 129803 2775 385 192 72881 := Fast.checkedFast (by decide +kernel)
private theorem t423998_424000 : SumOk 7703982 129803 2775 193 384 184901 := join (v:=7703982) (i:=129803) (s:=2775) (a:=193) (n:=192) (m:=192) (z:=112020) (w:=72881) t423998_423999 t423999_424000
private theorem t423997_424000 : SumOk 7703982 129803 2775 1 576 78994 := join (v:=7703982) (i:=129803) (s:=2775) (a:=1) (n:=192) (m:=384) (z:=(-105907)) (w:=184901) t423997_423998 t423998_424000
private theorem t424000_424001 : SumOk 7703982 129803 2775 577 192 (-77635) := Fast.checkedFast (by decide +kernel)
private theorem t424001_424002 : SumOk 7703982 129803 2775 769 192 36292 := Fast.checkedFast (by decide +kernel)
private theorem t424000_424002 : SumOk 7703982 129803 2775 577 384 (-41343) := join (v:=7703982) (i:=129803) (s:=2775) (a:=577) (n:=192) (m:=192) (z:=(-77635)) (w:=36292) t424000_424001 t424001_424002
private theorem t424002_424003 : SumOk 7703982 129803 2775 961 192 (-51727) := Fast.checkedFast (by decide +kernel)
private theorem t424003_424004 : SumOk 7703982 129803 2775 1153 192 22899 := Fast.checkedFast (by decide +kernel)
private theorem t424002_424004 : SumOk 7703982 129803 2775 961 384 (-28828) := join (v:=7703982) (i:=129803) (s:=2775) (a:=961) (n:=192) (m:=192) (z:=(-51727)) (w:=22899) t424002_424003 t424003_424004
private theorem t424000_424004 : SumOk 7703982 129803 2775 577 768 (-70171) := join (v:=7703982) (i:=129803) (s:=2775) (a:=577) (n:=384) (m:=384) (z:=(-41343)) (w:=(-28828)) t424000_424002 t424002_424004
private theorem t423997_424004 : SumOk 7703982 129803 2775 1 1344 8823 := join (v:=7703982) (i:=129803) (s:=2775) (a:=1) (n:=576) (m:=768) (z:=78994) (w:=(-70171)) t423997_424000 t424000_424004
private theorem t424004_424005 : SumOk 7703982 129803 2775 1345 192 (-1012) := Fast.checkedFast (by decide +kernel)
private theorem t424005_424006 : SumOk 7703982 129803 2775 1537 192 (-13539) := Fast.checkedFast (by decide +kernel)
private theorem t424004_424006 : SumOk 7703982 129803 2775 1345 384 (-14551) := join (v:=7703982) (i:=129803) (s:=2775) (a:=1345) (n:=192) (m:=192) (z:=(-1012)) (w:=(-13539)) t424004_424005 t424005_424006
private theorem t424006_424007 : SumOk 7703982 129803 2775 1729 192 2106 := Fast.checkedFast (by decide +kernel)
private theorem t424007_424008 : SumOk 7703982 129803 2775 1921 192 5397 := Fast.checkedFast (by decide +kernel)
private theorem t424006_424008 : SumOk 7703982 129803 2775 1729 384 7503 := join (v:=7703982) (i:=129803) (s:=2775) (a:=1729) (n:=192) (m:=192) (z:=2106) (w:=5397) t424006_424007 t424007_424008
private theorem t424004_424008 : SumOk 7703982 129803 2775 1345 768 (-7048) := join (v:=7703982) (i:=129803) (s:=2775) (a:=1345) (n:=384) (m:=384) (z:=(-14551)) (w:=7503) t424004_424006 t424006_424008
private theorem t424008_424009 : SumOk 7703982 129803 2775 2113 192 917 := Fast.checkedFast (by decide +kernel)
private theorem t424009_424010 : SumOk 7703982 129803 2775 2305 192 761 := Fast.checkedFast (by decide +kernel)
private theorem t424008_424010 : SumOk 7703982 129803 2775 2113 384 1678 := join (v:=7703982) (i:=129803) (s:=2775) (a:=2113) (n:=192) (m:=192) (z:=917) (w:=761) t424008_424009 t424009_424010
private theorem t424010_424011 : SumOk 7703982 129803 2775 2497 192 (-493) := Fast.checkedFast (by decide +kernel)
private theorem t424011_424012 : SumOk 7703982 129803 2775 2689 87 (-2959) := Fast.checkedFast (by decide +kernel)
private theorem t424010_424012 : SumOk 7703982 129803 2775 2497 279 (-3452) := join (v:=7703982) (i:=129803) (s:=2775) (a:=2497) (n:=192) (m:=87) (z:=(-493)) (w:=(-2959)) t424010_424011 t424011_424012
private theorem t424008_424012 : SumOk 7703982 129803 2775 2113 663 (-1774) := join (v:=7703982) (i:=129803) (s:=2775) (a:=2113) (n:=384) (m:=279) (z:=1678) (w:=(-3452)) t424008_424010 t424010_424012
private theorem t424004_424012 : SumOk 7703982 129803 2775 1345 1431 (-8822) := join (v:=7703982) (i:=129803) (s:=2775) (a:=1345) (n:=768) (m:=663) (z:=(-7048)) (w:=(-1774)) t424004_424008 t424008_424012
private theorem t423997_424012 : SumOk 7703982 129803 2775 1 2775 1 := join (v:=7703982) (i:=129803) (s:=2775) (a:=1) (n:=1344) (m:=1431) (z:=8823) (w:=(-8822)) t423997_424004 t424004_424012
public theorem p5 : SumOk 7703982 129803 2775 1 2775 1 := t423997_424012
private theorem t424012_424013 : SumOk 7701727 129841 2775 1 192 (-105892) := Fast.checkedFast (by decide +kernel)
private theorem t424013_424014 : SumOk 7701727 129841 2775 193 192 112006 := Fast.checkedFast (by decide +kernel)
private theorem t424014_424015 : SumOk 7701727 129841 2775 385 192 72837 := Fast.checkedFast (by decide +kernel)
private theorem t424013_424015 : SumOk 7701727 129841 2775 193 384 184843 := join (v:=7701727) (i:=129841) (s:=2775) (a:=193) (n:=192) (m:=192) (z:=112006) (w:=72837) t424013_424014 t424014_424015
private theorem t424012_424015 : SumOk 7701727 129841 2775 1 576 78951 := join (v:=7701727) (i:=129841) (s:=2775) (a:=1) (n:=192) (m:=384) (z:=(-105892)) (w:=184843) t424012_424013 t424013_424015
private theorem t424015_424016 : SumOk 7701727 129841 2775 577 192 (-77610) := Fast.checkedFast (by decide +kernel)
private theorem t424016_424017 : SumOk 7701727 129841 2775 769 192 36277 := Fast.checkedFast (by decide +kernel)
private theorem t424015_424017 : SumOk 7701727 129841 2775 577 384 (-41333) := join (v:=7701727) (i:=129841) (s:=2775) (a:=577) (n:=192) (m:=192) (z:=(-77610)) (w:=36277) t424015_424016 t424016_424017
private theorem t424017_424018 : SumOk 7701727 129841 2775 961 192 (-51693) := Fast.checkedFast (by decide +kernel)
private theorem t424018_424019 : SumOk 7701727 129841 2775 1153 192 22899 := Fast.checkedFast (by decide +kernel)
private theorem t424017_424019 : SumOk 7701727 129841 2775 961 384 (-28794) := join (v:=7701727) (i:=129841) (s:=2775) (a:=961) (n:=192) (m:=192) (z:=(-51693)) (w:=22899) t424017_424018 t424018_424019
private theorem t424015_424019 : SumOk 7701727 129841 2775 577 768 (-70127) := join (v:=7701727) (i:=129841) (s:=2775) (a:=577) (n:=384) (m:=384) (z:=(-41333)) (w:=(-28794)) t424015_424017 t424017_424019
private theorem t424012_424019 : SumOk 7701727 129841 2775 1 1344 8824 := join (v:=7701727) (i:=129841) (s:=2775) (a:=1) (n:=576) (m:=768) (z:=78951) (w:=(-70127)) t424012_424015 t424015_424019
private theorem t424019_424020 : SumOk 7701727 129841 2775 1345 192 (-1010) := Fast.checkedFast (by decide +kernel)
private theorem t424020_424021 : SumOk 7701727 129841 2775 1537 192 (-13530) := Fast.checkedFast (by decide +kernel)
private theorem t424019_424021 : SumOk 7701727 129841 2775 1345 384 (-14540) := join (v:=7701727) (i:=129841) (s:=2775) (a:=1345) (n:=192) (m:=192) (z:=(-1010)) (w:=(-13530)) t424019_424020 t424020_424021
private theorem t424021_424022 : SumOk 7701727 129841 2775 1729 192 2092 := Fast.checkedFast (by decide +kernel)
private theorem t424022_424023 : SumOk 7701727 129841 2775 1921 192 5397 := Fast.checkedFast (by decide +kernel)
private theorem t424021_424023 : SumOk 7701727 129841 2775 1729 384 7489 := join (v:=7701727) (i:=129841) (s:=2775) (a:=1729) (n:=192) (m:=192) (z:=2092) (w:=5397) t424021_424022 t424022_424023
private theorem t424019_424023 : SumOk 7701727 129841 2775 1345 768 (-7051) := join (v:=7701727) (i:=129841) (s:=2775) (a:=1345) (n:=384) (m:=384) (z:=(-14540)) (w:=7489) t424019_424021 t424021_424023
private theorem t424023_424024 : SumOk 7701727 129841 2775 2113 192 938 := Fast.checkedFast (by decide +kernel)
private theorem t424024_424025 : SumOk 7701727 129841 2775 2305 192 750 := Fast.checkedFast (by decide +kernel)
private theorem t424023_424025 : SumOk 7701727 129841 2775 2113 384 1688 := join (v:=7701727) (i:=129841) (s:=2775) (a:=2113) (n:=192) (m:=192) (z:=938) (w:=750) t424023_424024 t424024_424025
private theorem t424025_424026 : SumOk 7701727 129841 2775 2497 192 (-520) := Fast.checkedFast (by decide +kernel)
private theorem t424026_424027 : SumOk 7701727 129841 2775 2689 87 (-2940) := Fast.checkedFast (by decide +kernel)
private theorem t424025_424027 : SumOk 7701727 129841 2775 2497 279 (-3460) := join (v:=7701727) (i:=129841) (s:=2775) (a:=2497) (n:=192) (m:=87) (z:=(-520)) (w:=(-2940)) t424025_424026 t424026_424027
private theorem t424023_424027 : SumOk 7701727 129841 2775 2113 663 (-1772) := join (v:=7701727) (i:=129841) (s:=2775) (a:=2113) (n:=384) (m:=279) (z:=1688) (w:=(-3460)) t424023_424025 t424025_424027
private theorem t424019_424027 : SumOk 7701727 129841 2775 1345 1431 (-8823) := join (v:=7701727) (i:=129841) (s:=2775) (a:=1345) (n:=768) (m:=663) (z:=(-7051)) (w:=(-1772)) t424019_424023 t424023_424027
private theorem t424012_424027 : SumOk 7701727 129841 2775 1 2775 1 := join (v:=7701727) (i:=129841) (s:=2775) (a:=1) (n:=1344) (m:=1431) (z:=8824) (w:=(-8823)) t424012_424019 t424019_424027
public theorem p6 : SumOk 7701727 129841 2775 1 2775 1 := t424012_424027
private theorem t424027_424028 : SumOk 7701015 129853 2775 1 192 (-105902) := Fast.checkedFast (by decide +kernel)
private theorem t424028_424029 : SumOk 7701015 129853 2775 193 192 112050 := Fast.checkedFast (by decide +kernel)
private theorem t424029_424030 : SumOk 7701015 129853 2775 385 192 72818 := Fast.checkedFast (by decide +kernel)
private theorem t424028_424030 : SumOk 7701015 129853 2775 193 384 184868 := join (v:=7701015) (i:=129853) (s:=2775) (a:=193) (n:=192) (m:=192) (z:=112050) (w:=72818) t424028_424029 t424029_424030
private theorem t424027_424030 : SumOk 7701015 129853 2775 1 576 78966 := join (v:=7701015) (i:=129853) (s:=2775) (a:=1) (n:=192) (m:=384) (z:=(-105902)) (w:=184868) t424027_424028 t424028_424030
private theorem t424030_424031 : SumOk 7701015 129853 2775 577 192 (-77607) := Fast.checkedFast (by decide +kernel)
private theorem t424031_424032 : SumOk 7701015 129853 2775 769 192 36266 := Fast.checkedFast (by decide +kernel)
private theorem t424030_424032 : SumOk 7701015 129853 2775 577 384 (-41341) := join (v:=7701015) (i:=129853) (s:=2775) (a:=577) (n:=192) (m:=192) (z:=(-77607)) (w:=36266) t424030_424031 t424031_424032
private theorem t424032_424033 : SumOk 7701015 129853 2775 961 192 (-51710) := Fast.checkedFast (by decide +kernel)
private theorem t424033_424034 : SumOk 7701015 129853 2775 1153 192 22905 := Fast.checkedFast (by decide +kernel)
private theorem t424032_424034 : SumOk 7701015 129853 2775 961 384 (-28805) := join (v:=7701015) (i:=129853) (s:=2775) (a:=961) (n:=192) (m:=192) (z:=(-51710)) (w:=22905) t424032_424033 t424033_424034
private theorem t424030_424034 : SumOk 7701015 129853 2775 577 768 (-70146) := join (v:=7701015) (i:=129853) (s:=2775) (a:=577) (n:=384) (m:=384) (z:=(-41341)) (w:=(-28805)) t424030_424032 t424032_424034
private theorem t424027_424034 : SumOk 7701015 129853 2775 1 1344 8820 := join (v:=7701015) (i:=129853) (s:=2775) (a:=1) (n:=576) (m:=768) (z:=78966) (w:=(-70146)) t424027_424030 t424030_424034
private theorem t424034_424035 : SumOk 7701015 129853 2775 1345 192 (-1018) := Fast.checkedFast (by decide +kernel)
private theorem t424035_424036 : SumOk 7701015 129853 2775 1537 192 (-13523) := Fast.checkedFast (by decide +kernel)
private theorem t424034_424036 : SumOk 7701015 129853 2775 1345 384 (-14541) := join (v:=7701015) (i:=129853) (s:=2775) (a:=1345) (n:=192) (m:=192) (z:=(-1018)) (w:=(-13523)) t424034_424035 t424035_424036
private theorem t424036_424037 : SumOk 7701015 129853 2775 1729 192 2087 := Fast.checkedFast (by decide +kernel)
private theorem t424037_424038 : SumOk 7701015 129853 2775 1921 192 5393 := Fast.checkedFast (by decide +kernel)
private theorem t424036_424038 : SumOk 7701015 129853 2775 1729 384 7480 := join (v:=7701015) (i:=129853) (s:=2775) (a:=1729) (n:=192) (m:=192) (z:=2087) (w:=5393) t424036_424037 t424037_424038
private theorem t424034_424038 : SumOk 7701015 129853 2775 1345 768 (-7061) := join (v:=7701015) (i:=129853) (s:=2775) (a:=1345) (n:=384) (m:=384) (z:=(-14541)) (w:=7480) t424034_424036 t424036_424038
private theorem t424038_424039 : SumOk 7701015 129853 2775 2113 192 952 := Fast.checkedFast (by decide +kernel)
private theorem t424039_424040 : SumOk 7701015 129853 2775 2305 192 743 := Fast.checkedFast (by decide +kernel)
private theorem t424038_424040 : SumOk 7701015 129853 2775 2113 384 1695 := join (v:=7701015) (i:=129853) (s:=2775) (a:=2113) (n:=192) (m:=192) (z:=952) (w:=743) t424038_424039 t424039_424040
private theorem t424040_424041 : SumOk 7701015 129853 2775 2497 192 (-515) := Fast.checkedFast (by decide +kernel)
private theorem t424041_424042 : SumOk 7701015 129853 2775 2689 87 (-2938) := Fast.checkedFast (by decide +kernel)
private theorem t424040_424042 : SumOk 7701015 129853 2775 2497 279 (-3453) := join (v:=7701015) (i:=129853) (s:=2775) (a:=2497) (n:=192) (m:=87) (z:=(-515)) (w:=(-2938)) t424040_424041 t424041_424042
private theorem t424038_424042 : SumOk 7701015 129853 2775 2113 663 (-1758) := join (v:=7701015) (i:=129853) (s:=2775) (a:=2113) (n:=384) (m:=279) (z:=1695) (w:=(-3453)) t424038_424040 t424040_424042
private theorem t424034_424042 : SumOk 7701015 129853 2775 1345 1431 (-8819) := join (v:=7701015) (i:=129853) (s:=2775) (a:=1345) (n:=768) (m:=663) (z:=(-7061)) (w:=(-1758)) t424034_424038 t424038_424042
private theorem t424027_424042 : SumOk 7701015 129853 2775 1 2775 1 := join (v:=7701015) (i:=129853) (s:=2775) (a:=1) (n:=1344) (m:=1431) (z:=8820) (w:=(-8819)) t424027_424034 t424034_424042
public theorem p7 : SumOk 7701015 129853 2775 1 2775 1 := t424027_424042
private theorem t424042_424043 : SumOk 7698999 129887 2774 1 192 (-105885) := Fast.checkedFast (by decide +kernel)
private theorem t424043_424044 : SumOk 7698999 129887 2774 193 192 112056 := Fast.checkedFast (by decide +kernel)
private theorem t424044_424045 : SumOk 7698999 129887 2774 385 192 72798 := Fast.checkedFast (by decide +kernel)
private theorem t424043_424045 : SumOk 7698999 129887 2774 193 384 184854 := join (v:=7698999) (i:=129887) (s:=2774) (a:=193) (n:=192) (m:=192) (z:=112056) (w:=72798) t424043_424044 t424044_424045
private theorem t424042_424045 : SumOk 7698999 129887 2774 1 576 78969 := join (v:=7698999) (i:=129887) (s:=2774) (a:=1) (n:=192) (m:=384) (z:=(-105885)) (w:=184854) t424042_424043 t424043_424045
private theorem t424045_424046 : SumOk 7698999 129887 2774 577 192 (-77594) := Fast.checkedFast (by decide +kernel)
private theorem t424046_424047 : SumOk 7698999 129887 2774 769 192 36263 := Fast.checkedFast (by decide +kernel)
private theorem t424045_424047 : SumOk 7698999 129887 2774 577 384 (-41331) := join (v:=7698999) (i:=129887) (s:=2774) (a:=577) (n:=192) (m:=192) (z:=(-77594)) (w:=36263) t424045_424046 t424046_424047
private theorem t424047_424048 : SumOk 7698999 129887 2774 961 192 (-51702) := Fast.checkedFast (by decide +kernel)
private theorem t424048_424049 : SumOk 7698999 129887 2774 1153 192 22904 := Fast.checkedFast (by decide +kernel)
private theorem t424047_424049 : SumOk 7698999 129887 2774 961 384 (-28798) := join (v:=7698999) (i:=129887) (s:=2774) (a:=961) (n:=192) (m:=192) (z:=(-51702)) (w:=22904) t424047_424048 t424048_424049
private theorem t424045_424049 : SumOk 7698999 129887 2774 577 768 (-70129) := join (v:=7698999) (i:=129887) (s:=2774) (a:=577) (n:=384) (m:=384) (z:=(-41331)) (w:=(-28798)) t424045_424047 t424047_424049
private theorem t424042_424049 : SumOk 7698999 129887 2774 1 1344 8840 := join (v:=7698999) (i:=129887) (s:=2774) (a:=1) (n:=576) (m:=768) (z:=78969) (w:=(-70129)) t424042_424045 t424045_424049
private theorem t424049_424050 : SumOk 7698999 129887 2774 1345 192 (-1022) := Fast.checkedFast (by decide +kernel)
private theorem t424050_424051 : SumOk 7698999 129887 2774 1537 192 (-13538) := Fast.checkedFast (by decide +kernel)
private theorem t424049_424051 : SumOk 7698999 129887 2774 1345 384 (-14560) := join (v:=7698999) (i:=129887) (s:=2774) (a:=1345) (n:=192) (m:=192) (z:=(-1022)) (w:=(-13538)) t424049_424050 t424050_424051
private theorem t424051_424052 : SumOk 7698999 129887 2774 1729 192 2099 := Fast.checkedFast (by decide +kernel)
private theorem t424052_424053 : SumOk 7698999 129887 2774 1921 192 5382 := Fast.checkedFast (by decide +kernel)
private theorem t424051_424053 : SumOk 7698999 129887 2774 1729 384 7481 := join (v:=7698999) (i:=129887) (s:=2774) (a:=1729) (n:=192) (m:=192) (z:=2099) (w:=5382) t424051_424052 t424052_424053
private theorem t424049_424053 : SumOk 7698999 129887 2774 1345 768 (-7079) := join (v:=7698999) (i:=129887) (s:=2774) (a:=1345) (n:=384) (m:=384) (z:=(-14560)) (w:=7481) t424049_424051 t424051_424053
private theorem t424053_424054 : SumOk 7698999 129887 2774 2113 192 965 := Fast.checkedFast (by decide +kernel)
private theorem t424054_424055 : SumOk 7698999 129887 2774 2305 192 727 := Fast.checkedFast (by decide +kernel)
private theorem t424053_424055 : SumOk 7698999 129887 2774 2113 384 1692 := join (v:=7698999) (i:=129887) (s:=2774) (a:=2113) (n:=192) (m:=192) (z:=965) (w:=727) t424053_424054 t424054_424055
private theorem t424055_424056 : SumOk 7698999 129887 2774 2497 192 (-532) := Fast.checkedFast (by decide +kernel)
private theorem t424056_424057 : SumOk 7698999 129887 2774 2689 86 (-2920) := Fast.checkedFast (by decide +kernel)
private theorem t424055_424057 : SumOk 7698999 129887 2774 2497 278 (-3452) := join (v:=7698999) (i:=129887) (s:=2774) (a:=2497) (n:=192) (m:=86) (z:=(-532)) (w:=(-2920)) t424055_424056 t424056_424057
private theorem t424053_424057 : SumOk 7698999 129887 2774 2113 662 (-1760) := join (v:=7698999) (i:=129887) (s:=2774) (a:=2113) (n:=384) (m:=278) (z:=1692) (w:=(-3452)) t424053_424055 t424055_424057
private theorem t424049_424057 : SumOk 7698999 129887 2774 1345 1430 (-8839) := join (v:=7698999) (i:=129887) (s:=2774) (a:=1345) (n:=768) (m:=662) (z:=(-7079)) (w:=(-1760)) t424049_424053 t424053_424057
private theorem t424042_424057 : SumOk 7698999 129887 2774 1 2774 1 := join (v:=7698999) (i:=129887) (s:=2774) (a:=1) (n:=1344) (m:=1430) (z:=8840) (w:=(-8839)) t424042_424049 t424049_424057
public theorem p8 : SumOk 7698999 129887 2774 1 2774 1 := t424042_424057
private theorem t424057_424058 : SumOk 7698644 129893 2774 1 192 (-105890) := Fast.checkedFast (by decide +kernel)
private theorem t424058_424059 : SumOk 7698644 129893 2774 193 192 112049 := Fast.checkedFast (by decide +kernel)
private theorem t424059_424060 : SumOk 7698644 129893 2774 385 192 72773 := Fast.checkedFast (by decide +kernel)
private theorem t424058_424060 : SumOk 7698644 129893 2774 193 384 184822 := join (v:=7698644) (i:=129893) (s:=2774) (a:=193) (n:=192) (m:=192) (z:=112049) (w:=72773) t424058_424059 t424059_424060
private theorem t424057_424060 : SumOk 7698644 129893 2774 1 576 78932 := join (v:=7698644) (i:=129893) (s:=2774) (a:=1) (n:=192) (m:=384) (z:=(-105890)) (w:=184822) t424057_424058 t424058_424060
private theorem t424060_424061 : SumOk 7698644 129893 2774 577 192 (-77586) := Fast.checkedFast (by decide +kernel)
private theorem t424061_424062 : SumOk 7698644 129893 2774 769 192 36259 := Fast.checkedFast (by decide +kernel)
private theorem t424060_424062 : SumOk 7698644 129893 2774 577 384 (-41327) := join (v:=7698644) (i:=129893) (s:=2774) (a:=577) (n:=192) (m:=192) (z:=(-77586)) (w:=36259) t424060_424061 t424061_424062
private theorem t424062_424063 : SumOk 7698644 129893 2774 961 192 (-51688) := Fast.checkedFast (by decide +kernel)
private theorem t424063_424064 : SumOk 7698644 129893 2774 1153 192 22909 := Fast.checkedFast (by decide +kernel)
private theorem t424062_424064 : SumOk 7698644 129893 2774 961 384 (-28779) := join (v:=7698644) (i:=129893) (s:=2774) (a:=961) (n:=192) (m:=192) (z:=(-51688)) (w:=22909) t424062_424063 t424063_424064
private theorem t424060_424064 : SumOk 7698644 129893 2774 577 768 (-70106) := join (v:=7698644) (i:=129893) (s:=2774) (a:=577) (n:=384) (m:=384) (z:=(-41327)) (w:=(-28779)) t424060_424062 t424062_424064
private theorem t424057_424064 : SumOk 7698644 129893 2774 1 1344 8826 := join (v:=7698644) (i:=129893) (s:=2774) (a:=1) (n:=576) (m:=768) (z:=78932) (w:=(-70106)) t424057_424060 t424060_424064
private theorem t424064_424065 : SumOk 7698644 129893 2774 1345 192 (-1014) := Fast.checkedFast (by decide +kernel)
private theorem t424065_424066 : SumOk 7698644 129893 2774 1537 192 (-13530) := Fast.checkedFast (by decide +kernel)
private theorem t424064_424066 : SumOk 7698644 129893 2774 1345 384 (-14544) := join (v:=7698644) (i:=129893) (s:=2774) (a:=1345) (n:=192) (m:=192) (z:=(-1014)) (w:=(-13530)) t424064_424065 t424065_424066
private theorem t424066_424067 : SumOk 7698644 129893 2774 1729 192 2100 := Fast.checkedFast (by decide +kernel)
private theorem t424067_424068 : SumOk 7698644 129893 2774 1921 192 5384 := Fast.checkedFast (by decide +kernel)
private theorem t424066_424068 : SumOk 7698644 129893 2774 1729 384 7484 := join (v:=7698644) (i:=129893) (s:=2774) (a:=1729) (n:=192) (m:=192) (z:=2100) (w:=5384) t424066_424067 t424067_424068
private theorem t424064_424068 : SumOk 7698644 129893 2774 1345 768 (-7060) := join (v:=7698644) (i:=129893) (s:=2774) (a:=1345) (n:=384) (m:=384) (z:=(-14544)) (w:=7484) t424064_424066 t424066_424068
private theorem t424068_424069 : SumOk 7698644 129893 2774 2113 192 966 := Fast.checkedFast (by decide +kernel)
private theorem t424069_424070 : SumOk 7698644 129893 2774 2305 192 724 := Fast.checkedFast (by decide +kernel)
private theorem t424068_424070 : SumOk 7698644 129893 2774 2113 384 1690 := join (v:=7698644) (i:=129893) (s:=2774) (a:=2113) (n:=192) (m:=192) (z:=966) (w:=724) t424068_424069 t424069_424070
private theorem t424070_424071 : SumOk 7698644 129893 2774 2497 192 (-538) := Fast.checkedFast (by decide +kernel)
private theorem t424071_424072 : SumOk 7698644 129893 2774 2689 86 (-2917) := Fast.checkedFast (by decide +kernel)
private theorem t424070_424072 : SumOk 7698644 129893 2774 2497 278 (-3455) := join (v:=7698644) (i:=129893) (s:=2774) (a:=2497) (n:=192) (m:=86) (z:=(-538)) (w:=(-2917)) t424070_424071 t424071_424072
private theorem t424068_424072 : SumOk 7698644 129893 2774 2113 662 (-1765) := join (v:=7698644) (i:=129893) (s:=2774) (a:=2113) (n:=384) (m:=278) (z:=1690) (w:=(-3455)) t424068_424070 t424070_424072
private theorem t424064_424072 : SumOk 7698644 129893 2774 1345 1430 (-8825) := join (v:=7698644) (i:=129893) (s:=2774) (a:=1345) (n:=768) (m:=662) (z:=(-7060)) (w:=(-1765)) t424064_424068 t424068_424072
private theorem t424057_424072 : SumOk 7698644 129893 2774 1 2774 1 := join (v:=7698644) (i:=129893) (s:=2774) (a:=1) (n:=1344) (m:=1430) (z:=8826) (w:=(-8825)) t424057_424064 t424064_424072
public theorem p9 : SumOk 7698644 129893 2774 1 2774 1 := t424057_424072
private theorem t424072_424073 : SumOk 7698170 129901 2774 1 192 (-105906) := Fast.checkedFast (by decide +kernel)
private theorem t424073_424074 : SumOk 7698170 129901 2774 193 192 112074 := Fast.checkedFast (by decide +kernel)
private theorem t424074_424075 : SumOk 7698170 129901 2774 385 192 72776 := Fast.checkedFast (by decide +kernel)
private theorem t424073_424075 : SumOk 7698170 129901 2774 193 384 184850 := join (v:=7698170) (i:=129901) (s:=2774) (a:=193) (n:=192) (m:=192) (z:=112074) (w:=72776) t424073_424074 t424074_424075
private theorem t424072_424075 : SumOk 7698170 129901 2774 1 576 78944 := join (v:=7698170) (i:=129901) (s:=2774) (a:=1) (n:=192) (m:=384) (z:=(-105906)) (w:=184850) t424072_424073 t424073_424075
private theorem t424075_424076 : SumOk 7698170 129901 2774 577 192 (-77583) := Fast.checkedFast (by decide +kernel)
private theorem t424076_424077 : SumOk 7698170 129901 2774 769 192 36252 := Fast.checkedFast (by decide +kernel)
private theorem t424075_424077 : SumOk 7698170 129901 2774 577 384 (-41331) := join (v:=7698170) (i:=129901) (s:=2774) (a:=577) (n:=192) (m:=192) (z:=(-77583)) (w:=36252) t424075_424076 t424076_424077
private theorem t424077_424078 : SumOk 7698170 129901 2774 961 192 (-51693) := Fast.checkedFast (by decide +kernel)
private theorem t424078_424079 : SumOk 7698170 129901 2774 1153 192 22899 := Fast.checkedFast (by decide +kernel)
private theorem t424077_424079 : SumOk 7698170 129901 2774 961 384 (-28794) := join (v:=7698170) (i:=129901) (s:=2774) (a:=961) (n:=192) (m:=192) (z:=(-51693)) (w:=22899) t424077_424078 t424078_424079
private theorem t424075_424079 : SumOk 7698170 129901 2774 577 768 (-70125) := join (v:=7698170) (i:=129901) (s:=2774) (a:=577) (n:=384) (m:=384) (z:=(-41331)) (w:=(-28794)) t424075_424077 t424077_424079
private theorem t424072_424079 : SumOk 7698170 129901 2774 1 1344 8819 := join (v:=7698170) (i:=129901) (s:=2774) (a:=1) (n:=576) (m:=768) (z:=78944) (w:=(-70125)) t424072_424075 t424075_424079
private theorem t424079_424080 : SumOk 7698170 129901 2774 1345 192 (-1008) := Fast.checkedFast (by decide +kernel)
private theorem t424080_424081 : SumOk 7698170 129901 2774 1537 192 (-13531) := Fast.checkedFast (by decide +kernel)
private theorem t424079_424081 : SumOk 7698170 129901 2774 1345 384 (-14539) := join (v:=7698170) (i:=129901) (s:=2774) (a:=1345) (n:=192) (m:=192) (z:=(-1008)) (w:=(-13531)) t424079_424080 t424080_424081
private theorem t424081_424082 : SumOk 7698170 129901 2774 1729 192 2093 := Fast.checkedFast (by decide +kernel)
private theorem t424082_424083 : SumOk 7698170 129901 2774 1921 192 5387 := Fast.checkedFast (by decide +kernel)
private theorem t424081_424083 : SumOk 7698170 129901 2774 1729 384 7480 := join (v:=7698170) (i:=129901) (s:=2774) (a:=1729) (n:=192) (m:=192) (z:=2093) (w:=5387) t424081_424082 t424082_424083
private theorem t424079_424083 : SumOk 7698170 129901 2774 1345 768 (-7059) := join (v:=7698170) (i:=129901) (s:=2774) (a:=1345) (n:=384) (m:=384) (z:=(-14539)) (w:=7480) t424079_424081 t424081_424083
private theorem t424083_424084 : SumOk 7698170 129901 2774 2113 192 965 := Fast.checkedFast (by decide +kernel)
private theorem t424084_424085 : SumOk 7698170 129901 2774 2305 192 728 := Fast.checkedFast (by decide +kernel)
private theorem t424083_424085 : SumOk 7698170 129901 2774 2113 384 1693 := join (v:=7698170) (i:=129901) (s:=2774) (a:=2113) (n:=192) (m:=192) (z:=965) (w:=728) t424083_424084 t424084_424085
private theorem t424085_424086 : SumOk 7698170 129901 2774 2497 192 (-536) := Fast.checkedFast (by decide +kernel)
private theorem t424086_424087 : SumOk 7698170 129901 2774 2689 86 (-2916) := Fast.checkedFast (by decide +kernel)
private theorem t424085_424087 : SumOk 7698170 129901 2774 2497 278 (-3452) := join (v:=7698170) (i:=129901) (s:=2774) (a:=2497) (n:=192) (m:=86) (z:=(-536)) (w:=(-2916)) t424085_424086 t424086_424087
private theorem t424083_424087 : SumOk 7698170 129901 2774 2113 662 (-1759) := join (v:=7698170) (i:=129901) (s:=2774) (a:=2113) (n:=384) (m:=278) (z:=1693) (w:=(-3452)) t424083_424085 t424085_424087
private theorem t424079_424087 : SumOk 7698170 129901 2774 1345 1430 (-8818) := join (v:=7698170) (i:=129901) (s:=2774) (a:=1345) (n:=768) (m:=662) (z:=(-7059)) (w:=(-1759)) t424079_424083 t424083_424087
private theorem t424072_424087 : SumOk 7698170 129901 2774 1 2774 1 := join (v:=7698170) (i:=129901) (s:=2774) (a:=1) (n:=1344) (m:=1430) (z:=8819) (w:=(-8818)) t424072_424079 t424079_424087
public theorem p10 : SumOk 7698170 129901 2774 1 2774 1 := t424072_424087
private theorem t424087_424088 : SumOk 7697222 129917 2774 1 192 (-105869) := Fast.checkedFast (by decide +kernel)
private theorem t424088_424089 : SumOk 7697222 129917 2774 193 192 112022 := Fast.checkedFast (by decide +kernel)
private theorem t424089_424090 : SumOk 7697222 129917 2774 385 192 72776 := Fast.checkedFast (by decide +kernel)
private theorem t424088_424090 : SumOk 7697222 129917 2774 193 384 184798 := join (v:=7697222) (i:=129917) (s:=2774) (a:=193) (n:=192) (m:=192) (z:=112022) (w:=72776) t424088_424089 t424089_424090
private theorem t424087_424090 : SumOk 7697222 129917 2774 1 576 78929 := join (v:=7697222) (i:=129917) (s:=2774) (a:=1) (n:=192) (m:=384) (z:=(-105869)) (w:=184798) t424087_424088 t424088_424090
private theorem t424090_424091 : SumOk 7697222 129917 2774 577 192 (-77577) := Fast.checkedFast (by decide +kernel)
private theorem t424091_424092 : SumOk 7697222 129917 2774 769 192 36244 := Fast.checkedFast (by decide +kernel)
private theorem t424090_424092 : SumOk 7697222 129917 2774 577 384 (-41333) := join (v:=7697222) (i:=129917) (s:=2774) (a:=577) (n:=192) (m:=192) (z:=(-77577)) (w:=36244) t424090_424091 t424091_424092
private theorem t424092_424093 : SumOk 7697222 129917 2774 961 192 (-51689) := Fast.checkedFast (by decide +kernel)
private theorem t424093_424094 : SumOk 7697222 129917 2774 1153 192 22908 := Fast.checkedFast (by decide +kernel)
private theorem t424092_424094 : SumOk 7697222 129917 2774 961 384 (-28781) := join (v:=7697222) (i:=129917) (s:=2774) (a:=961) (n:=192) (m:=192) (z:=(-51689)) (w:=22908) t424092_424093 t424093_424094
private theorem t424090_424094 : SumOk 7697222 129917 2774 577 768 (-70114) := join (v:=7697222) (i:=129917) (s:=2774) (a:=577) (n:=384) (m:=384) (z:=(-41333)) (w:=(-28781)) t424090_424092 t424092_424094
private theorem t424087_424094 : SumOk 7697222 129917 2774 1 1344 8815 := join (v:=7697222) (i:=129917) (s:=2774) (a:=1) (n:=576) (m:=768) (z:=78929) (w:=(-70114)) t424087_424090 t424090_424094
private theorem t424094_424095 : SumOk 7697222 129917 2774 1345 192 (-1014) := Fast.checkedFast (by decide +kernel)
private theorem t424095_424096 : SumOk 7697222 129917 2774 1537 192 (-13524) := Fast.checkedFast (by decide +kernel)
private theorem t424094_424096 : SumOk 7697222 129917 2774 1345 384 (-14538) := join (v:=7697222) (i:=129917) (s:=2774) (a:=1345) (n:=192) (m:=192) (z:=(-1014)) (w:=(-13524)) t424094_424095 t424095_424096
private theorem t424096_424097 : SumOk 7697222 129917 2774 1729 192 2082 := Fast.checkedFast (by decide +kernel)
private theorem t424097_424098 : SumOk 7697222 129917 2774 1921 192 5391 := Fast.checkedFast (by decide +kernel)
private theorem t424096_424098 : SumOk 7697222 129917 2774 1729 384 7473 := join (v:=7697222) (i:=129917) (s:=2774) (a:=1729) (n:=192) (m:=192) (z:=2082) (w:=5391) t424096_424097 t424097_424098
private theorem t424094_424098 : SumOk 7697222 129917 2774 1345 768 (-7065) := join (v:=7697222) (i:=129917) (s:=2774) (a:=1345) (n:=384) (m:=384) (z:=(-14538)) (w:=7473) t424094_424096 t424096_424098
private theorem t424098_424099 : SumOk 7697222 129917 2774 2113 192 979 := Fast.checkedFast (by decide +kernel)
private theorem t424099_424100 : SumOk 7697222 129917 2774 2305 192 711 := Fast.checkedFast (by decide +kernel)
private theorem t424098_424100 : SumOk 7697222 129917 2774 2113 384 1690 := join (v:=7697222) (i:=129917) (s:=2774) (a:=2113) (n:=192) (m:=192) (z:=979) (w:=711) t424098_424099 t424099_424100
private theorem t424100_424101 : SumOk 7697222 129917 2774 2497 192 (-537) := Fast.checkedFast (by decide +kernel)
private theorem t424101_424102 : SumOk 7697222 129917 2774 2689 86 (-2902) := Fast.checkedFast (by decide +kernel)
private theorem t424100_424102 : SumOk 7697222 129917 2774 2497 278 (-3439) := join (v:=7697222) (i:=129917) (s:=2774) (a:=2497) (n:=192) (m:=86) (z:=(-537)) (w:=(-2902)) t424100_424101 t424101_424102
private theorem t424098_424102 : SumOk 7697222 129917 2774 2113 662 (-1749) := join (v:=7697222) (i:=129917) (s:=2774) (a:=2113) (n:=384) (m:=278) (z:=1690) (w:=(-3439)) t424098_424100 t424100_424102
private theorem t424094_424102 : SumOk 7697222 129917 2774 1345 1430 (-8814) := join (v:=7697222) (i:=129917) (s:=2774) (a:=1345) (n:=768) (m:=662) (z:=(-7065)) (w:=(-1749)) t424094_424098 t424098_424102
private theorem t424087_424102 : SumOk 7697222 129917 2774 1 2774 1 := join (v:=7697222) (i:=129917) (s:=2774) (a:=1) (n:=1344) (m:=1430) (z:=8815) (w:=(-8814)) t424087_424094 t424094_424102
public theorem p11 : SumOk 7697222 129917 2774 1 2774 1 := t424087_424102
private theorem t424102_424103 : SumOk 7697103 129919 2774 1 192 (-105854) := Fast.checkedFast (by decide +kernel)
private theorem t424103_424104 : SumOk 7697103 129919 2774 193 192 112009 := Fast.checkedFast (by decide +kernel)
private theorem t424104_424105 : SumOk 7697103 129919 2774 385 192 72765 := Fast.checkedFast (by decide +kernel)
private theorem t424103_424105 : SumOk 7697103 129919 2774 193 384 184774 := join (v:=7697103) (i:=129919) (s:=2774) (a:=193) (n:=192) (m:=192) (z:=112009) (w:=72765) t424103_424104 t424104_424105
private theorem t424102_424105 : SumOk 7697103 129919 2774 1 576 78920 := join (v:=7697103) (i:=129919) (s:=2774) (a:=1) (n:=192) (m:=384) (z:=(-105854)) (w:=184774) t424102_424103 t424103_424105
private theorem t424105_424106 : SumOk 7697103 129919 2774 577 192 (-77574) := Fast.checkedFast (by decide +kernel)
private theorem t424106_424107 : SumOk 7697103 129919 2774 769 192 36255 := Fast.checkedFast (by decide +kernel)
private theorem t424105_424107 : SumOk 7697103 129919 2774 577 384 (-41319) := join (v:=7697103) (i:=129919) (s:=2774) (a:=577) (n:=192) (m:=192) (z:=(-77574)) (w:=36255) t424105_424106 t424106_424107
private theorem t424107_424108 : SumOk 7697103 129919 2774 961 192 (-51690) := Fast.checkedFast (by decide +kernel)
private theorem t424108_424109 : SumOk 7697103 129919 2774 1153 192 22907 := Fast.checkedFast (by decide +kernel)
private theorem t424107_424109 : SumOk 7697103 129919 2774 961 384 (-28783) := join (v:=7697103) (i:=129919) (s:=2774) (a:=961) (n:=192) (m:=192) (z:=(-51690)) (w:=22907) t424107_424108 t424108_424109
private theorem t424105_424109 : SumOk 7697103 129919 2774 577 768 (-70102) := join (v:=7697103) (i:=129919) (s:=2774) (a:=577) (n:=384) (m:=384) (z:=(-41319)) (w:=(-28783)) t424105_424107 t424107_424109
private theorem t424102_424109 : SumOk 7697103 129919 2774 1 1344 8818 := join (v:=7697103) (i:=129919) (s:=2774) (a:=1) (n:=576) (m:=768) (z:=78920) (w:=(-70102)) t424102_424105 t424105_424109
private theorem t424109_424110 : SumOk 7697103 129919 2774 1345 192 (-1014) := Fast.checkedFast (by decide +kernel)
private theorem t424110_424111 : SumOk 7697103 129919 2774 1537 192 (-13525) := Fast.checkedFast (by decide +kernel)
private theorem t424109_424111 : SumOk 7697103 129919 2774 1345 384 (-14539) := join (v:=7697103) (i:=129919) (s:=2774) (a:=1345) (n:=192) (m:=192) (z:=(-1014)) (w:=(-13525)) t424109_424110 t424110_424111
private theorem t424111_424112 : SumOk 7697103 129919 2774 1729 192 2076 := Fast.checkedFast (by decide +kernel)
private theorem t424112_424113 : SumOk 7697103 129919 2774 1921 192 5391 := Fast.checkedFast (by decide +kernel)
private theorem t424111_424113 : SumOk 7697103 129919 2774 1729 384 7467 := join (v:=7697103) (i:=129919) (s:=2774) (a:=1729) (n:=192) (m:=192) (z:=2076) (w:=5391) t424111_424112 t424112_424113
private theorem t424109_424113 : SumOk 7697103 129919 2774 1345 768 (-7072) := join (v:=7697103) (i:=129919) (s:=2774) (a:=1345) (n:=384) (m:=384) (z:=(-14539)) (w:=7467) t424109_424111 t424111_424113
private theorem t424113_424114 : SumOk 7697103 129919 2774 2113 192 981 := Fast.checkedFast (by decide +kernel)
private theorem t424114_424115 : SumOk 7697103 129919 2774 2305 192 709 := Fast.checkedFast (by decide +kernel)
private theorem t424113_424115 : SumOk 7697103 129919 2774 2113 384 1690 := join (v:=7697103) (i:=129919) (s:=2774) (a:=2113) (n:=192) (m:=192) (z:=981) (w:=709) t424113_424114 t424114_424115
private theorem t424115_424116 : SumOk 7697103 129919 2774 2497 192 (-536) := Fast.checkedFast (by decide +kernel)
private theorem t424116_424117 : SumOk 7697103 129919 2774 2689 86 (-2899) := Fast.checkedFast (by decide +kernel)
private theorem t424115_424117 : SumOk 7697103 129919 2774 2497 278 (-3435) := join (v:=7697103) (i:=129919) (s:=2774) (a:=2497) (n:=192) (m:=86) (z:=(-536)) (w:=(-2899)) t424115_424116 t424116_424117
private theorem t424113_424117 : SumOk 7697103 129919 2774 2113 662 (-1745) := join (v:=7697103) (i:=129919) (s:=2774) (a:=2113) (n:=384) (m:=278) (z:=1690) (w:=(-3435)) t424113_424115 t424115_424117
private theorem t424109_424117 : SumOk 7697103 129919 2774 1345 1430 (-8817) := join (v:=7697103) (i:=129919) (s:=2774) (a:=1345) (n:=768) (m:=662) (z:=(-7072)) (w:=(-1745)) t424109_424113 t424113_424117
private theorem t424102_424117 : SumOk 7697103 129919 2774 1 2774 1 := join (v:=7697103) (i:=129919) (s:=2774) (a:=1) (n:=1344) (m:=1430) (z:=8818) (w:=(-8817)) t424102_424109 t424109_424117
public theorem p12 : SumOk 7697103 129919 2774 1 2774 1 := t424102_424117
private theorem t424117_424118 : SumOk 7696037 129937 2774 1 192 (-105839) := Fast.checkedFast (by decide +kernel)
private theorem t424118_424119 : SumOk 7696037 129937 2774 193 192 111990 := Fast.checkedFast (by decide +kernel)
private theorem t424119_424120 : SumOk 7696037 129937 2774 385 192 72743 := Fast.checkedFast (by decide +kernel)
private theorem t424118_424120 : SumOk 7696037 129937 2774 193 384 184733 := join (v:=7696037) (i:=129937) (s:=2774) (a:=193) (n:=192) (m:=192) (z:=111990) (w:=72743) t424118_424119 t424119_424120
private theorem t424117_424120 : SumOk 7696037 129937 2774 1 576 78894 := join (v:=7696037) (i:=129937) (s:=2774) (a:=1) (n:=192) (m:=384) (z:=(-105839)) (w:=184733) t424117_424118 t424118_424120
private theorem t424120_424121 : SumOk 7696037 129937 2774 577 192 (-77559) := Fast.checkedFast (by decide +kernel)
private theorem t424121_424122 : SumOk 7696037 129937 2774 769 192 36257 := Fast.checkedFast (by decide +kernel)
private theorem t424120_424122 : SumOk 7696037 129937 2774 577 384 (-41302) := join (v:=7696037) (i:=129937) (s:=2774) (a:=577) (n:=192) (m:=192) (z:=(-77559)) (w:=36257) t424120_424121 t424121_424122
private theorem t424122_424123 : SumOk 7696037 129937 2774 961 192 (-51668) := Fast.checkedFast (by decide +kernel)
private theorem t424123_424124 : SumOk 7696037 129937 2774 1153 192 22914 := Fast.checkedFast (by decide +kernel)
private theorem t424122_424124 : SumOk 7696037 129937 2774 961 384 (-28754) := join (v:=7696037) (i:=129937) (s:=2774) (a:=961) (n:=192) (m:=192) (z:=(-51668)) (w:=22914) t424122_424123 t424123_424124
private theorem t424120_424124 : SumOk 7696037 129937 2774 577 768 (-70056) := join (v:=7696037) (i:=129937) (s:=2774) (a:=577) (n:=384) (m:=384) (z:=(-41302)) (w:=(-28754)) t424120_424122 t424122_424124
private theorem t424117_424124 : SumOk 7696037 129937 2774 1 1344 8838 := join (v:=7696037) (i:=129937) (s:=2774) (a:=1) (n:=576) (m:=768) (z:=78894) (w:=(-70056)) t424117_424120 t424120_424124
private theorem t424124_424125 : SumOk 7696037 129937 2774 1345 192 (-1014) := Fast.checkedFast (by decide +kernel)
private theorem t424125_424126 : SumOk 7696037 129937 2774 1537 192 (-13525) := Fast.checkedFast (by decide +kernel)
private theorem t424124_424126 : SumOk 7696037 129937 2774 1345 384 (-14539) := join (v:=7696037) (i:=129937) (s:=2774) (a:=1345) (n:=192) (m:=192) (z:=(-1014)) (w:=(-13525)) t424124_424125 t424125_424126
private theorem t424126_424127 : SumOk 7696037 129937 2774 1729 192 2095 := Fast.checkedFast (by decide +kernel)
private theorem t424127_424128 : SumOk 7696037 129937 2774 1921 192 5378 := Fast.checkedFast (by decide +kernel)
private theorem t424126_424128 : SumOk 7696037 129937 2774 1729 384 7473 := join (v:=7696037) (i:=129937) (s:=2774) (a:=1729) (n:=192) (m:=192) (z:=2095) (w:=5378) t424126_424127 t424127_424128
private theorem t424124_424128 : SumOk 7696037 129937 2774 1345 768 (-7066) := join (v:=7696037) (i:=129937) (s:=2774) (a:=1345) (n:=384) (m:=384) (z:=(-14539)) (w:=7473) t424124_424126 t424126_424128
private theorem t424128_424129 : SumOk 7696037 129937 2774 2113 192 978 := Fast.checkedFast (by decide +kernel)
private theorem t424129_424130 : SumOk 7696037 129937 2774 2305 192 705 := Fast.checkedFast (by decide +kernel)
private theorem t424128_424130 : SumOk 7696037 129937 2774 2113 384 1683 := join (v:=7696037) (i:=129937) (s:=2774) (a:=2113) (n:=192) (m:=192) (z:=978) (w:=705) t424128_424129 t424129_424130
private theorem t424130_424131 : SumOk 7696037 129937 2774 2497 192 (-556) := Fast.checkedFast (by decide +kernel)
private theorem t424131_424132 : SumOk 7696037 129937 2774 2689 86 (-2898) := Fast.checkedFast (by decide +kernel)
private theorem t424130_424132 : SumOk 7696037 129937 2774 2497 278 (-3454) := join (v:=7696037) (i:=129937) (s:=2774) (a:=2497) (n:=192) (m:=86) (z:=(-556)) (w:=(-2898)) t424130_424131 t424131_424132
private theorem t424128_424132 : SumOk 7696037 129937 2774 2113 662 (-1771) := join (v:=7696037) (i:=129937) (s:=2774) (a:=2113) (n:=384) (m:=278) (z:=1683) (w:=(-3454)) t424128_424130 t424130_424132
private theorem t424124_424132 : SumOk 7696037 129937 2774 1345 1430 (-8837) := join (v:=7696037) (i:=129937) (s:=2774) (a:=1345) (n:=768) (m:=662) (z:=(-7066)) (w:=(-1771)) t424124_424128 t424128_424132
private theorem t424117_424132 : SumOk 7696037 129937 2774 1 2774 1 := join (v:=7696037) (i:=129937) (s:=2774) (a:=1) (n:=1344) (m:=1430) (z:=8838) (w:=(-8837)) t424117_424124 t424124_424132
public theorem p13 : SumOk 7696037 129937 2774 1 2774 1 := t424117_424132
private theorem t424132_424133 : SumOk 7695089 129953 2774 1 192 (-105806) := Fast.checkedFast (by decide +kernel)
private theorem t424133_424134 : SumOk 7695089 129953 2774 193 192 111975 := Fast.checkedFast (by decide +kernel)
private theorem t424134_424135 : SumOk 7695089 129953 2774 385 192 72722 := Fast.checkedFast (by decide +kernel)
private theorem t424133_424135 : SumOk 7695089 129953 2774 193 384 184697 := join (v:=7695089) (i:=129953) (s:=2774) (a:=193) (n:=192) (m:=192) (z:=111975) (w:=72722) t424133_424134 t424134_424135
private theorem t424132_424135 : SumOk 7695089 129953 2774 1 576 78891 := join (v:=7695089) (i:=129953) (s:=2774) (a:=1) (n:=192) (m:=384) (z:=(-105806)) (w:=184697) t424132_424133 t424133_424135
private theorem t424135_424136 : SumOk 7695089 129953 2774 577 192 (-77539) := Fast.checkedFast (by decide +kernel)
private theorem t424136_424137 : SumOk 7695089 129953 2774 769 192 36259 := Fast.checkedFast (by decide +kernel)
private theorem t424135_424137 : SumOk 7695089 129953 2774 577 384 (-41280) := join (v:=7695089) (i:=129953) (s:=2774) (a:=577) (n:=192) (m:=192) (z:=(-77539)) (w:=36259) t424135_424136 t424136_424137
private theorem t424137_424138 : SumOk 7695089 129953 2774 961 192 (-51661) := Fast.checkedFast (by decide +kernel)
private theorem t424138_424139 : SumOk 7695089 129953 2774 1153 192 22888 := Fast.checkedFast (by decide +kernel)
private theorem t424137_424139 : SumOk 7695089 129953 2774 961 384 (-28773) := join (v:=7695089) (i:=129953) (s:=2774) (a:=961) (n:=192) (m:=192) (z:=(-51661)) (w:=22888) t424137_424138 t424138_424139
private theorem t424135_424139 : SumOk 7695089 129953 2774 577 768 (-70053) := join (v:=7695089) (i:=129953) (s:=2774) (a:=577) (n:=384) (m:=384) (z:=(-41280)) (w:=(-28773)) t424135_424137 t424137_424139
private theorem t424132_424139 : SumOk 7695089 129953 2774 1 1344 8838 := join (v:=7695089) (i:=129953) (s:=2774) (a:=1) (n:=576) (m:=768) (z:=78891) (w:=(-70053)) t424132_424135 t424135_424139
private theorem t424139_424140 : SumOk 7695089 129953 2774 1345 192 (-1016) := Fast.checkedFast (by decide +kernel)
private theorem t424140_424141 : SumOk 7695089 129953 2774 1537 192 (-13543) := Fast.checkedFast (by decide +kernel)
private theorem t424139_424141 : SumOk 7695089 129953 2774 1345 384 (-14559) := join (v:=7695089) (i:=129953) (s:=2774) (a:=1345) (n:=192) (m:=192) (z:=(-1016)) (w:=(-13543)) t424139_424140 t424140_424141
private theorem t424141_424142 : SumOk 7695089 129953 2774 1729 192 2089 := Fast.checkedFast (by decide +kernel)
private theorem t424142_424143 : SumOk 7695089 129953 2774 1921 192 5373 := Fast.checkedFast (by decide +kernel)
private theorem t424141_424143 : SumOk 7695089 129953 2774 1729 384 7462 := join (v:=7695089) (i:=129953) (s:=2774) (a:=1729) (n:=192) (m:=192) (z:=2089) (w:=5373) t424141_424142 t424142_424143
private theorem t424139_424143 : SumOk 7695089 129953 2774 1345 768 (-7097) := join (v:=7695089) (i:=129953) (s:=2774) (a:=1345) (n:=384) (m:=384) (z:=(-14559)) (w:=7462) t424139_424141 t424141_424143
private theorem t424143_424144 : SumOk 7695089 129953 2774 2113 192 997 := Fast.checkedFast (by decide +kernel)
private theorem t424144_424145 : SumOk 7695089 129953 2774 2305 192 709 := Fast.checkedFast (by decide +kernel)
private theorem t424143_424145 : SumOk 7695089 129953 2774 2113 384 1706 := join (v:=7695089) (i:=129953) (s:=2774) (a:=2113) (n:=192) (m:=192) (z:=997) (w:=709) t424143_424144 t424144_424145
private theorem t424145_424146 : SumOk 7695089 129953 2774 2497 192 (-552) := Fast.checkedFast (by decide +kernel)
private theorem t424146_424147 : SumOk 7695089 129953 2774 2689 86 (-2894) := Fast.checkedFast (by decide +kernel)
private theorem t424145_424147 : SumOk 7695089 129953 2774 2497 278 (-3446) := join (v:=7695089) (i:=129953) (s:=2774) (a:=2497) (n:=192) (m:=86) (z:=(-552)) (w:=(-2894)) t424145_424146 t424146_424147
private theorem t424143_424147 : SumOk 7695089 129953 2774 2113 662 (-1740) := join (v:=7695089) (i:=129953) (s:=2774) (a:=2113) (n:=384) (m:=278) (z:=1706) (w:=(-3446)) t424143_424145 t424145_424147
private theorem t424139_424147 : SumOk 7695089 129953 2774 1345 1430 (-8837) := join (v:=7695089) (i:=129953) (s:=2774) (a:=1345) (n:=768) (m:=662) (z:=(-7097)) (w:=(-1740)) t424139_424143 t424143_424147
private theorem t424132_424147 : SumOk 7695089 129953 2774 1 2774 1 := join (v:=7695089) (i:=129953) (s:=2774) (a:=1) (n:=1344) (m:=1430) (z:=8838) (w:=(-8837)) t424132_424139 t424139_424147
public theorem p14 : SumOk 7695089 129953 2774 1 2774 1 := t424132_424147
private theorem t424147_424148 : SumOk 7694734 129959 2773 1 192 (-105809) := Fast.checkedFast (by decide +kernel)
private theorem t424148_424149 : SumOk 7694734 129959 2773 193 192 111964 := Fast.checkedFast (by decide +kernel)
private theorem t424149_424150 : SumOk 7694734 129959 2773 385 192 72722 := Fast.checkedFast (by decide +kernel)
private theorem t424148_424150 : SumOk 7694734 129959 2773 193 384 184686 := join (v:=7694734) (i:=129959) (s:=2773) (a:=193) (n:=192) (m:=192) (z:=111964) (w:=72722) t424148_424149 t424149_424150
private theorem t424147_424150 : SumOk 7694734 129959 2773 1 576 78877 := join (v:=7694734) (i:=129959) (s:=2773) (a:=1) (n:=192) (m:=384) (z:=(-105809)) (w:=184686) t424147_424148 t424148_424150
private theorem t424150_424151 : SumOk 7694734 129959 2773 577 192 (-77549) := Fast.checkedFast (by decide +kernel)
private theorem t424151_424152 : SumOk 7694734 129959 2773 769 192 36268 := Fast.checkedFast (by decide +kernel)
private theorem t424150_424152 : SumOk 7694734 129959 2773 577 384 (-41281) := join (v:=7694734) (i:=129959) (s:=2773) (a:=577) (n:=192) (m:=192) (z:=(-77549)) (w:=36268) t424150_424151 t424151_424152
private theorem t424152_424153 : SumOk 7694734 129959 2773 961 192 (-51662) := Fast.checkedFast (by decide +kernel)
private theorem t424153_424154 : SumOk 7694734 129959 2773 1153 192 22900 := Fast.checkedFast (by decide +kernel)
private theorem t424152_424154 : SumOk 7694734 129959 2773 961 384 (-28762) := join (v:=7694734) (i:=129959) (s:=2773) (a:=961) (n:=192) (m:=192) (z:=(-51662)) (w:=22900) t424152_424153 t424153_424154
private theorem t424150_424154 : SumOk 7694734 129959 2773 577 768 (-70043) := join (v:=7694734) (i:=129959) (s:=2773) (a:=577) (n:=384) (m:=384) (z:=(-41281)) (w:=(-28762)) t424150_424152 t424152_424154
private theorem t424147_424154 : SumOk 7694734 129959 2773 1 1344 8834 := join (v:=7694734) (i:=129959) (s:=2773) (a:=1) (n:=576) (m:=768) (z:=78877) (w:=(-70043)) t424147_424150 t424150_424154
private theorem t424154_424155 : SumOk 7694734 129959 2773 1345 192 (-1022) := Fast.checkedFast (by decide +kernel)
private theorem t424155_424156 : SumOk 7694734 129959 2773 1537 192 (-13540) := Fast.checkedFast (by decide +kernel)
private theorem t424154_424156 : SumOk 7694734 129959 2773 1345 384 (-14562) := join (v:=7694734) (i:=129959) (s:=2773) (a:=1345) (n:=192) (m:=192) (z:=(-1022)) (w:=(-13540)) t424154_424155 t424155_424156
private theorem t424156_424157 : SumOk 7694734 129959 2773 1729 192 2097 := Fast.checkedFast (by decide +kernel)
private theorem t424157_424158 : SumOk 7694734 129959 2773 1921 192 5380 := Fast.checkedFast (by decide +kernel)
private theorem t424156_424158 : SumOk 7694734 129959 2773 1729 384 7477 := join (v:=7694734) (i:=129959) (s:=2773) (a:=1729) (n:=192) (m:=192) (z:=2097) (w:=5380) t424156_424157 t424157_424158
private theorem t424154_424158 : SumOk 7694734 129959 2773 1345 768 (-7085) := join (v:=7694734) (i:=129959) (s:=2773) (a:=1345) (n:=384) (m:=384) (z:=(-14562)) (w:=7477) t424154_424156 t424156_424158
private theorem t424158_424159 : SumOk 7694734 129959 2773 2113 192 998 := Fast.checkedFast (by decide +kernel)
private theorem t424159_424160 : SumOk 7694734 129959 2773 2305 192 693 := Fast.checkedFast (by decide +kernel)
private theorem t424158_424160 : SumOk 7694734 129959 2773 2113 384 1691 := join (v:=7694734) (i:=129959) (s:=2773) (a:=2113) (n:=192) (m:=192) (z:=998) (w:=693) t424158_424159 t424159_424160
private theorem t424160_424161 : SumOk 7694734 129959 2773 2497 192 (-552) := Fast.checkedFast (by decide +kernel)
private theorem t424161_424162 : SumOk 7694734 129959 2773 2689 85 (-2887) := Fast.checkedFast (by decide +kernel)
private theorem t424160_424162 : SumOk 7694734 129959 2773 2497 277 (-3439) := join (v:=7694734) (i:=129959) (s:=2773) (a:=2497) (n:=192) (m:=85) (z:=(-552)) (w:=(-2887)) t424160_424161 t424161_424162
private theorem t424158_424162 : SumOk 7694734 129959 2773 2113 661 (-1748) := join (v:=7694734) (i:=129959) (s:=2773) (a:=2113) (n:=384) (m:=277) (z:=1691) (w:=(-3439)) t424158_424160 t424160_424162
private theorem t424154_424162 : SumOk 7694734 129959 2773 1345 1429 (-8833) := join (v:=7694734) (i:=129959) (s:=2773) (a:=1345) (n:=768) (m:=661) (z:=(-7085)) (w:=(-1748)) t424154_424158 t424158_424162
private theorem t424147_424162 : SumOk 7694734 129959 2773 1 2773 1 := join (v:=7694734) (i:=129959) (s:=2773) (a:=1) (n:=1344) (m:=1429) (z:=8834) (w:=(-8833)) t424147_424154 t424154_424162
public theorem p15 : SumOk 7694734 129959 2773 1 2773 1 := t424147_424162
private theorem t424162_424163 : SumOk 7694260 129967 2773 1 192 (-105802) := Fast.checkedFast (by decide +kernel)
private theorem t424163_424164 : SumOk 7694260 129967 2773 193 192 111941 := Fast.checkedFast (by decide +kernel)
private theorem t424164_424165 : SumOk 7694260 129967 2773 385 192 72721 := Fast.checkedFast (by decide +kernel)
private theorem t424163_424165 : SumOk 7694260 129967 2773 193 384 184662 := join (v:=7694260) (i:=129967) (s:=2773) (a:=193) (n:=192) (m:=192) (z:=111941) (w:=72721) t424163_424164 t424164_424165
private theorem t424162_424165 : SumOk 7694260 129967 2773 1 576 78860 := join (v:=7694260) (i:=129967) (s:=2773) (a:=1) (n:=192) (m:=384) (z:=(-105802)) (w:=184662) t424162_424163 t424163_424165
private theorem t424165_424166 : SumOk 7694260 129967 2773 577 192 (-77533) := Fast.checkedFast (by decide +kernel)
private theorem t424166_424167 : SumOk 7694260 129967 2773 769 192 36256 := Fast.checkedFast (by decide +kernel)
private theorem t424165_424167 : SumOk 7694260 129967 2773 577 384 (-41277) := join (v:=7694260) (i:=129967) (s:=2773) (a:=577) (n:=192) (m:=192) (z:=(-77533)) (w:=36256) t424165_424166 t424166_424167
private theorem t424167_424168 : SumOk 7694260 129967 2773 961 192 (-51654) := Fast.checkedFast (by decide +kernel)
private theorem t424168_424169 : SumOk 7694260 129967 2773 1153 192 22890 := Fast.checkedFast (by decide +kernel)
private theorem t424167_424169 : SumOk 7694260 129967 2773 961 384 (-28764) := join (v:=7694260) (i:=129967) (s:=2773) (a:=961) (n:=192) (m:=192) (z:=(-51654)) (w:=22890) t424167_424168 t424168_424169
private theorem t424165_424169 : SumOk 7694260 129967 2773 577 768 (-70041) := join (v:=7694260) (i:=129967) (s:=2773) (a:=577) (n:=384) (m:=384) (z:=(-41277)) (w:=(-28764)) t424165_424167 t424167_424169
private theorem t424162_424169 : SumOk 7694260 129967 2773 1 1344 8819 := join (v:=7694260) (i:=129967) (s:=2773) (a:=1) (n:=576) (m:=768) (z:=78860) (w:=(-70041)) t424162_424165 t424165_424169
private theorem t424169_424170 : SumOk 7694260 129967 2773 1345 192 (-1022) := Fast.checkedFast (by decide +kernel)
private theorem t424170_424171 : SumOk 7694260 129967 2773 1537 192 (-13532) := Fast.checkedFast (by decide +kernel)
private theorem t424169_424171 : SumOk 7694260 129967 2773 1345 384 (-14554) := join (v:=7694260) (i:=129967) (s:=2773) (a:=1345) (n:=192) (m:=192) (z:=(-1022)) (w:=(-13532)) t424169_424170 t424170_424171
private theorem t424171_424172 : SumOk 7694260 129967 2773 1729 192 2092 := Fast.checkedFast (by decide +kernel)
private theorem t424172_424173 : SumOk 7694260 129967 2773 1921 192 5389 := Fast.checkedFast (by decide +kernel)
private theorem t424171_424173 : SumOk 7694260 129967 2773 1729 384 7481 := join (v:=7694260) (i:=129967) (s:=2773) (a:=1729) (n:=192) (m:=192) (z:=2092) (w:=5389) t424171_424172 t424172_424173
private theorem t424169_424173 : SumOk 7694260 129967 2773 1345 768 (-7073) := join (v:=7694260) (i:=129967) (s:=2773) (a:=1345) (n:=384) (m:=384) (z:=(-14554)) (w:=7481) t424169_424171 t424171_424173
private theorem t424173_424174 : SumOk 7694260 129967 2773 2113 192 998 := Fast.checkedFast (by decide +kernel)
private theorem t424174_424175 : SumOk 7694260 129967 2773 2305 192 692 := Fast.checkedFast (by decide +kernel)
private theorem t424173_424175 : SumOk 7694260 129967 2773 2113 384 1690 := join (v:=7694260) (i:=129967) (s:=2773) (a:=2113) (n:=192) (m:=192) (z:=998) (w:=692) t424173_424174 t424174_424175
private theorem t424175_424176 : SumOk 7694260 129967 2773 2497 192 (-558) := Fast.checkedFast (by decide +kernel)
private theorem t424176_424177 : SumOk 7694260 129967 2773 2689 85 (-2877) := Fast.checkedFast (by decide +kernel)
private theorem t424175_424177 : SumOk 7694260 129967 2773 2497 277 (-3435) := join (v:=7694260) (i:=129967) (s:=2773) (a:=2497) (n:=192) (m:=85) (z:=(-558)) (w:=(-2877)) t424175_424176 t424176_424177
private theorem t424173_424177 : SumOk 7694260 129967 2773 2113 661 (-1745) := join (v:=7694260) (i:=129967) (s:=2773) (a:=2113) (n:=384) (m:=277) (z:=1690) (w:=(-3435)) t424173_424175 t424175_424177
private theorem t424169_424177 : SumOk 7694260 129967 2773 1345 1429 (-8818) := join (v:=7694260) (i:=129967) (s:=2773) (a:=1345) (n:=768) (m:=661) (z:=(-7073)) (w:=(-1745)) t424169_424173 t424173_424177
private theorem t424162_424177 : SumOk 7694260 129967 2773 1 2773 1 := join (v:=7694260) (i:=129967) (s:=2773) (a:=1) (n:=1344) (m:=1429) (z:=8819) (w:=(-8818)) t424162_424169 t424169_424177
public theorem p16 : SumOk 7694260 129967 2773 1 2773 1 := t424162_424177
private theorem t424177_424178 : SumOk 7694024 129971 2773 1 192 (-105807) := Fast.checkedFast (by decide +kernel)
private theorem t424178_424179 : SumOk 7694024 129971 2773 193 192 111951 := Fast.checkedFast (by decide +kernel)
private theorem t424179_424180 : SumOk 7694024 129971 2773 385 192 72721 := Fast.checkedFast (by decide +kernel)
private theorem t424178_424180 : SumOk 7694024 129971 2773 193 384 184672 := join (v:=7694024) (i:=129971) (s:=2773) (a:=193) (n:=192) (m:=192) (z:=111951) (w:=72721) t424178_424179 t424179_424180
private theorem t424177_424180 : SumOk 7694024 129971 2773 1 576 78865 := join (v:=7694024) (i:=129971) (s:=2773) (a:=1) (n:=192) (m:=384) (z:=(-105807)) (w:=184672) t424177_424178 t424178_424180
private theorem t424180_424181 : SumOk 7694024 129971 2773 577 192 (-77535) := Fast.checkedFast (by decide +kernel)
private theorem t424181_424182 : SumOk 7694024 129971 2773 769 192 36256 := Fast.checkedFast (by decide +kernel)
private theorem t424180_424182 : SumOk 7694024 129971 2773 577 384 (-41279) := join (v:=7694024) (i:=129971) (s:=2773) (a:=577) (n:=192) (m:=192) (z:=(-77535)) (w:=36256) t424180_424181 t424181_424182
private theorem t424182_424183 : SumOk 7694024 129971 2773 961 192 (-51655) := Fast.checkedFast (by decide +kernel)
private theorem t424183_424184 : SumOk 7694024 129971 2773 1153 192 22892 := Fast.checkedFast (by decide +kernel)
private theorem t424182_424184 : SumOk 7694024 129971 2773 961 384 (-28763) := join (v:=7694024) (i:=129971) (s:=2773) (a:=961) (n:=192) (m:=192) (z:=(-51655)) (w:=22892) t424182_424183 t424183_424184
private theorem t424180_424184 : SumOk 7694024 129971 2773 577 768 (-70042) := join (v:=7694024) (i:=129971) (s:=2773) (a:=577) (n:=384) (m:=384) (z:=(-41279)) (w:=(-28763)) t424180_424182 t424182_424184
private theorem t424177_424184 : SumOk 7694024 129971 2773 1 1344 8823 := join (v:=7694024) (i:=129971) (s:=2773) (a:=1) (n:=576) (m:=768) (z:=78865) (w:=(-70042)) t424177_424180 t424180_424184
private theorem t424184_424185 : SumOk 7694024 129971 2773 1345 192 (-1027) := Fast.checkedFast (by decide +kernel)
private theorem t424185_424186 : SumOk 7694024 129971 2773 1537 192 (-13535) := Fast.checkedFast (by decide +kernel)
private theorem t424184_424186 : SumOk 7694024 129971 2773 1345 384 (-14562) := join (v:=7694024) (i:=129971) (s:=2773) (a:=1345) (n:=192) (m:=192) (z:=(-1027)) (w:=(-13535)) t424184_424185 t424185_424186
private theorem t424186_424187 : SumOk 7694024 129971 2773 1729 192 2091 := Fast.checkedFast (by decide +kernel)
private theorem t424187_424188 : SumOk 7694024 129971 2773 1921 192 5388 := Fast.checkedFast (by decide +kernel)
private theorem t424186_424188 : SumOk 7694024 129971 2773 1729 384 7479 := join (v:=7694024) (i:=129971) (s:=2773) (a:=1729) (n:=192) (m:=192) (z:=2091) (w:=5388) t424186_424187 t424187_424188
private theorem t424184_424188 : SumOk 7694024 129971 2773 1345 768 (-7083) := join (v:=7694024) (i:=129971) (s:=2773) (a:=1345) (n:=384) (m:=384) (z:=(-14562)) (w:=7479) t424184_424186 t424186_424188
private theorem t424188_424189 : SumOk 7694024 129971 2773 2113 192 1003 := Fast.checkedFast (by decide +kernel)
private theorem t424189_424190 : SumOk 7694024 129971 2773 2305 192 686 := Fast.checkedFast (by decide +kernel)
private theorem t424188_424190 : SumOk 7694024 129971 2773 2113 384 1689 := join (v:=7694024) (i:=129971) (s:=2773) (a:=2113) (n:=192) (m:=192) (z:=1003) (w:=686) t424188_424189 t424189_424190
private theorem t424190_424191 : SumOk 7694024 129971 2773 2497 192 (-554) := Fast.checkedFast (by decide +kernel)
private theorem t424191_424192 : SumOk 7694024 129971 2773 2689 85 (-2874) := Fast.checkedFast (by decide +kernel)
private theorem t424190_424192 : SumOk 7694024 129971 2773 2497 277 (-3428) := join (v:=7694024) (i:=129971) (s:=2773) (a:=2497) (n:=192) (m:=85) (z:=(-554)) (w:=(-2874)) t424190_424191 t424191_424192
private theorem t424188_424192 : SumOk 7694024 129971 2773 2113 661 (-1739) := join (v:=7694024) (i:=129971) (s:=2773) (a:=2113) (n:=384) (m:=277) (z:=1689) (w:=(-3428)) t424188_424190 t424190_424192
private theorem t424184_424192 : SumOk 7694024 129971 2773 1345 1429 (-8822) := join (v:=7694024) (i:=129971) (s:=2773) (a:=1345) (n:=768) (m:=661) (z:=(-7083)) (w:=(-1739)) t424184_424188 t424188_424192
private theorem t424177_424192 : SumOk 7694024 129971 2773 1 2773 1 := join (v:=7694024) (i:=129971) (s:=2773) (a:=1) (n:=1344) (m:=1429) (z:=8823) (w:=(-8822)) t424177_424184 t424184_424192
public theorem p17 : SumOk 7694024 129971 2773 1 2773 1 := t424177_424192
private theorem t424192_424193 : SumOk 7692130 130003 2773 1 192 (-105718) := Fast.checkedFast (by decide +kernel)
private theorem t424193_424194 : SumOk 7692130 130003 2773 193 192 111879 := Fast.checkedFast (by decide +kernel)
private theorem t424194_424195 : SumOk 7692130 130003 2773 385 192 72710 := Fast.checkedFast (by decide +kernel)
private theorem t424193_424195 : SumOk 7692130 130003 2773 193 384 184589 := join (v:=7692130) (i:=130003) (s:=2773) (a:=193) (n:=192) (m:=192) (z:=111879) (w:=72710) t424193_424194 t424194_424195
private theorem t424192_424195 : SumOk 7692130 130003 2773 1 576 78871 := join (v:=7692130) (i:=130003) (s:=2773) (a:=1) (n:=192) (m:=384) (z:=(-105718)) (w:=184589) t424192_424193 t424193_424195
private theorem t424195_424196 : SumOk 7692130 130003 2773 577 192 (-77523) := Fast.checkedFast (by decide +kernel)
private theorem t424196_424197 : SumOk 7692130 130003 2773 769 192 36243 := Fast.checkedFast (by decide +kernel)
private theorem t424195_424197 : SumOk 7692130 130003 2773 577 384 (-41280) := join (v:=7692130) (i:=130003) (s:=2773) (a:=577) (n:=192) (m:=192) (z:=(-77523)) (w:=36243) t424195_424196 t424196_424197
private theorem t424197_424198 : SumOk 7692130 130003 2773 961 192 (-51646) := Fast.checkedFast (by decide +kernel)
private theorem t424198_424199 : SumOk 7692130 130003 2773 1153 192 22892 := Fast.checkedFast (by decide +kernel)
private theorem t424197_424199 : SumOk 7692130 130003 2773 961 384 (-28754) := join (v:=7692130) (i:=130003) (s:=2773) (a:=961) (n:=192) (m:=192) (z:=(-51646)) (w:=22892) t424197_424198 t424198_424199
private theorem t424195_424199 : SumOk 7692130 130003 2773 577 768 (-70034) := join (v:=7692130) (i:=130003) (s:=2773) (a:=577) (n:=384) (m:=384) (z:=(-41280)) (w:=(-28754)) t424195_424197 t424197_424199
private theorem t424192_424199 : SumOk 7692130 130003 2773 1 1344 8837 := join (v:=7692130) (i:=130003) (s:=2773) (a:=1) (n:=576) (m:=768) (z:=78871) (w:=(-70034)) t424192_424195 t424195_424199
private theorem t424199_424200 : SumOk 7692130 130003 2773 1345 192 (-1012) := Fast.checkedFast (by decide +kernel)
private theorem t424200_424201 : SumOk 7692130 130003 2773 1537 192 (-13526) := Fast.checkedFast (by decide +kernel)
private theorem t424199_424201 : SumOk 7692130 130003 2773 1345 384 (-14538) := join (v:=7692130) (i:=130003) (s:=2773) (a:=1345) (n:=192) (m:=192) (z:=(-1012)) (w:=(-13526)) t424199_424200 t424200_424201
private theorem t424201_424202 : SumOk 7692130 130003 2773 1729 192 2081 := Fast.checkedFast (by decide +kernel)
private theorem t424202_424203 : SumOk 7692130 130003 2773 1921 192 5379 := Fast.checkedFast (by decide +kernel)
private theorem t424201_424203 : SumOk 7692130 130003 2773 1729 384 7460 := join (v:=7692130) (i:=130003) (s:=2773) (a:=1729) (n:=192) (m:=192) (z:=2081) (w:=5379) t424201_424202 t424202_424203
private theorem t424199_424203 : SumOk 7692130 130003 2773 1345 768 (-7078) := join (v:=7692130) (i:=130003) (s:=2773) (a:=1345) (n:=384) (m:=384) (z:=(-14538)) (w:=7460) t424199_424201 t424201_424203
private theorem t424203_424204 : SumOk 7692130 130003 2773 2113 192 1013 := Fast.checkedFast (by decide +kernel)
private theorem t424204_424205 : SumOk 7692130 130003 2773 2305 192 676 := Fast.checkedFast (by decide +kernel)
private theorem t424203_424205 : SumOk 7692130 130003 2773 2113 384 1689 := join (v:=7692130) (i:=130003) (s:=2773) (a:=2113) (n:=192) (m:=192) (z:=1013) (w:=676) t424203_424204 t424204_424205
private theorem t424205_424206 : SumOk 7692130 130003 2773 2497 192 (-579) := Fast.checkedFast (by decide +kernel)
private theorem t424206_424207 : SumOk 7692130 130003 2773 2689 85 (-2868) := Fast.checkedFast (by decide +kernel)
private theorem t424205_424207 : SumOk 7692130 130003 2773 2497 277 (-3447) := join (v:=7692130) (i:=130003) (s:=2773) (a:=2497) (n:=192) (m:=85) (z:=(-579)) (w:=(-2868)) t424205_424206 t424206_424207
private theorem t424203_424207 : SumOk 7692130 130003 2773 2113 661 (-1758) := join (v:=7692130) (i:=130003) (s:=2773) (a:=2113) (n:=384) (m:=277) (z:=1689) (w:=(-3447)) t424203_424205 t424205_424207
private theorem t424199_424207 : SumOk 7692130 130003 2773 1345 1429 (-8836) := join (v:=7692130) (i:=130003) (s:=2773) (a:=1345) (n:=768) (m:=661) (z:=(-7078)) (w:=(-1758)) t424199_424203 t424203_424207
private theorem t424192_424207 : SumOk 7692130 130003 2773 1 2773 1 := join (v:=7692130) (i:=130003) (s:=2773) (a:=1) (n:=1344) (m:=1429) (z:=8837) (w:=(-8836)) t424192_424199 t424199_424207
public theorem p18 : SumOk 7692130 130003 2773 1 2773 1 := t424192_424207
private theorem t424207_424208 : SumOk 7691065 130021 2773 1 192 (-105743) := Fast.checkedFast (by decide +kernel)
private theorem t424208_424209 : SumOk 7691065 130021 2773 193 192 111882 := Fast.checkedFast (by decide +kernel)
private theorem t424209_424210 : SumOk 7691065 130021 2773 385 192 72701 := Fast.checkedFast (by decide +kernel)
private theorem t424208_424210 : SumOk 7691065 130021 2773 193 384 184583 := join (v:=7691065) (i:=130021) (s:=2773) (a:=193) (n:=192) (m:=192) (z:=111882) (w:=72701) t424208_424209 t424209_424210
private theorem t424207_424210 : SumOk 7691065 130021 2773 1 576 78840 := join (v:=7691065) (i:=130021) (s:=2773) (a:=1) (n:=192) (m:=384) (z:=(-105743)) (w:=184583) t424207_424208 t424208_424210
private theorem t424210_424211 : SumOk 7691065 130021 2773 577 192 (-77526) := Fast.checkedFast (by decide +kernel)
private theorem t424211_424212 : SumOk 7691065 130021 2773 769 192 36220 := Fast.checkedFast (by decide +kernel)
private theorem t424210_424212 : SumOk 7691065 130021 2773 577 384 (-41306) := join (v:=7691065) (i:=130021) (s:=2773) (a:=577) (n:=192) (m:=192) (z:=(-77526)) (w:=36220) t424210_424211 t424211_424212
private theorem t424212_424213 : SumOk 7691065 130021 2773 961 192 (-51643) := Fast.checkedFast (by decide +kernel)
private theorem t424213_424214 : SumOk 7691065 130021 2773 1153 192 22900 := Fast.checkedFast (by decide +kernel)
private theorem t424212_424214 : SumOk 7691065 130021 2773 961 384 (-28743) := join (v:=7691065) (i:=130021) (s:=2773) (a:=961) (n:=192) (m:=192) (z:=(-51643)) (w:=22900) t424212_424213 t424213_424214
private theorem t424210_424214 : SumOk 7691065 130021 2773 577 768 (-70049) := join (v:=7691065) (i:=130021) (s:=2773) (a:=577) (n:=384) (m:=384) (z:=(-41306)) (w:=(-28743)) t424210_424212 t424212_424214
private theorem t424207_424214 : SumOk 7691065 130021 2773 1 1344 8791 := join (v:=7691065) (i:=130021) (s:=2773) (a:=1) (n:=576) (m:=768) (z:=78840) (w:=(-70049)) t424207_424210 t424210_424214
private theorem t424214_424215 : SumOk 7691065 130021 2773 1345 192 (-1011) := Fast.checkedFast (by decide +kernel)
private theorem t424215_424216 : SumOk 7691065 130021 2773 1537 192 (-13513) := Fast.checkedFast (by decide +kernel)
private theorem t424214_424216 : SumOk 7691065 130021 2773 1345 384 (-14524) := join (v:=7691065) (i:=130021) (s:=2773) (a:=1345) (n:=192) (m:=192) (z:=(-1011)) (w:=(-13513)) t424214_424215 t424215_424216
private theorem t424216_424217 : SumOk 7691065 130021 2773 1729 192 2086 := Fast.checkedFast (by decide +kernel)
private theorem t424217_424218 : SumOk 7691065 130021 2773 1921 192 5373 := Fast.checkedFast (by decide +kernel)
private theorem t424216_424218 : SumOk 7691065 130021 2773 1729 384 7459 := join (v:=7691065) (i:=130021) (s:=2773) (a:=1729) (n:=192) (m:=192) (z:=2086) (w:=5373) t424216_424217 t424217_424218
private theorem t424214_424218 : SumOk 7691065 130021 2773 1345 768 (-7065) := join (v:=7691065) (i:=130021) (s:=2773) (a:=1345) (n:=384) (m:=384) (z:=(-14524)) (w:=7459) t424214_424216 t424216_424218
private theorem t424218_424219 : SumOk 7691065 130021 2773 2113 192 1024 := Fast.checkedFast (by decide +kernel)
private theorem t424219_424220 : SumOk 7691065 130021 2773 2305 192 675 := Fast.checkedFast (by decide +kernel)
private theorem t424218_424220 : SumOk 7691065 130021 2773 2113 384 1699 := join (v:=7691065) (i:=130021) (s:=2773) (a:=2113) (n:=192) (m:=192) (z:=1024) (w:=675) t424218_424219 t424219_424220
private theorem t424220_424221 : SumOk 7691065 130021 2773 2497 192 (-577) := Fast.checkedFast (by decide +kernel)
private theorem t424221_424222 : SumOk 7691065 130021 2773 2689 85 (-2847) := Fast.checkedFast (by decide +kernel)
private theorem t424220_424222 : SumOk 7691065 130021 2773 2497 277 (-3424) := join (v:=7691065) (i:=130021) (s:=2773) (a:=2497) (n:=192) (m:=85) (z:=(-577)) (w:=(-2847)) t424220_424221 t424221_424222
private theorem t424218_424222 : SumOk 7691065 130021 2773 2113 661 (-1725) := join (v:=7691065) (i:=130021) (s:=2773) (a:=2113) (n:=384) (m:=277) (z:=1699) (w:=(-3424)) t424218_424220 t424220_424222
private theorem t424214_424222 : SumOk 7691065 130021 2773 1345 1429 (-8790) := join (v:=7691065) (i:=130021) (s:=2773) (a:=1345) (n:=768) (m:=661) (z:=(-7065)) (w:=(-1725)) t424214_424218 t424218_424222
private theorem t424207_424222 : SumOk 7691065 130021 2773 1 2773 1 := join (v:=7691065) (i:=130021) (s:=2773) (a:=1) (n:=1344) (m:=1429) (z:=8791) (w:=(-8790)) t424207_424214 t424214_424222
public theorem p19 : SumOk 7691065 130021 2773 1 2773 1 := t424207_424222
private theorem t424222_424223 : SumOk 7690710 130027 2773 1 192 (-105751) := Fast.checkedFast (by decide +kernel)
private theorem t424223_424224 : SumOk 7690710 130027 2773 193 192 111892 := Fast.checkedFast (by decide +kernel)
private theorem t424224_424225 : SumOk 7690710 130027 2773 385 192 72703 := Fast.checkedFast (by decide +kernel)
private theorem t424223_424225 : SumOk 7690710 130027 2773 193 384 184595 := join (v:=7690710) (i:=130027) (s:=2773) (a:=193) (n:=192) (m:=192) (z:=111892) (w:=72703) t424223_424224 t424224_424225
private theorem t424222_424225 : SumOk 7690710 130027 2773 1 576 78844 := join (v:=7690710) (i:=130027) (s:=2773) (a:=1) (n:=192) (m:=384) (z:=(-105751)) (w:=184595) t424222_424223 t424223_424225
private theorem t424225_424226 : SumOk 7690710 130027 2773 577 192 (-77516) := Fast.checkedFast (by decide +kernel)
private theorem t424226_424227 : SumOk 7690710 130027 2773 769 192 36232 := Fast.checkedFast (by decide +kernel)
private theorem t424225_424227 : SumOk 7690710 130027 2773 577 384 (-41284) := join (v:=7690710) (i:=130027) (s:=2773) (a:=577) (n:=192) (m:=192) (z:=(-77516)) (w:=36232) t424225_424226 t424226_424227
private theorem t424227_424228 : SumOk 7690710 130027 2773 961 192 (-51646) := Fast.checkedFast (by decide +kernel)
private theorem t424228_424229 : SumOk 7690710 130027 2773 1153 192 22895 := Fast.checkedFast (by decide +kernel)
private theorem t424227_424229 : SumOk 7690710 130027 2773 961 384 (-28751) := join (v:=7690710) (i:=130027) (s:=2773) (a:=961) (n:=192) (m:=192) (z:=(-51646)) (w:=22895) t424227_424228 t424228_424229
private theorem t424225_424229 : SumOk 7690710 130027 2773 577 768 (-70035) := join (v:=7690710) (i:=130027) (s:=2773) (a:=577) (n:=384) (m:=384) (z:=(-41284)) (w:=(-28751)) t424225_424227 t424227_424229
private theorem t424222_424229 : SumOk 7690710 130027 2773 1 1344 8809 := join (v:=7690710) (i:=130027) (s:=2773) (a:=1) (n:=576) (m:=768) (z:=78844) (w:=(-70035)) t424222_424225 t424225_424229
private theorem t424229_424230 : SumOk 7690710 130027 2773 1345 192 (-1009) := Fast.checkedFast (by decide +kernel)
private theorem t424230_424231 : SumOk 7690710 130027 2773 1537 192 (-13533) := Fast.checkedFast (by decide +kernel)
private theorem t424229_424231 : SumOk 7690710 130027 2773 1345 384 (-14542) := join (v:=7690710) (i:=130027) (s:=2773) (a:=1345) (n:=192) (m:=192) (z:=(-1009)) (w:=(-13533)) t424229_424230 t424230_424231
private theorem t424231_424232 : SumOk 7690710 130027 2773 1729 192 2085 := Fast.checkedFast (by decide +kernel)
private theorem t424232_424233 : SumOk 7690710 130027 2773 1921 192 5377 := Fast.checkedFast (by decide +kernel)
private theorem t424231_424233 : SumOk 7690710 130027 2773 1729 384 7462 := join (v:=7690710) (i:=130027) (s:=2773) (a:=1729) (n:=192) (m:=192) (z:=2085) (w:=5377) t424231_424232 t424232_424233
private theorem t424229_424233 : SumOk 7690710 130027 2773 1345 768 (-7080) := join (v:=7690710) (i:=130027) (s:=2773) (a:=1345) (n:=384) (m:=384) (z:=(-14542)) (w:=7462) t424229_424231 t424231_424233
private theorem t424233_424234 : SumOk 7690710 130027 2773 2113 192 1030 := Fast.checkedFast (by decide +kernel)
private theorem t424234_424235 : SumOk 7690710 130027 2773 2305 192 677 := Fast.checkedFast (by decide +kernel)
private theorem t424233_424235 : SumOk 7690710 130027 2773 2113 384 1707 := join (v:=7690710) (i:=130027) (s:=2773) (a:=2113) (n:=192) (m:=192) (z:=1030) (w:=677) t424233_424234 t424234_424235
private theorem t424235_424236 : SumOk 7690710 130027 2773 2497 192 (-585) := Fast.checkedFast (by decide +kernel)
private theorem t424236_424237 : SumOk 7690710 130027 2773 2689 85 (-2850) := Fast.checkedFast (by decide +kernel)
private theorem t424235_424237 : SumOk 7690710 130027 2773 2497 277 (-3435) := join (v:=7690710) (i:=130027) (s:=2773) (a:=2497) (n:=192) (m:=85) (z:=(-585)) (w:=(-2850)) t424235_424236 t424236_424237
private theorem t424233_424237 : SumOk 7690710 130027 2773 2113 661 (-1728) := join (v:=7690710) (i:=130027) (s:=2773) (a:=2113) (n:=384) (m:=277) (z:=1707) (w:=(-3435)) t424233_424235 t424235_424237
private theorem t424229_424237 : SumOk 7690710 130027 2773 1345 1429 (-8808) := join (v:=7690710) (i:=130027) (s:=2773) (a:=1345) (n:=768) (m:=661) (z:=(-7080)) (w:=(-1728)) t424229_424233 t424233_424237
private theorem t424222_424237 : SumOk 7690710 130027 2773 1 2773 1 := join (v:=7690710) (i:=130027) (s:=2773) (a:=1) (n:=1344) (m:=1429) (z:=8809) (w:=(-8808)) t424222_424229 t424229_424237
public theorem p20 : SumOk 7690710 130027 2773 1 2773 1 := t424222_424237
private theorem t424237_424238 : SumOk 7689764 130043 2773 1 192 (-105706) := Fast.checkedFast (by decide +kernel)
private theorem t424238_424239 : SumOk 7689764 130043 2773 193 192 111846 := Fast.checkedFast (by decide +kernel)
private theorem t424239_424240 : SumOk 7689764 130043 2773 385 192 72709 := Fast.checkedFast (by decide +kernel)
private theorem t424238_424240 : SumOk 7689764 130043 2773 193 384 184555 := join (v:=7689764) (i:=130043) (s:=2773) (a:=193) (n:=192) (m:=192) (z:=111846) (w:=72709) t424238_424239 t424239_424240
private theorem t424237_424240 : SumOk 7689764 130043 2773 1 576 78849 := join (v:=7689764) (i:=130043) (s:=2773) (a:=1) (n:=192) (m:=384) (z:=(-105706)) (w:=184555) t424237_424238 t424238_424240
private theorem t424240_424241 : SumOk 7689764 130043 2773 577 192 (-77493) := Fast.checkedFast (by decide +kernel)
private theorem t424241_424242 : SumOk 7689764 130043 2773 769 192 36235 := Fast.checkedFast (by decide +kernel)
private theorem t424240_424242 : SumOk 7689764 130043 2773 577 384 (-41258) := join (v:=7689764) (i:=130043) (s:=2773) (a:=577) (n:=192) (m:=192) (z:=(-77493)) (w:=36235) t424240_424241 t424241_424242
private theorem t424242_424243 : SumOk 7689764 130043 2773 961 192 (-51640) := Fast.checkedFast (by decide +kernel)
private theorem t424243_424244 : SumOk 7689764 130043 2773 1153 192 22906 := Fast.checkedFast (by decide +kernel)
private theorem t424242_424244 : SumOk 7689764 130043 2773 961 384 (-28734) := join (v:=7689764) (i:=130043) (s:=2773) (a:=961) (n:=192) (m:=192) (z:=(-51640)) (w:=22906) t424242_424243 t424243_424244
private theorem t424240_424244 : SumOk 7689764 130043 2773 577 768 (-69992) := join (v:=7689764) (i:=130043) (s:=2773) (a:=577) (n:=384) (m:=384) (z:=(-41258)) (w:=(-28734)) t424240_424242 t424242_424244
private theorem t424237_424244 : SumOk 7689764 130043 2773 1 1344 8857 := join (v:=7689764) (i:=130043) (s:=2773) (a:=1) (n:=576) (m:=768) (z:=78849) (w:=(-69992)) t424237_424240 t424240_424244
private theorem t424244_424245 : SumOk 7689764 130043 2773 1345 192 (-1023) := Fast.checkedFast (by decide +kernel)
private theorem t424245_424246 : SumOk 7689764 130043 2773 1537 192 (-13536) := Fast.checkedFast (by decide +kernel)
private theorem t424244_424246 : SumOk 7689764 130043 2773 1345 384 (-14559) := join (v:=7689764) (i:=130043) (s:=2773) (a:=1345) (n:=192) (m:=192) (z:=(-1023)) (w:=(-13536)) t424244_424245 t424245_424246
private theorem t424246_424247 : SumOk 7689764 130043 2773 1729 192 2075 := Fast.checkedFast (by decide +kernel)
private theorem t424247_424248 : SumOk 7689764 130043 2773 1921 192 5380 := Fast.checkedFast (by decide +kernel)
private theorem t424246_424248 : SumOk 7689764 130043 2773 1729 384 7455 := join (v:=7689764) (i:=130043) (s:=2773) (a:=1729) (n:=192) (m:=192) (z:=2075) (w:=5380) t424246_424247 t424247_424248
private theorem t424244_424248 : SumOk 7689764 130043 2773 1345 768 (-7104) := join (v:=7689764) (i:=130043) (s:=2773) (a:=1345) (n:=384) (m:=384) (z:=(-14559)) (w:=7455) t424244_424246 t424246_424248
private theorem t424248_424249 : SumOk 7689764 130043 2773 2113 192 1035 := Fast.checkedFast (by decide +kernel)
private theorem t424249_424250 : SumOk 7689764 130043 2773 2305 192 661 := Fast.checkedFast (by decide +kernel)
private theorem t424248_424250 : SumOk 7689764 130043 2773 2113 384 1696 := join (v:=7689764) (i:=130043) (s:=2773) (a:=2113) (n:=192) (m:=192) (z:=1035) (w:=661) t424248_424249 t424249_424250
private theorem t424250_424251 : SumOk 7689764 130043 2773 2497 192 (-600) := Fast.checkedFast (by decide +kernel)
private theorem t424251_424252 : SumOk 7689764 130043 2773 2689 85 (-2848) := Fast.checkedFast (by decide +kernel)
private theorem t424250_424252 : SumOk 7689764 130043 2773 2497 277 (-3448) := join (v:=7689764) (i:=130043) (s:=2773) (a:=2497) (n:=192) (m:=85) (z:=(-600)) (w:=(-2848)) t424250_424251 t424251_424252
private theorem t424248_424252 : SumOk 7689764 130043 2773 2113 661 (-1752) := join (v:=7689764) (i:=130043) (s:=2773) (a:=2113) (n:=384) (m:=277) (z:=1696) (w:=(-3448)) t424248_424250 t424250_424252
private theorem t424244_424252 : SumOk 7689764 130043 2773 1345 1429 (-8856) := join (v:=7689764) (i:=130043) (s:=2773) (a:=1345) (n:=768) (m:=661) (z:=(-7104)) (w:=(-1752)) t424244_424248 t424248_424252
private theorem t424237_424252 : SumOk 7689764 130043 2773 1 2773 1 := join (v:=7689764) (i:=130043) (s:=2773) (a:=1) (n:=1344) (m:=1429) (z:=8857) (w:=(-8856)) t424237_424244 t424244_424252
public theorem p21 : SumOk 7689764 130043 2773 1 2773 1 := t424237_424252
private theorem t424252_424253 : SumOk 7689291 130051 2772 1 192 (-105694) := Fast.checkedFast (by decide +kernel)
private theorem t424253_424254 : SumOk 7689291 130051 2772 193 192 111832 := Fast.checkedFast (by decide +kernel)
private theorem t424254_424255 : SumOk 7689291 130051 2772 385 192 72714 := Fast.checkedFast (by decide +kernel)
private theorem t424253_424255 : SumOk 7689291 130051 2772 193 384 184546 := join (v:=7689291) (i:=130051) (s:=2772) (a:=193) (n:=192) (m:=192) (z:=111832) (w:=72714) t424253_424254 t424254_424255
private theorem t424252_424255 : SumOk 7689291 130051 2772 1 576 78852 := join (v:=7689291) (i:=130051) (s:=2772) (a:=1) (n:=192) (m:=384) (z:=(-105694)) (w:=184546) t424252_424253 t424253_424255
private theorem t424255_424256 : SumOk 7689291 130051 2772 577 192 (-77489) := Fast.checkedFast (by decide +kernel)
private theorem t424256_424257 : SumOk 7689291 130051 2772 769 192 36231 := Fast.checkedFast (by decide +kernel)
private theorem t424255_424257 : SumOk 7689291 130051 2772 577 384 (-41258) := join (v:=7689291) (i:=130051) (s:=2772) (a:=577) (n:=192) (m:=192) (z:=(-77489)) (w:=36231) t424255_424256 t424256_424257
private theorem t424257_424258 : SumOk 7689291 130051 2772 961 192 (-51644) := Fast.checkedFast (by decide +kernel)
private theorem t424258_424259 : SumOk 7689291 130051 2772 1153 192 22895 := Fast.checkedFast (by decide +kernel)
private theorem t424257_424259 : SumOk 7689291 130051 2772 961 384 (-28749) := join (v:=7689291) (i:=130051) (s:=2772) (a:=961) (n:=192) (m:=192) (z:=(-51644)) (w:=22895) t424257_424258 t424258_424259
private theorem t424255_424259 : SumOk 7689291 130051 2772 577 768 (-70007) := join (v:=7689291) (i:=130051) (s:=2772) (a:=577) (n:=384) (m:=384) (z:=(-41258)) (w:=(-28749)) t424255_424257 t424257_424259
private theorem t424252_424259 : SumOk 7689291 130051 2772 1 1344 8845 := join (v:=7689291) (i:=130051) (s:=2772) (a:=1) (n:=576) (m:=768) (z:=78852) (w:=(-70007)) t424252_424255 t424255_424259
private theorem t424259_424260 : SumOk 7689291 130051 2772 1345 192 (-1018) := Fast.checkedFast (by decide +kernel)
private theorem t424260_424261 : SumOk 7689291 130051 2772 1537 192 (-13526) := Fast.checkedFast (by decide +kernel)
private theorem t424259_424261 : SumOk 7689291 130051 2772 1345 384 (-14544) := join (v:=7689291) (i:=130051) (s:=2772) (a:=1345) (n:=192) (m:=192) (z:=(-1018)) (w:=(-13526)) t424259_424260 t424260_424261
private theorem t424261_424262 : SumOk 7689291 130051 2772 1729 192 2071 := Fast.checkedFast (by decide +kernel)
private theorem t424262_424263 : SumOk 7689291 130051 2772 1921 192 5385 := Fast.checkedFast (by decide +kernel)
private theorem t424261_424263 : SumOk 7689291 130051 2772 1729 384 7456 := join (v:=7689291) (i:=130051) (s:=2772) (a:=1729) (n:=192) (m:=192) (z:=2071) (w:=5385) t424261_424262 t424262_424263
private theorem t424259_424263 : SumOk 7689291 130051 2772 1345 768 (-7088) := join (v:=7689291) (i:=130051) (s:=2772) (a:=1345) (n:=384) (m:=384) (z:=(-14544)) (w:=7456) t424259_424261 t424261_424263
private theorem t424263_424264 : SumOk 7689291 130051 2772 2113 192 1027 := Fast.checkedFast (by decide +kernel)
private theorem t424264_424265 : SumOk 7689291 130051 2772 2305 192 661 := Fast.checkedFast (by decide +kernel)
private theorem t424263_424265 : SumOk 7689291 130051 2772 2113 384 1688 := join (v:=7689291) (i:=130051) (s:=2772) (a:=2113) (n:=192) (m:=192) (z:=1027) (w:=661) t424263_424264 t424264_424265
private theorem t424265_424266 : SumOk 7689291 130051 2772 2497 192 (-598) := Fast.checkedFast (by decide +kernel)
private theorem t424266_424267 : SumOk 7689291 130051 2772 2689 84 (-2846) := Fast.checkedFast (by decide +kernel)
private theorem t424265_424267 : SumOk 7689291 130051 2772 2497 276 (-3444) := join (v:=7689291) (i:=130051) (s:=2772) (a:=2497) (n:=192) (m:=84) (z:=(-598)) (w:=(-2846)) t424265_424266 t424266_424267
private theorem t424263_424267 : SumOk 7689291 130051 2772 2113 660 (-1756) := join (v:=7689291) (i:=130051) (s:=2772) (a:=2113) (n:=384) (m:=276) (z:=1688) (w:=(-3444)) t424263_424265 t424265_424267
private theorem t424259_424267 : SumOk 7689291 130051 2772 1345 1428 (-8844) := join (v:=7689291) (i:=130051) (s:=2772) (a:=1345) (n:=768) (m:=660) (z:=(-7088)) (w:=(-1756)) t424259_424263 t424263_424267
private theorem t424252_424267 : SumOk 7689291 130051 2772 1 2772 1 := join (v:=7689291) (i:=130051) (s:=2772) (a:=1) (n:=1344) (m:=1428) (z:=8845) (w:=(-8844)) t424252_424259 t424259_424267
public theorem p22 : SumOk 7689291 130051 2772 1 2772 1 := t424252_424267
private theorem t424267_424268 : SumOk 7688936 130057 2772 1 192 (-105695) := Fast.checkedFast (by decide +kernel)
private theorem t424268_424269 : SumOk 7688936 130057 2772 193 192 111845 := Fast.checkedFast (by decide +kernel)
private theorem t424269_424270 : SumOk 7688936 130057 2772 385 192 72696 := Fast.checkedFast (by decide +kernel)
private theorem t424268_424270 : SumOk 7688936 130057 2772 193 384 184541 := join (v:=7688936) (i:=130057) (s:=2772) (a:=193) (n:=192) (m:=192) (z:=111845) (w:=72696) t424268_424269 t424269_424270
private theorem t424267_424270 : SumOk 7688936 130057 2772 1 576 78846 := join (v:=7688936) (i:=130057) (s:=2772) (a:=1) (n:=192) (m:=384) (z:=(-105695)) (w:=184541) t424267_424268 t424268_424270
private theorem t424270_424271 : SumOk 7688936 130057 2772 577 192 (-77491) := Fast.checkedFast (by decide +kernel)
private theorem t424271_424272 : SumOk 7688936 130057 2772 769 192 36229 := Fast.checkedFast (by decide +kernel)
private theorem t424270_424272 : SumOk 7688936 130057 2772 577 384 (-41262) := join (v:=7688936) (i:=130057) (s:=2772) (a:=577) (n:=192) (m:=192) (z:=(-77491)) (w:=36229) t424270_424271 t424271_424272
private theorem t424272_424273 : SumOk 7688936 130057 2772 961 192 (-51639) := Fast.checkedFast (by decide +kernel)
private theorem t424273_424274 : SumOk 7688936 130057 2772 1153 192 22882 := Fast.checkedFast (by decide +kernel)
private theorem t424272_424274 : SumOk 7688936 130057 2772 961 384 (-28757) := join (v:=7688936) (i:=130057) (s:=2772) (a:=961) (n:=192) (m:=192) (z:=(-51639)) (w:=22882) t424272_424273 t424273_424274
private theorem t424270_424274 : SumOk 7688936 130057 2772 577 768 (-70019) := join (v:=7688936) (i:=130057) (s:=2772) (a:=577) (n:=384) (m:=384) (z:=(-41262)) (w:=(-28757)) t424270_424272 t424272_424274
private theorem t424267_424274 : SumOk 7688936 130057 2772 1 1344 8827 := join (v:=7688936) (i:=130057) (s:=2772) (a:=1) (n:=576) (m:=768) (z:=78846) (w:=(-70019)) t424267_424270 t424270_424274
private theorem t424274_424275 : SumOk 7688936 130057 2772 1345 192 (-1020) := Fast.checkedFast (by decide +kernel)
private theorem t424275_424276 : SumOk 7688936 130057 2772 1537 192 (-13525) := Fast.checkedFast (by decide +kernel)
private theorem t424274_424276 : SumOk 7688936 130057 2772 1345 384 (-14545) := join (v:=7688936) (i:=130057) (s:=2772) (a:=1345) (n:=192) (m:=192) (z:=(-1020)) (w:=(-13525)) t424274_424275 t424275_424276
private theorem t424276_424277 : SumOk 7688936 130057 2772 1729 192 2075 := Fast.checkedFast (by decide +kernel)
private theorem t424277_424278 : SumOk 7688936 130057 2772 1921 192 5381 := Fast.checkedFast (by decide +kernel)
private theorem t424276_424278 : SumOk 7688936 130057 2772 1729 384 7456 := join (v:=7688936) (i:=130057) (s:=2772) (a:=1729) (n:=192) (m:=192) (z:=2075) (w:=5381) t424276_424277 t424277_424278
private theorem t424274_424278 : SumOk 7688936 130057 2772 1345 768 (-7089) := join (v:=7688936) (i:=130057) (s:=2772) (a:=1345) (n:=384) (m:=384) (z:=(-14545)) (w:=7456) t424274_424276 t424276_424278
private theorem t424278_424279 : SumOk 7688936 130057 2772 2113 192 1032 := Fast.checkedFast (by decide +kernel)
private theorem t424279_424280 : SumOk 7688936 130057 2772 2305 192 658 := Fast.checkedFast (by decide +kernel)
private theorem t424278_424280 : SumOk 7688936 130057 2772 2113 384 1690 := join (v:=7688936) (i:=130057) (s:=2772) (a:=2113) (n:=192) (m:=192) (z:=1032) (w:=658) t424278_424279 t424279_424280
private theorem t424280_424281 : SumOk 7688936 130057 2772 2497 192 (-593) := Fast.checkedFast (by decide +kernel)
private theorem t424281_424282 : SumOk 7688936 130057 2772 2689 84 (-2834) := Fast.checkedFast (by decide +kernel)
private theorem t424280_424282 : SumOk 7688936 130057 2772 2497 276 (-3427) := join (v:=7688936) (i:=130057) (s:=2772) (a:=2497) (n:=192) (m:=84) (z:=(-593)) (w:=(-2834)) t424280_424281 t424281_424282
private theorem t424278_424282 : SumOk 7688936 130057 2772 2113 660 (-1737) := join (v:=7688936) (i:=130057) (s:=2772) (a:=2113) (n:=384) (m:=276) (z:=1690) (w:=(-3427)) t424278_424280 t424280_424282
private theorem t424274_424282 : SumOk 7688936 130057 2772 1345 1428 (-8826) := join (v:=7688936) (i:=130057) (s:=2772) (a:=1345) (n:=768) (m:=660) (z:=(-7089)) (w:=(-1737)) t424274_424278 t424278_424282
private theorem t424267_424282 : SumOk 7688936 130057 2772 1 2772 1 := join (v:=7688936) (i:=130057) (s:=2772) (a:=1) (n:=1344) (m:=1428) (z:=8827) (w:=(-8826)) t424267_424274 t424274_424282
public theorem p23 : SumOk 7688936 130057 2772 1 2772 1 := t424267_424282
private theorem t424282_424283 : SumOk 7688227 130069 2772 1 192 (-105680) := Fast.checkedFast (by decide +kernel)
private theorem t424283_424284 : SumOk 7688227 130069 2772 193 192 111825 := Fast.checkedFast (by decide +kernel)
private theorem t424284_424285 : SumOk 7688227 130069 2772 385 192 72683 := Fast.checkedFast (by decide +kernel)
private theorem t424283_424285 : SumOk 7688227 130069 2772 193 384 184508 := join (v:=7688227) (i:=130069) (s:=2772) (a:=193) (n:=192) (m:=192) (z:=111825) (w:=72683) t424283_424284 t424284_424285
private theorem t424282_424285 : SumOk 7688227 130069 2772 1 576 78828 := join (v:=7688227) (i:=130069) (s:=2772) (a:=1) (n:=192) (m:=384) (z:=(-105680)) (w:=184508) t424282_424283 t424283_424285
private theorem t424285_424286 : SumOk 7688227 130069 2772 577 192 (-77499) := Fast.checkedFast (by decide +kernel)
private theorem t424286_424287 : SumOk 7688227 130069 2772 769 192 36216 := Fast.checkedFast (by decide +kernel)
private theorem t424285_424287 : SumOk 7688227 130069 2772 577 384 (-41283) := join (v:=7688227) (i:=130069) (s:=2772) (a:=577) (n:=192) (m:=192) (z:=(-77499)) (w:=36216) t424285_424286 t424286_424287
private theorem t424287_424288 : SumOk 7688227 130069 2772 961 192 (-51623) := Fast.checkedFast (by decide +kernel)
private theorem t424288_424289 : SumOk 7688227 130069 2772 1153 192 22879 := Fast.checkedFast (by decide +kernel)
private theorem t424287_424289 : SumOk 7688227 130069 2772 961 384 (-28744) := join (v:=7688227) (i:=130069) (s:=2772) (a:=961) (n:=192) (m:=192) (z:=(-51623)) (w:=22879) t424287_424288 t424288_424289
private theorem t424285_424289 : SumOk 7688227 130069 2772 577 768 (-70027) := join (v:=7688227) (i:=130069) (s:=2772) (a:=577) (n:=384) (m:=384) (z:=(-41283)) (w:=(-28744)) t424285_424287 t424287_424289
private theorem t424282_424289 : SumOk 7688227 130069 2772 1 1344 8801 := join (v:=7688227) (i:=130069) (s:=2772) (a:=1) (n:=576) (m:=768) (z:=78828) (w:=(-70027)) t424282_424285 t424285_424289
private theorem t424289_424290 : SumOk 7688227 130069 2772 1345 192 (-1027) := Fast.checkedFast (by decide +kernel)
private theorem t424290_424291 : SumOk 7688227 130069 2772 1537 192 (-13528) := Fast.checkedFast (by decide +kernel)
private theorem t424289_424291 : SumOk 7688227 130069 2772 1345 384 (-14555) := join (v:=7688227) (i:=130069) (s:=2772) (a:=1345) (n:=192) (m:=192) (z:=(-1027)) (w:=(-13528)) t424289_424290 t424290_424291
private theorem t424291_424292 : SumOk 7688227 130069 2772 1729 192 2076 := Fast.checkedFast (by decide +kernel)
private theorem t424292_424293 : SumOk 7688227 130069 2772 1921 192 5377 := Fast.checkedFast (by decide +kernel)
private theorem t424291_424293 : SumOk 7688227 130069 2772 1729 384 7453 := join (v:=7688227) (i:=130069) (s:=2772) (a:=1729) (n:=192) (m:=192) (z:=2076) (w:=5377) t424291_424292 t424292_424293
private theorem t424289_424293 : SumOk 7688227 130069 2772 1345 768 (-7102) := join (v:=7688227) (i:=130069) (s:=2772) (a:=1345) (n:=384) (m:=384) (z:=(-14555)) (w:=7453) t424289_424291 t424291_424293
private theorem t424293_424294 : SumOk 7688227 130069 2772 2113 192 1053 := Fast.checkedFast (by decide +kernel)
private theorem t424294_424295 : SumOk 7688227 130069 2772 2305 192 667 := Fast.checkedFast (by decide +kernel)
private theorem t424293_424295 : SumOk 7688227 130069 2772 2113 384 1720 := join (v:=7688227) (i:=130069) (s:=2772) (a:=2113) (n:=192) (m:=192) (z:=1053) (w:=667) t424293_424294 t424294_424295
private theorem t424295_424296 : SumOk 7688227 130069 2772 2497 192 (-594) := Fast.checkedFast (by decide +kernel)
private theorem t424296_424297 : SumOk 7688227 130069 2772 2689 84 (-2824) := Fast.checkedFast (by decide +kernel)
private theorem t424295_424297 : SumOk 7688227 130069 2772 2497 276 (-3418) := join (v:=7688227) (i:=130069) (s:=2772) (a:=2497) (n:=192) (m:=84) (z:=(-594)) (w:=(-2824)) t424295_424296 t424296_424297
private theorem t424293_424297 : SumOk 7688227 130069 2772 2113 660 (-1698) := join (v:=7688227) (i:=130069) (s:=2772) (a:=2113) (n:=384) (m:=276) (z:=1720) (w:=(-3418)) t424293_424295 t424295_424297
private theorem t424289_424297 : SumOk 7688227 130069 2772 1345 1428 (-8800) := join (v:=7688227) (i:=130069) (s:=2772) (a:=1345) (n:=768) (m:=660) (z:=(-7102)) (w:=(-1698)) t424289_424293 t424293_424297
private theorem t424282_424297 : SumOk 7688227 130069 2772 1 2772 1 := join (v:=7688227) (i:=130069) (s:=2772) (a:=1) (n:=1344) (m:=1428) (z:=8801) (w:=(-8800)) t424282_424289 t424289_424297
public theorem p24 : SumOk 7688227 130069 2772 1 2772 1 := t424282_424297
private theorem t424297_424298 : SumOk 7687990 130073 2772 1 192 (-105685) := Fast.checkedFast (by decide +kernel)
private theorem t424298_424299 : SumOk 7687990 130073 2772 193 192 111819 := Fast.checkedFast (by decide +kernel)
private theorem t424299_424300 : SumOk 7687990 130073 2772 385 192 72679 := Fast.checkedFast (by decide +kernel)
private theorem t424298_424300 : SumOk 7687990 130073 2772 193 384 184498 := join (v:=7687990) (i:=130073) (s:=2772) (a:=193) (n:=192) (m:=192) (z:=111819) (w:=72679) t424298_424299 t424299_424300
private theorem t424297_424300 : SumOk 7687990 130073 2772 1 576 78813 := join (v:=7687990) (i:=130073) (s:=2772) (a:=1) (n:=192) (m:=384) (z:=(-105685)) (w:=184498) t424297_424298 t424298_424300
private theorem t424300_424301 : SumOk 7687990 130073 2772 577 192 (-77490) := Fast.checkedFast (by decide +kernel)
private theorem t424301_424302 : SumOk 7687990 130073 2772 769 192 36218 := Fast.checkedFast (by decide +kernel)
private theorem t424300_424302 : SumOk 7687990 130073 2772 577 384 (-41272) := join (v:=7687990) (i:=130073) (s:=2772) (a:=577) (n:=192) (m:=192) (z:=(-77490)) (w:=36218) t424300_424301 t424301_424302
private theorem t424302_424303 : SumOk 7687990 130073 2772 961 192 (-51621) := Fast.checkedFast (by decide +kernel)
private theorem t424303_424304 : SumOk 7687990 130073 2772 1153 192 22879 := Fast.checkedFast (by decide +kernel)
private theorem t424302_424304 : SumOk 7687990 130073 2772 961 384 (-28742) := join (v:=7687990) (i:=130073) (s:=2772) (a:=961) (n:=192) (m:=192) (z:=(-51621)) (w:=22879) t424302_424303 t424303_424304
private theorem t424300_424304 : SumOk 7687990 130073 2772 577 768 (-70014) := join (v:=7687990) (i:=130073) (s:=2772) (a:=577) (n:=384) (m:=384) (z:=(-41272)) (w:=(-28742)) t424300_424302 t424302_424304
private theorem t424297_424304 : SumOk 7687990 130073 2772 1 1344 8799 := join (v:=7687990) (i:=130073) (s:=2772) (a:=1) (n:=576) (m:=768) (z:=78813) (w:=(-70014)) t424297_424300 t424300_424304
private theorem t424304_424305 : SumOk 7687990 130073 2772 1345 192 (-1017) := Fast.checkedFast (by decide +kernel)
private theorem t424305_424306 : SumOk 7687990 130073 2772 1537 192 (-13524) := Fast.checkedFast (by decide +kernel)
private theorem t424304_424306 : SumOk 7687990 130073 2772 1345 384 (-14541) := join (v:=7687990) (i:=130073) (s:=2772) (a:=1345) (n:=192) (m:=192) (z:=(-1017)) (w:=(-13524)) t424304_424305 t424305_424306
private theorem t424306_424307 : SumOk 7687990 130073 2772 1729 192 2076 := Fast.checkedFast (by decide +kernel)
private theorem t424307_424308 : SumOk 7687990 130073 2772 1921 192 5378 := Fast.checkedFast (by decide +kernel)
private theorem t424306_424308 : SumOk 7687990 130073 2772 1729 384 7454 := join (v:=7687990) (i:=130073) (s:=2772) (a:=1729) (n:=192) (m:=192) (z:=2076) (w:=5378) t424306_424307 t424307_424308
private theorem t424304_424308 : SumOk 7687990 130073 2772 1345 768 (-7087) := join (v:=7687990) (i:=130073) (s:=2772) (a:=1345) (n:=384) (m:=384) (z:=(-14541)) (w:=7454) t424304_424306 t424306_424308
private theorem t424308_424309 : SumOk 7687990 130073 2772 2113 192 1049 := Fast.checkedFast (by decide +kernel)
private theorem t424309_424310 : SumOk 7687990 130073 2772 2305 192 664 := Fast.checkedFast (by decide +kernel)
private theorem t424308_424310 : SumOk 7687990 130073 2772 2113 384 1713 := join (v:=7687990) (i:=130073) (s:=2772) (a:=2113) (n:=192) (m:=192) (z:=1049) (w:=664) t424308_424309 t424309_424310
private theorem t424310_424311 : SumOk 7687990 130073 2772 2497 192 (-597) := Fast.checkedFast (by decide +kernel)
private theorem t424311_424312 : SumOk 7687990 130073 2772 2689 84 (-2827) := Fast.checkedFast (by decide +kernel)
private theorem t424310_424312 : SumOk 7687990 130073 2772 2497 276 (-3424) := join (v:=7687990) (i:=130073) (s:=2772) (a:=2497) (n:=192) (m:=84) (z:=(-597)) (w:=(-2827)) t424310_424311 t424311_424312
private theorem t424308_424312 : SumOk 7687990 130073 2772 2113 660 (-1711) := join (v:=7687990) (i:=130073) (s:=2772) (a:=2113) (n:=384) (m:=276) (z:=1713) (w:=(-3424)) t424308_424310 t424310_424312
private theorem t424304_424312 : SumOk 7687990 130073 2772 1345 1428 (-8798) := join (v:=7687990) (i:=130073) (s:=2772) (a:=1345) (n:=768) (m:=660) (z:=(-7087)) (w:=(-1711)) t424304_424308 t424308_424312
private theorem t424297_424312 : SumOk 7687990 130073 2772 1 2772 1 := join (v:=7687990) (i:=130073) (s:=2772) (a:=1) (n:=1344) (m:=1428) (z:=8799) (w:=(-8798)) t424297_424304 t424304_424312
public theorem p25 : SumOk 7687990 130073 2772 1 2772 1 := t424297_424312
private theorem t424312_424313 : SumOk 7687635 130079 2772 1 192 (-105672) := Fast.checkedFast (by decide +kernel)
private theorem t424313_424314 : SumOk 7687635 130079 2772 193 192 111808 := Fast.checkedFast (by decide +kernel)
private theorem t424312_424314 : SumOk 7687635 130079 2772 1 384 6136 := join (v:=7687635) (i:=130079) (s:=2772) (a:=1) (n:=192) (m:=192) (z:=(-105672)) (w:=111808) t424312_424313 t424313_424314
private theorem t424314_424315 : SumOk 7687635 130079 2772 385 192 72671 := Fast.checkedFast (by decide +kernel)
private theorem t424315_424316 : SumOk 7687635 130079 2772 577 192 (-77484) := Fast.checkedFast (by decide +kernel)
private theorem t424314_424316 : SumOk 7687635 130079 2772 385 384 (-4813) := join (v:=7687635) (i:=130079) (s:=2772) (a:=385) (n:=192) (m:=192) (z:=72671) (w:=(-77484)) t424314_424315 t424315_424316
private theorem t424312_424316 : SumOk 7687635 130079 2772 1 768 1323 := join (v:=7687635) (i:=130079) (s:=2772) (a:=1) (n:=384) (m:=384) (z:=6136) (w:=(-4813)) t424312_424314 t424314_424316
private theorem t424316_424317 : SumOk 7687635 130079 2772 769 192 36220 := Fast.checkedFast (by decide +kernel)
private theorem t424317_424318 : SumOk 7687635 130079 2772 961 192 (-51616) := Fast.checkedFast (by decide +kernel)
private theorem t424316_424318 : SumOk 7687635 130079 2772 769 384 (-15396) := join (v:=7687635) (i:=130079) (s:=2772) (a:=769) (n:=192) (m:=192) (z:=36220) (w:=(-51616)) t424316_424317 t424317_424318
private theorem t424318_424319 : SumOk 7687635 130079 2772 1153 192 22883 := Fast.checkedFast (by decide +kernel)
private theorem t424319_424320 : SumOk 7687635 130079 2772 1345 192 (-1015) := Fast.checkedFast (by decide +kernel)
private theorem t424318_424320 : SumOk 7687635 130079 2772 1153 384 21868 := join (v:=7687635) (i:=130079) (s:=2772) (a:=1153) (n:=192) (m:=192) (z:=22883) (w:=(-1015)) t424318_424319 t424319_424320
private theorem t424316_424320 : SumOk 7687635 130079 2772 769 768 6472 := join (v:=7687635) (i:=130079) (s:=2772) (a:=769) (n:=384) (m:=384) (z:=(-15396)) (w:=21868) t424316_424318 t424318_424320
private theorem t424312_424320 : SumOk 7687635 130079 2772 1 1536 7795 := join (v:=7687635) (i:=130079) (s:=2772) (a:=1) (n:=768) (m:=768) (z:=1323) (w:=6472) t424312_424316 t424316_424320
public theorem p26 : SumOk 7687635 130079 2772 1 1536 7795 := t424312_424320
end ButheNumeric.SparseBlock1104
