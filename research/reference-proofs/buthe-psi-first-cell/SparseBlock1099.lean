module
public import FastNumeric
namespace ButheNumeric.SparseBlock1099
private theorem t422016_422017 : SumOk 7791742 128341 2791 2689 103 (-3592) := Fast.checkedFast (by decide +kernel)
public theorem p0 : SumOk 7791742 128341 2791 2689 103 (-3592) := t422016_422017
private theorem t422017_422018 : SumOk 7791378 128347 2791 1 192 (-107125) := Fast.checkedFast (by decide +kernel)
private theorem t422018_422019 : SumOk 7791378 128347 2791 193 192 113221 := Fast.checkedFast (by decide +kernel)
private theorem t422019_422020 : SumOk 7791378 128347 2791 385 192 73915 := Fast.checkedFast (by decide +kernel)
private theorem t422018_422020 : SumOk 7791378 128347 2791 193 384 187136 := join (v:=7791378) (i:=128347) (s:=2791) (a:=193) (n:=192) (m:=192) (z:=113221) (w:=73915) t422018_422019 t422019_422020
private theorem t422017_422020 : SumOk 7791378 128347 2791 1 576 80011 := join (v:=7791378) (i:=128347) (s:=2791) (a:=1) (n:=192) (m:=384) (z:=(-107125)) (w:=187136) t422017_422018 t422018_422020
private theorem t422020_422021 : SumOk 7791378 128347 2791 577 192 (-78516) := Fast.checkedFast (by decide +kernel)
private theorem t422021_422022 : SumOk 7791378 128347 2791 769 192 36526 := Fast.checkedFast (by decide +kernel)
private theorem t422020_422022 : SumOk 7791378 128347 2791 577 384 (-41990) := join (v:=7791378) (i:=128347) (s:=2791) (a:=577) (n:=192) (m:=192) (z:=(-78516)) (w:=36526) t422020_422021 t422021_422022
private theorem t422022_422023 : SumOk 7791378 128347 2791 961 192 (-52137) := Fast.checkedFast (by decide +kernel)
private theorem t422023_422024 : SumOk 7791378 128347 2791 1153 192 22968 := Fast.checkedFast (by decide +kernel)
private theorem t422022_422024 : SumOk 7791378 128347 2791 961 384 (-29169) := join (v:=7791378) (i:=128347) (s:=2791) (a:=961) (n:=192) (m:=192) (z:=(-52137)) (w:=22968) t422022_422023 t422023_422024
private theorem t422020_422024 : SumOk 7791378 128347 2791 577 768 (-71159) := join (v:=7791378) (i:=128347) (s:=2791) (a:=577) (n:=384) (m:=384) (z:=(-41990)) (w:=(-29169)) t422020_422022 t422022_422024
private theorem t422017_422024 : SumOk 7791378 128347 2791 1 1344 8852 := join (v:=7791378) (i:=128347) (s:=2791) (a:=1) (n:=576) (m:=768) (z:=80011) (w:=(-71159)) t422017_422020 t422020_422024
private theorem t422024_422025 : SumOk 7791378 128347 2791 1345 192 (-912) := Fast.checkedFast (by decide +kernel)
private theorem t422025_422026 : SumOk 7791378 128347 2791 1537 192 (-13712) := Fast.checkedFast (by decide +kernel)
private theorem t422024_422026 : SumOk 7791378 128347 2791 1345 384 (-14624) := join (v:=7791378) (i:=128347) (s:=2791) (a:=1345) (n:=192) (m:=192) (z:=(-912)) (w:=(-13712)) t422024_422025 t422025_422026
private theorem t422026_422027 : SumOk 7791378 128347 2791 1729 192 2335 := Fast.checkedFast (by decide +kernel)
private theorem t422027_422028 : SumOk 7791378 128347 2791 1921 192 5366 := Fast.checkedFast (by decide +kernel)
private theorem t422026_422028 : SumOk 7791378 128347 2791 1729 384 7701 := join (v:=7791378) (i:=128347) (s:=2791) (a:=1729) (n:=192) (m:=192) (z:=2335) (w:=5366) t422026_422027 t422027_422028
private theorem t422024_422028 : SumOk 7791378 128347 2791 1345 768 (-6923) := join (v:=7791378) (i:=128347) (s:=2791) (a:=1345) (n:=384) (m:=384) (z:=(-14624)) (w:=7701) t422024_422026 t422026_422028
private theorem t422028_422029 : SumOk 7791378 128347 2791 2113 192 369 := Fast.checkedFast (by decide +kernel)
private theorem t422029_422030 : SumOk 7791378 128347 2791 2305 192 1078 := Fast.checkedFast (by decide +kernel)
private theorem t422028_422030 : SumOk 7791378 128347 2791 2113 384 1447 := join (v:=7791378) (i:=128347) (s:=2791) (a:=2113) (n:=192) (m:=192) (z:=369) (w:=1078) t422028_422029 t422029_422030
private theorem t422030_422031 : SumOk 7791378 128347 2791 2497 192 213 := Fast.checkedFast (by decide +kernel)
private theorem t422031_422032 : SumOk 7791378 128347 2791 2689 103 (-3588) := Fast.checkedFast (by decide +kernel)
private theorem t422030_422032 : SumOk 7791378 128347 2791 2497 295 (-3375) := join (v:=7791378) (i:=128347) (s:=2791) (a:=2497) (n:=192) (m:=103) (z:=213) (w:=(-3588)) t422030_422031 t422031_422032
private theorem t422028_422032 : SumOk 7791378 128347 2791 2113 679 (-1928) := join (v:=7791378) (i:=128347) (s:=2791) (a:=2113) (n:=384) (m:=295) (z:=1447) (w:=(-3375)) t422028_422030 t422030_422032
private theorem t422024_422032 : SumOk 7791378 128347 2791 1345 1447 (-8851) := join (v:=7791378) (i:=128347) (s:=2791) (a:=1345) (n:=768) (m:=679) (z:=(-6923)) (w:=(-1928)) t422024_422028 t422028_422032
private theorem t422017_422032 : SumOk 7791378 128347 2791 1 2791 1 := join (v:=7791378) (i:=128347) (s:=2791) (a:=1) (n:=1344) (m:=1447) (z:=8852) (w:=(-8851)) t422017_422024 t422024_422032
public theorem p1 : SumOk 7791378 128347 2791 1 2791 1 := t422017_422032
private theorem t422032_422033 : SumOk 7791135 128351 2791 1 192 (-107139) := Fast.checkedFast (by decide +kernel)
private theorem t422033_422034 : SumOk 7791135 128351 2791 193 192 113221 := Fast.checkedFast (by decide +kernel)
private theorem t422034_422035 : SumOk 7791135 128351 2791 385 192 73915 := Fast.checkedFast (by decide +kernel)
private theorem t422033_422035 : SumOk 7791135 128351 2791 193 384 187136 := join (v:=7791135) (i:=128351) (s:=2791) (a:=193) (n:=192) (m:=192) (z:=113221) (w:=73915) t422033_422034 t422034_422035
private theorem t422032_422035 : SumOk 7791135 128351 2791 1 576 79997 := join (v:=7791135) (i:=128351) (s:=2791) (a:=1) (n:=192) (m:=384) (z:=(-107139)) (w:=187136) t422032_422033 t422033_422035
private theorem t422035_422036 : SumOk 7791135 128351 2791 577 192 (-78518) := Fast.checkedFast (by decide +kernel)
private theorem t422036_422037 : SumOk 7791135 128351 2791 769 192 36537 := Fast.checkedFast (by decide +kernel)
private theorem t422035_422037 : SumOk 7791135 128351 2791 577 384 (-41981) := join (v:=7791135) (i:=128351) (s:=2791) (a:=577) (n:=192) (m:=192) (z:=(-78518)) (w:=36537) t422035_422036 t422036_422037
private theorem t422037_422038 : SumOk 7791135 128351 2791 961 192 (-52134) := Fast.checkedFast (by decide +kernel)
private theorem t422038_422039 : SumOk 7791135 128351 2791 1153 192 22970 := Fast.checkedFast (by decide +kernel)
private theorem t422037_422039 : SumOk 7791135 128351 2791 961 384 (-29164) := join (v:=7791135) (i:=128351) (s:=2791) (a:=961) (n:=192) (m:=192) (z:=(-52134)) (w:=22970) t422037_422038 t422038_422039
private theorem t422035_422039 : SumOk 7791135 128351 2791 577 768 (-71145) := join (v:=7791135) (i:=128351) (s:=2791) (a:=577) (n:=384) (m:=384) (z:=(-41981)) (w:=(-29164)) t422035_422037 t422037_422039
private theorem t422032_422039 : SumOk 7791135 128351 2791 1 1344 8852 := join (v:=7791135) (i:=128351) (s:=2791) (a:=1) (n:=576) (m:=768) (z:=79997) (w:=(-71145)) t422032_422035 t422035_422039
private theorem t422039_422040 : SumOk 7791135 128351 2791 1345 192 (-908) := Fast.checkedFast (by decide +kernel)
private theorem t422040_422041 : SumOk 7791135 128351 2791 1537 192 (-13714) := Fast.checkedFast (by decide +kernel)
private theorem t422039_422041 : SumOk 7791135 128351 2791 1345 384 (-14622) := join (v:=7791135) (i:=128351) (s:=2791) (a:=1345) (n:=192) (m:=192) (z:=(-908)) (w:=(-13714)) t422039_422040 t422040_422041
private theorem t422041_422042 : SumOk 7791135 128351 2791 1729 192 2326 := Fast.checkedFast (by decide +kernel)
private theorem t422042_422043 : SumOk 7791135 128351 2791 1921 192 5361 := Fast.checkedFast (by decide +kernel)
private theorem t422041_422043 : SumOk 7791135 128351 2791 1729 384 7687 := join (v:=7791135) (i:=128351) (s:=2791) (a:=1729) (n:=192) (m:=192) (z:=2326) (w:=5361) t422041_422042 t422042_422043
private theorem t422039_422043 : SumOk 7791135 128351 2791 1345 768 (-6935) := join (v:=7791135) (i:=128351) (s:=2791) (a:=1345) (n:=384) (m:=384) (z:=(-14622)) (w:=7687) t422039_422041 t422041_422043
private theorem t422043_422044 : SumOk 7791135 128351 2791 2113 192 370 := Fast.checkedFast (by decide +kernel)
private theorem t422044_422045 : SumOk 7791135 128351 2791 2305 192 1082 := Fast.checkedFast (by decide +kernel)
private theorem t422043_422045 : SumOk 7791135 128351 2791 2113 384 1452 := join (v:=7791135) (i:=128351) (s:=2791) (a:=2113) (n:=192) (m:=192) (z:=370) (w:=1082) t422043_422044 t422044_422045
private theorem t422045_422046 : SumOk 7791135 128351 2791 2497 192 219 := Fast.checkedFast (by decide +kernel)
private theorem t422046_422047 : SumOk 7791135 128351 2791 2689 103 (-3587) := Fast.checkedFast (by decide +kernel)
private theorem t422045_422047 : SumOk 7791135 128351 2791 2497 295 (-3368) := join (v:=7791135) (i:=128351) (s:=2791) (a:=2497) (n:=192) (m:=103) (z:=219) (w:=(-3587)) t422045_422046 t422046_422047
private theorem t422043_422047 : SumOk 7791135 128351 2791 2113 679 (-1916) := join (v:=7791135) (i:=128351) (s:=2791) (a:=2113) (n:=384) (m:=295) (z:=1452) (w:=(-3368)) t422043_422045 t422045_422047
private theorem t422039_422047 : SumOk 7791135 128351 2791 1345 1447 (-8851) := join (v:=7791135) (i:=128351) (s:=2791) (a:=1345) (n:=768) (m:=679) (z:=(-6935)) (w:=(-1916)) t422039_422043 t422043_422047
private theorem t422032_422047 : SumOk 7791135 128351 2791 1 2791 1 := join (v:=7791135) (i:=128351) (s:=2791) (a:=1) (n:=1344) (m:=1447) (z:=8852) (w:=(-8851)) t422032_422039 t422039_422047
public theorem p2 : SumOk 7791135 128351 2791 1 2791 1 := t422032_422047
private theorem t422047_422048 : SumOk 7789557 128377 2790 1 192 (-107106) := Fast.checkedFast (by decide +kernel)
private theorem t422048_422049 : SumOk 7789557 128377 2790 193 192 113207 := Fast.checkedFast (by decide +kernel)
private theorem t422049_422050 : SumOk 7789557 128377 2790 385 192 73888 := Fast.checkedFast (by decide +kernel)
private theorem t422048_422050 : SumOk 7789557 128377 2790 193 384 187095 := join (v:=7789557) (i:=128377) (s:=2790) (a:=193) (n:=192) (m:=192) (z:=113207) (w:=73888) t422048_422049 t422049_422050
private theorem t422047_422050 : SumOk 7789557 128377 2790 1 576 79989 := join (v:=7789557) (i:=128377) (s:=2790) (a:=1) (n:=192) (m:=384) (z:=(-107106)) (w:=187095) t422047_422048 t422048_422050
private theorem t422050_422051 : SumOk 7789557 128377 2790 577 192 (-78500) := Fast.checkedFast (by decide +kernel)
private theorem t422051_422052 : SumOk 7789557 128377 2790 769 192 36529 := Fast.checkedFast (by decide +kernel)
private theorem t422050_422052 : SumOk 7789557 128377 2790 577 384 (-41971) := join (v:=7789557) (i:=128377) (s:=2790) (a:=577) (n:=192) (m:=192) (z:=(-78500)) (w:=36529) t422050_422051 t422051_422052
private theorem t422052_422053 : SumOk 7789557 128377 2790 961 192 (-52144) := Fast.checkedFast (by decide +kernel)
private theorem t422053_422054 : SumOk 7789557 128377 2790 1153 192 22982 := Fast.checkedFast (by decide +kernel)
private theorem t422052_422054 : SumOk 7789557 128377 2790 961 384 (-29162) := join (v:=7789557) (i:=128377) (s:=2790) (a:=961) (n:=192) (m:=192) (z:=(-52144)) (w:=22982) t422052_422053 t422053_422054
private theorem t422050_422054 : SumOk 7789557 128377 2790 577 768 (-71133) := join (v:=7789557) (i:=128377) (s:=2790) (a:=577) (n:=384) (m:=384) (z:=(-41971)) (w:=(-29162)) t422050_422052 t422052_422054
private theorem t422047_422054 : SumOk 7789557 128377 2790 1 1344 8856 := join (v:=7789557) (i:=128377) (s:=2790) (a:=1) (n:=576) (m:=768) (z:=79989) (w:=(-71133)) t422047_422050 t422050_422054
private theorem t422054_422055 : SumOk 7789557 128377 2790 1345 192 (-918) := Fast.checkedFast (by decide +kernel)
private theorem t422055_422056 : SumOk 7789557 128377 2790 1537 192 (-13720) := Fast.checkedFast (by decide +kernel)
private theorem t422054_422056 : SumOk 7789557 128377 2790 1345 384 (-14638) := join (v:=7789557) (i:=128377) (s:=2790) (a:=1345) (n:=192) (m:=192) (z:=(-918)) (w:=(-13720)) t422054_422055 t422055_422056
private theorem t422056_422057 : SumOk 7789557 128377 2790 1729 192 2341 := Fast.checkedFast (by decide +kernel)
private theorem t422057_422058 : SumOk 7789557 128377 2790 1921 192 5371 := Fast.checkedFast (by decide +kernel)
private theorem t422056_422058 : SumOk 7789557 128377 2790 1729 384 7712 := join (v:=7789557) (i:=128377) (s:=2790) (a:=1729) (n:=192) (m:=192) (z:=2341) (w:=5371) t422056_422057 t422057_422058
private theorem t422054_422058 : SumOk 7789557 128377 2790 1345 768 (-6926) := join (v:=7789557) (i:=128377) (s:=2790) (a:=1345) (n:=384) (m:=384) (z:=(-14638)) (w:=7712) t422054_422056 t422056_422058
private theorem t422058_422059 : SumOk 7789557 128377 2790 2113 192 377 := Fast.checkedFast (by decide +kernel)
private theorem t422059_422060 : SumOk 7789557 128377 2790 2305 192 1064 := Fast.checkedFast (by decide +kernel)
private theorem t422058_422060 : SumOk 7789557 128377 2790 2113 384 1441 := join (v:=7789557) (i:=128377) (s:=2790) (a:=2113) (n:=192) (m:=192) (z:=377) (w:=1064) t422058_422059 t422059_422060
private theorem t422060_422061 : SumOk 7789557 128377 2790 2497 192 205 := Fast.checkedFast (by decide +kernel)
private theorem t422061_422062 : SumOk 7789557 128377 2790 2689 102 (-3575) := Fast.checkedFast (by decide +kernel)
private theorem t422060_422062 : SumOk 7789557 128377 2790 2497 294 (-3370) := join (v:=7789557) (i:=128377) (s:=2790) (a:=2497) (n:=192) (m:=102) (z:=205) (w:=(-3575)) t422060_422061 t422061_422062
private theorem t422058_422062 : SumOk 7789557 128377 2790 2113 678 (-1929) := join (v:=7789557) (i:=128377) (s:=2790) (a:=2113) (n:=384) (m:=294) (z:=1441) (w:=(-3370)) t422058_422060 t422060_422062
private theorem t422054_422062 : SumOk 7789557 128377 2790 1345 1446 (-8855) := join (v:=7789557) (i:=128377) (s:=2790) (a:=1345) (n:=768) (m:=678) (z:=(-6926)) (w:=(-1929)) t422054_422058 t422058_422062
private theorem t422047_422062 : SumOk 7789557 128377 2790 1 2790 1 := join (v:=7789557) (i:=128377) (s:=2790) (a:=1) (n:=1344) (m:=1446) (z:=8856) (w:=(-8855)) t422047_422054 t422054_422062
public theorem p3 : SumOk 7789557 128377 2790 1 2790 1 := t422047_422062
private theorem t422062_422063 : SumOk 7788829 128389 2790 1 192 (-107131) := Fast.checkedFast (by decide +kernel)
private theorem t422063_422064 : SumOk 7788829 128389 2790 193 192 113209 := Fast.checkedFast (by decide +kernel)
private theorem t422064_422065 : SumOk 7788829 128389 2790 385 192 73894 := Fast.checkedFast (by decide +kernel)
private theorem t422063_422065 : SumOk 7788829 128389 2790 193 384 187103 := join (v:=7788829) (i:=128389) (s:=2790) (a:=193) (n:=192) (m:=192) (z:=113209) (w:=73894) t422063_422064 t422064_422065
private theorem t422062_422065 : SumOk 7788829 128389 2790 1 576 79972 := join (v:=7788829) (i:=128389) (s:=2790) (a:=1) (n:=192) (m:=384) (z:=(-107131)) (w:=187103) t422062_422063 t422063_422065
private theorem t422065_422066 : SumOk 7788829 128389 2790 577 192 (-78489) := Fast.checkedFast (by decide +kernel)
private theorem t422066_422067 : SumOk 7788829 128389 2790 769 192 36529 := Fast.checkedFast (by decide +kernel)
private theorem t422065_422067 : SumOk 7788829 128389 2790 577 384 (-41960) := join (v:=7788829) (i:=128389) (s:=2790) (a:=577) (n:=192) (m:=192) (z:=(-78489)) (w:=36529) t422065_422066 t422066_422067
private theorem t422067_422068 : SumOk 7788829 128389 2790 961 192 (-52144) := Fast.checkedFast (by decide +kernel)
private theorem t422068_422069 : SumOk 7788829 128389 2790 1153 192 22986 := Fast.checkedFast (by decide +kernel)
private theorem t422067_422069 : SumOk 7788829 128389 2790 961 384 (-29158) := join (v:=7788829) (i:=128389) (s:=2790) (a:=961) (n:=192) (m:=192) (z:=(-52144)) (w:=22986) t422067_422068 t422068_422069
private theorem t422065_422069 : SumOk 7788829 128389 2790 577 768 (-71118) := join (v:=7788829) (i:=128389) (s:=2790) (a:=577) (n:=384) (m:=384) (z:=(-41960)) (w:=(-29158)) t422065_422067 t422067_422069
private theorem t422062_422069 : SumOk 7788829 128389 2790 1 1344 8854 := join (v:=7788829) (i:=128389) (s:=2790) (a:=1) (n:=576) (m:=768) (z:=79972) (w:=(-71118)) t422062_422065 t422065_422069
private theorem t422069_422070 : SumOk 7788829 128389 2790 1345 192 (-923) := Fast.checkedFast (by decide +kernel)
private theorem t422070_422071 : SumOk 7788829 128389 2790 1537 192 (-13713) := Fast.checkedFast (by decide +kernel)
private theorem t422069_422071 : SumOk 7788829 128389 2790 1345 384 (-14636) := join (v:=7788829) (i:=128389) (s:=2790) (a:=1345) (n:=192) (m:=192) (z:=(-923)) (w:=(-13713)) t422069_422070 t422070_422071
private theorem t422071_422072 : SumOk 7788829 128389 2790 1729 192 2345 := Fast.checkedFast (by decide +kernel)
private theorem t422072_422073 : SumOk 7788829 128389 2790 1921 192 5363 := Fast.checkedFast (by decide +kernel)
private theorem t422071_422073 : SumOk 7788829 128389 2790 1729 384 7708 := join (v:=7788829) (i:=128389) (s:=2790) (a:=1729) (n:=192) (m:=192) (z:=2345) (w:=5363) t422071_422072 t422072_422073
private theorem t422069_422073 : SumOk 7788829 128389 2790 1345 768 (-6928) := join (v:=7788829) (i:=128389) (s:=2790) (a:=1345) (n:=384) (m:=384) (z:=(-14636)) (w:=7708) t422069_422071 t422071_422073
private theorem t422073_422074 : SumOk 7788829 128389 2790 2113 192 385 := Fast.checkedFast (by decide +kernel)
private theorem t422074_422075 : SumOk 7788829 128389 2790 2305 192 1071 := Fast.checkedFast (by decide +kernel)
private theorem t422073_422075 : SumOk 7788829 128389 2790 2113 384 1456 := join (v:=7788829) (i:=128389) (s:=2790) (a:=2113) (n:=192) (m:=192) (z:=385) (w:=1071) t422073_422074 t422074_422075
private theorem t422075_422076 : SumOk 7788829 128389 2790 2497 192 190 := Fast.checkedFast (by decide +kernel)
private theorem t422076_422077 : SumOk 7788829 128389 2790 2689 102 (-3571) := Fast.checkedFast (by decide +kernel)
private theorem t422075_422077 : SumOk 7788829 128389 2790 2497 294 (-3381) := join (v:=7788829) (i:=128389) (s:=2790) (a:=2497) (n:=192) (m:=102) (z:=190) (w:=(-3571)) t422075_422076 t422076_422077
private theorem t422073_422077 : SumOk 7788829 128389 2790 2113 678 (-1925) := join (v:=7788829) (i:=128389) (s:=2790) (a:=2113) (n:=384) (m:=294) (z:=1456) (w:=(-3381)) t422073_422075 t422075_422077
private theorem t422069_422077 : SumOk 7788829 128389 2790 1345 1446 (-8853) := join (v:=7788829) (i:=128389) (s:=2790) (a:=1345) (n:=768) (m:=678) (z:=(-6928)) (w:=(-1925)) t422069_422073 t422073_422077
private theorem t422062_422077 : SumOk 7788829 128389 2790 1 2790 1 := join (v:=7788829) (i:=128389) (s:=2790) (a:=1) (n:=1344) (m:=1446) (z:=8854) (w:=(-8853)) t422062_422069 t422069_422077
public theorem p4 : SumOk 7788829 128389 2790 1 2790 1 := t422062_422077
private theorem t422077_422078 : SumOk 7788586 128393 2790 1 192 (-107132) := Fast.checkedFast (by decide +kernel)
private theorem t422078_422079 : SumOk 7788586 128393 2790 193 192 113217 := Fast.checkedFast (by decide +kernel)
private theorem t422079_422080 : SumOk 7788586 128393 2790 385 192 73877 := Fast.checkedFast (by decide +kernel)
private theorem t422078_422080 : SumOk 7788586 128393 2790 193 384 187094 := join (v:=7788586) (i:=128393) (s:=2790) (a:=193) (n:=192) (m:=192) (z:=113217) (w:=73877) t422078_422079 t422079_422080
private theorem t422077_422080 : SumOk 7788586 128393 2790 1 576 79962 := join (v:=7788586) (i:=128393) (s:=2790) (a:=1) (n:=192) (m:=384) (z:=(-107132)) (w:=187094) t422077_422078 t422078_422080
private theorem t422080_422081 : SumOk 7788586 128393 2790 577 192 (-78491) := Fast.checkedFast (by decide +kernel)
private theorem t422081_422082 : SumOk 7788586 128393 2790 769 192 36522 := Fast.checkedFast (by decide +kernel)
private theorem t422080_422082 : SumOk 7788586 128393 2790 577 384 (-41969) := join (v:=7788586) (i:=128393) (s:=2790) (a:=577) (n:=192) (m:=192) (z:=(-78491)) (w:=36522) t422080_422081 t422081_422082
private theorem t422082_422083 : SumOk 7788586 128393 2790 961 192 (-52140) := Fast.checkedFast (by decide +kernel)
private theorem t422083_422084 : SumOk 7788586 128393 2790 1153 192 22989 := Fast.checkedFast (by decide +kernel)
private theorem t422082_422084 : SumOk 7788586 128393 2790 961 384 (-29151) := join (v:=7788586) (i:=128393) (s:=2790) (a:=961) (n:=192) (m:=192) (z:=(-52140)) (w:=22989) t422082_422083 t422083_422084
private theorem t422080_422084 : SumOk 7788586 128393 2790 577 768 (-71120) := join (v:=7788586) (i:=128393) (s:=2790) (a:=577) (n:=384) (m:=384) (z:=(-41969)) (w:=(-29151)) t422080_422082 t422082_422084
private theorem t422077_422084 : SumOk 7788586 128393 2790 1 1344 8842 := join (v:=7788586) (i:=128393) (s:=2790) (a:=1) (n:=576) (m:=768) (z:=79962) (w:=(-71120)) t422077_422080 t422080_422084
private theorem t422084_422085 : SumOk 7788586 128393 2790 1345 192 (-927) := Fast.checkedFast (by decide +kernel)
private theorem t422085_422086 : SumOk 7788586 128393 2790 1537 192 (-13711) := Fast.checkedFast (by decide +kernel)
private theorem t422084_422086 : SumOk 7788586 128393 2790 1345 384 (-14638) := join (v:=7788586) (i:=128393) (s:=2790) (a:=1345) (n:=192) (m:=192) (z:=(-927)) (w:=(-13711)) t422084_422085 t422085_422086
private theorem t422086_422087 : SumOk 7788586 128393 2790 1729 192 2348 := Fast.checkedFast (by decide +kernel)
private theorem t422087_422088 : SumOk 7788586 128393 2790 1921 192 5366 := Fast.checkedFast (by decide +kernel)
private theorem t422086_422088 : SumOk 7788586 128393 2790 1729 384 7714 := join (v:=7788586) (i:=128393) (s:=2790) (a:=1729) (n:=192) (m:=192) (z:=2348) (w:=5366) t422086_422087 t422087_422088
private theorem t422084_422088 : SumOk 7788586 128393 2790 1345 768 (-6924) := join (v:=7788586) (i:=128393) (s:=2790) (a:=1345) (n:=384) (m:=384) (z:=(-14638)) (w:=7714) t422084_422086 t422086_422088
private theorem t422088_422089 : SumOk 7788586 128393 2790 2113 192 390 := Fast.checkedFast (by decide +kernel)
private theorem t422089_422090 : SumOk 7788586 128393 2790 2305 192 1069 := Fast.checkedFast (by decide +kernel)
private theorem t422088_422090 : SumOk 7788586 128393 2790 2113 384 1459 := join (v:=7788586) (i:=128393) (s:=2790) (a:=2113) (n:=192) (m:=192) (z:=390) (w:=1069) t422088_422089 t422089_422090
private theorem t422090_422091 : SumOk 7788586 128393 2790 2497 192 192 := Fast.checkedFast (by decide +kernel)
private theorem t422091_422092 : SumOk 7788586 128393 2790 2689 102 (-3568) := Fast.checkedFast (by decide +kernel)
private theorem t422090_422092 : SumOk 7788586 128393 2790 2497 294 (-3376) := join (v:=7788586) (i:=128393) (s:=2790) (a:=2497) (n:=192) (m:=102) (z:=192) (w:=(-3568)) t422090_422091 t422091_422092
private theorem t422088_422092 : SumOk 7788586 128393 2790 2113 678 (-1917) := join (v:=7788586) (i:=128393) (s:=2790) (a:=2113) (n:=384) (m:=294) (z:=1459) (w:=(-3376)) t422088_422090 t422090_422092
private theorem t422084_422092 : SumOk 7788586 128393 2790 1345 1446 (-8841) := join (v:=7788586) (i:=128393) (s:=2790) (a:=1345) (n:=768) (m:=678) (z:=(-6924)) (w:=(-1917)) t422084_422088 t422088_422092
private theorem t422077_422092 : SumOk 7788586 128393 2790 1 2790 1 := join (v:=7788586) (i:=128393) (s:=2790) (a:=1) (n:=1344) (m:=1446) (z:=8842) (w:=(-8841)) t422077_422084 t422084_422092
public theorem p5 : SumOk 7788586 128393 2790 1 2790 1 := t422077_422092
private theorem t422092_422093 : SumOk 7788222 128399 2790 1 192 (-107140) := Fast.checkedFast (by decide +kernel)
private theorem t422093_422094 : SumOk 7788222 128399 2790 193 192 113204 := Fast.checkedFast (by decide +kernel)
private theorem t422094_422095 : SumOk 7788222 128399 2790 385 192 73879 := Fast.checkedFast (by decide +kernel)
private theorem t422093_422095 : SumOk 7788222 128399 2790 193 384 187083 := join (v:=7788222) (i:=128399) (s:=2790) (a:=193) (n:=192) (m:=192) (z:=113204) (w:=73879) t422093_422094 t422094_422095
private theorem t422092_422095 : SumOk 7788222 128399 2790 1 576 79943 := join (v:=7788222) (i:=128399) (s:=2790) (a:=1) (n:=192) (m:=384) (z:=(-107140)) (w:=187083) t422092_422093 t422093_422095
private theorem t422095_422096 : SumOk 7788222 128399 2790 577 192 (-78482) := Fast.checkedFast (by decide +kernel)
private theorem t422096_422097 : SumOk 7788222 128399 2790 769 192 36517 := Fast.checkedFast (by decide +kernel)
private theorem t422095_422097 : SumOk 7788222 128399 2790 577 384 (-41965) := join (v:=7788222) (i:=128399) (s:=2790) (a:=577) (n:=192) (m:=192) (z:=(-78482)) (w:=36517) t422095_422096 t422096_422097
private theorem t422097_422098 : SumOk 7788222 128399 2790 961 192 (-52144) := Fast.checkedFast (by decide +kernel)
private theorem t422098_422099 : SumOk 7788222 128399 2790 1153 192 22988 := Fast.checkedFast (by decide +kernel)
private theorem t422097_422099 : SumOk 7788222 128399 2790 961 384 (-29156) := join (v:=7788222) (i:=128399) (s:=2790) (a:=961) (n:=192) (m:=192) (z:=(-52144)) (w:=22988) t422097_422098 t422098_422099
private theorem t422095_422099 : SumOk 7788222 128399 2790 577 768 (-71121) := join (v:=7788222) (i:=128399) (s:=2790) (a:=577) (n:=384) (m:=384) (z:=(-41965)) (w:=(-29156)) t422095_422097 t422097_422099
private theorem t422092_422099 : SumOk 7788222 128399 2790 1 1344 8822 := join (v:=7788222) (i:=128399) (s:=2790) (a:=1) (n:=576) (m:=768) (z:=79943) (w:=(-71121)) t422092_422095 t422095_422099
private theorem t422099_422100 : SumOk 7788222 128399 2790 1345 192 (-922) := Fast.checkedFast (by decide +kernel)
private theorem t422100_422101 : SumOk 7788222 128399 2790 1537 192 (-13702) := Fast.checkedFast (by decide +kernel)
private theorem t422099_422101 : SumOk 7788222 128399 2790 1345 384 (-14624) := join (v:=7788222) (i:=128399) (s:=2790) (a:=1345) (n:=192) (m:=192) (z:=(-922)) (w:=(-13702)) t422099_422100 t422100_422101
private theorem t422101_422102 : SumOk 7788222 128399 2790 1729 192 2340 := Fast.checkedFast (by decide +kernel)
private theorem t422102_422103 : SumOk 7788222 128399 2790 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t422101_422103 : SumOk 7788222 128399 2790 1729 384 7707 := join (v:=7788222) (i:=128399) (s:=2790) (a:=1729) (n:=192) (m:=192) (z:=2340) (w:=5367) t422101_422102 t422102_422103
private theorem t422099_422103 : SumOk 7788222 128399 2790 1345 768 (-6917) := join (v:=7788222) (i:=128399) (s:=2790) (a:=1345) (n:=384) (m:=384) (z:=(-14624)) (w:=7707) t422099_422101 t422101_422103
private theorem t422103_422104 : SumOk 7788222 128399 2790 2113 192 400 := Fast.checkedFast (by decide +kernel)
private theorem t422104_422105 : SumOk 7788222 128399 2790 2305 192 1071 := Fast.checkedFast (by decide +kernel)
private theorem t422103_422105 : SumOk 7788222 128399 2790 2113 384 1471 := join (v:=7788222) (i:=128399) (s:=2790) (a:=2113) (n:=192) (m:=192) (z:=400) (w:=1071) t422103_422104 t422104_422105
private theorem t422105_422106 : SumOk 7788222 128399 2790 2497 192 190 := Fast.checkedFast (by decide +kernel)
private theorem t422106_422107 : SumOk 7788222 128399 2790 2689 102 (-3565) := Fast.checkedFast (by decide +kernel)
private theorem t422105_422107 : SumOk 7788222 128399 2790 2497 294 (-3375) := join (v:=7788222) (i:=128399) (s:=2790) (a:=2497) (n:=192) (m:=102) (z:=190) (w:=(-3565)) t422105_422106 t422106_422107
private theorem t422103_422107 : SumOk 7788222 128399 2790 2113 678 (-1904) := join (v:=7788222) (i:=128399) (s:=2790) (a:=2113) (n:=384) (m:=294) (z:=1471) (w:=(-3375)) t422103_422105 t422105_422107
private theorem t422099_422107 : SumOk 7788222 128399 2790 1345 1446 (-8821) := join (v:=7788222) (i:=128399) (s:=2790) (a:=1345) (n:=768) (m:=678) (z:=(-6917)) (w:=(-1904)) t422099_422103 t422103_422107
private theorem t422092_422107 : SumOk 7788222 128399 2790 1 2790 1 := join (v:=7788222) (i:=128399) (s:=2790) (a:=1) (n:=1344) (m:=1446) (z:=8822) (w:=(-8821)) t422092_422099 t422099_422107
public theorem p6 : SumOk 7788222 128399 2790 1 2790 1 := t422092_422107
private theorem t422107_422108 : SumOk 7787494 128411 2790 1 192 (-107159) := Fast.checkedFast (by decide +kernel)
private theorem t422108_422109 : SumOk 7787494 128411 2790 193 192 113231 := Fast.checkedFast (by decide +kernel)
private theorem t422109_422110 : SumOk 7787494 128411 2790 385 192 73887 := Fast.checkedFast (by decide +kernel)
private theorem t422108_422110 : SumOk 7787494 128411 2790 193 384 187118 := join (v:=7787494) (i:=128411) (s:=2790) (a:=193) (n:=192) (m:=192) (z:=113231) (w:=73887) t422108_422109 t422109_422110
private theorem t422107_422110 : SumOk 7787494 128411 2790 1 576 79959 := join (v:=7787494) (i:=128411) (s:=2790) (a:=1) (n:=192) (m:=384) (z:=(-107159)) (w:=187118) t422107_422108 t422108_422110
private theorem t422110_422111 : SumOk 7787494 128411 2790 577 192 (-78479) := Fast.checkedFast (by decide +kernel)
private theorem t422111_422112 : SumOk 7787494 128411 2790 769 192 36526 := Fast.checkedFast (by decide +kernel)
private theorem t422110_422112 : SumOk 7787494 128411 2790 577 384 (-41953) := join (v:=7787494) (i:=128411) (s:=2790) (a:=577) (n:=192) (m:=192) (z:=(-78479)) (w:=36526) t422110_422111 t422111_422112
private theorem t422112_422113 : SumOk 7787494 128411 2790 961 192 (-52123) := Fast.checkedFast (by decide +kernel)
private theorem t422113_422114 : SumOk 7787494 128411 2790 1153 192 22981 := Fast.checkedFast (by decide +kernel)
private theorem t422112_422114 : SumOk 7787494 128411 2790 961 384 (-29142) := join (v:=7787494) (i:=128411) (s:=2790) (a:=961) (n:=192) (m:=192) (z:=(-52123)) (w:=22981) t422112_422113 t422113_422114
private theorem t422110_422114 : SumOk 7787494 128411 2790 577 768 (-71095) := join (v:=7787494) (i:=128411) (s:=2790) (a:=577) (n:=384) (m:=384) (z:=(-41953)) (w:=(-29142)) t422110_422112 t422112_422114
private theorem t422107_422114 : SumOk 7787494 128411 2790 1 1344 8864 := join (v:=7787494) (i:=128411) (s:=2790) (a:=1) (n:=576) (m:=768) (z:=79959) (w:=(-71095)) t422107_422110 t422110_422114
private theorem t422114_422115 : SumOk 7787494 128411 2790 1345 192 (-933) := Fast.checkedFast (by decide +kernel)
private theorem t422115_422116 : SumOk 7787494 128411 2790 1537 192 (-13704) := Fast.checkedFast (by decide +kernel)
private theorem t422114_422116 : SumOk 7787494 128411 2790 1345 384 (-14637) := join (v:=7787494) (i:=128411) (s:=2790) (a:=1345) (n:=192) (m:=192) (z:=(-933)) (w:=(-13704)) t422114_422115 t422115_422116
private theorem t422116_422117 : SumOk 7787494 128411 2790 1729 192 2330 := Fast.checkedFast (by decide +kernel)
private theorem t422117_422118 : SumOk 7787494 128411 2790 1921 192 5369 := Fast.checkedFast (by decide +kernel)
private theorem t422116_422118 : SumOk 7787494 128411 2790 1729 384 7699 := join (v:=7787494) (i:=128411) (s:=2790) (a:=1729) (n:=192) (m:=192) (z:=2330) (w:=5369) t422116_422117 t422117_422118
private theorem t422114_422118 : SumOk 7787494 128411 2790 1345 768 (-6938) := join (v:=7787494) (i:=128411) (s:=2790) (a:=1345) (n:=384) (m:=384) (z:=(-14637)) (w:=7699) t422114_422116 t422116_422118
private theorem t422118_422119 : SumOk 7787494 128411 2790 2113 192 387 := Fast.checkedFast (by decide +kernel)
private theorem t422119_422120 : SumOk 7787494 128411 2790 2305 192 1071 := Fast.checkedFast (by decide +kernel)
private theorem t422118_422120 : SumOk 7787494 128411 2790 2113 384 1458 := join (v:=7787494) (i:=128411) (s:=2790) (a:=2113) (n:=192) (m:=192) (z:=387) (w:=1071) t422118_422119 t422119_422120
private theorem t422120_422121 : SumOk 7787494 128411 2790 2497 192 180 := Fast.checkedFast (by decide +kernel)
private theorem t422121_422122 : SumOk 7787494 128411 2790 2689 102 (-3563) := Fast.checkedFast (by decide +kernel)
private theorem t422120_422122 : SumOk 7787494 128411 2790 2497 294 (-3383) := join (v:=7787494) (i:=128411) (s:=2790) (a:=2497) (n:=192) (m:=102) (z:=180) (w:=(-3563)) t422120_422121 t422121_422122
private theorem t422118_422122 : SumOk 7787494 128411 2790 2113 678 (-1925) := join (v:=7787494) (i:=128411) (s:=2790) (a:=2113) (n:=384) (m:=294) (z:=1458) (w:=(-3383)) t422118_422120 t422120_422122
private theorem t422114_422122 : SumOk 7787494 128411 2790 1345 1446 (-8863) := join (v:=7787494) (i:=128411) (s:=2790) (a:=1345) (n:=768) (m:=678) (z:=(-6938)) (w:=(-1925)) t422114_422118 t422118_422122
private theorem t422107_422122 : SumOk 7787494 128411 2790 1 2790 1 := join (v:=7787494) (i:=128411) (s:=2790) (a:=1) (n:=1344) (m:=1446) (z:=8864) (w:=(-8863)) t422107_422114 t422114_422122
public theorem p7 : SumOk 7787494 128411 2790 1 2790 1 := t422107_422122
private theorem t422122_422123 : SumOk 7787373 128413 2790 1 192 (-107160) := Fast.checkedFast (by decide +kernel)
private theorem t422123_422124 : SumOk 7787373 128413 2790 193 192 113223 := Fast.checkedFast (by decide +kernel)
private theorem t422124_422125 : SumOk 7787373 128413 2790 385 192 73890 := Fast.checkedFast (by decide +kernel)
private theorem t422123_422125 : SumOk 7787373 128413 2790 193 384 187113 := join (v:=7787373) (i:=128413) (s:=2790) (a:=193) (n:=192) (m:=192) (z:=113223) (w:=73890) t422123_422124 t422124_422125
private theorem t422122_422125 : SumOk 7787373 128413 2790 1 576 79953 := join (v:=7787373) (i:=128413) (s:=2790) (a:=1) (n:=192) (m:=384) (z:=(-107160)) (w:=187113) t422122_422123 t422123_422125
private theorem t422125_422126 : SumOk 7787373 128413 2790 577 192 (-78480) := Fast.checkedFast (by decide +kernel)
private theorem t422126_422127 : SumOk 7787373 128413 2790 769 192 36527 := Fast.checkedFast (by decide +kernel)
private theorem t422125_422127 : SumOk 7787373 128413 2790 577 384 (-41953) := join (v:=7787373) (i:=128413) (s:=2790) (a:=577) (n:=192) (m:=192) (z:=(-78480)) (w:=36527) t422125_422126 t422126_422127
private theorem t422127_422128 : SumOk 7787373 128413 2790 961 192 (-52117) := Fast.checkedFast (by decide +kernel)
private theorem t422128_422129 : SumOk 7787373 128413 2790 1153 192 22977 := Fast.checkedFast (by decide +kernel)
private theorem t422127_422129 : SumOk 7787373 128413 2790 961 384 (-29140) := join (v:=7787373) (i:=128413) (s:=2790) (a:=961) (n:=192) (m:=192) (z:=(-52117)) (w:=22977) t422127_422128 t422128_422129
private theorem t422125_422129 : SumOk 7787373 128413 2790 577 768 (-71093) := join (v:=7787373) (i:=128413) (s:=2790) (a:=577) (n:=384) (m:=384) (z:=(-41953)) (w:=(-29140)) t422125_422127 t422127_422129
private theorem t422122_422129 : SumOk 7787373 128413 2790 1 1344 8860 := join (v:=7787373) (i:=128413) (s:=2790) (a:=1) (n:=576) (m:=768) (z:=79953) (w:=(-71093)) t422122_422125 t422125_422129
private theorem t422129_422130 : SumOk 7787373 128413 2790 1345 192 (-924) := Fast.checkedFast (by decide +kernel)
private theorem t422130_422131 : SumOk 7787373 128413 2790 1537 192 (-13704) := Fast.checkedFast (by decide +kernel)
private theorem t422129_422131 : SumOk 7787373 128413 2790 1345 384 (-14628) := join (v:=7787373) (i:=128413) (s:=2790) (a:=1345) (n:=192) (m:=192) (z:=(-924)) (w:=(-13704)) t422129_422130 t422130_422131
private theorem t422131_422132 : SumOk 7787373 128413 2790 1729 192 2330 := Fast.checkedFast (by decide +kernel)
private theorem t422132_422133 : SumOk 7787373 128413 2790 1921 192 5370 := Fast.checkedFast (by decide +kernel)
private theorem t422131_422133 : SumOk 7787373 128413 2790 1729 384 7700 := join (v:=7787373) (i:=128413) (s:=2790) (a:=1729) (n:=192) (m:=192) (z:=2330) (w:=5370) t422131_422132 t422132_422133
private theorem t422129_422133 : SumOk 7787373 128413 2790 1345 768 (-6928) := join (v:=7787373) (i:=128413) (s:=2790) (a:=1345) (n:=384) (m:=384) (z:=(-14628)) (w:=7700) t422129_422131 t422131_422133
private theorem t422133_422134 : SumOk 7787373 128413 2790 2113 192 385 := Fast.checkedFast (by decide +kernel)
private theorem t422134_422135 : SumOk 7787373 128413 2790 2305 192 1069 := Fast.checkedFast (by decide +kernel)
private theorem t422133_422135 : SumOk 7787373 128413 2790 2113 384 1454 := join (v:=7787373) (i:=128413) (s:=2790) (a:=2113) (n:=192) (m:=192) (z:=385) (w:=1069) t422133_422134 t422134_422135
private theorem t422135_422136 : SumOk 7787373 128413 2790 2497 192 181 := Fast.checkedFast (by decide +kernel)
private theorem t422136_422137 : SumOk 7787373 128413 2790 2689 102 (-3566) := Fast.checkedFast (by decide +kernel)
private theorem t422135_422137 : SumOk 7787373 128413 2790 2497 294 (-3385) := join (v:=7787373) (i:=128413) (s:=2790) (a:=2497) (n:=192) (m:=102) (z:=181) (w:=(-3566)) t422135_422136 t422136_422137
private theorem t422133_422137 : SumOk 7787373 128413 2790 2113 678 (-1931) := join (v:=7787373) (i:=128413) (s:=2790) (a:=2113) (n:=384) (m:=294) (z:=1454) (w:=(-3385)) t422133_422135 t422135_422137
private theorem t422129_422137 : SumOk 7787373 128413 2790 1345 1446 (-8859) := join (v:=7787373) (i:=128413) (s:=2790) (a:=1345) (n:=768) (m:=678) (z:=(-6928)) (w:=(-1931)) t422129_422133 t422133_422137
private theorem t422122_422137 : SumOk 7787373 128413 2790 1 2790 1 := join (v:=7787373) (i:=128413) (s:=2790) (a:=1) (n:=1344) (m:=1446) (z:=8860) (w:=(-8859)) t422122_422129 t422129_422137
public theorem p8 : SumOk 7787373 128413 2790 1 2790 1 := t422122_422137
private theorem t422137_422138 : SumOk 7786282 128431 2790 1 192 (-107106) := Fast.checkedFast (by decide +kernel)
private theorem t422138_422139 : SumOk 7786282 128431 2790 193 192 113176 := Fast.checkedFast (by decide +kernel)
private theorem t422139_422140 : SumOk 7786282 128431 2790 385 192 73879 := Fast.checkedFast (by decide +kernel)
private theorem t422138_422140 : SumOk 7786282 128431 2790 193 384 187055 := join (v:=7786282) (i:=128431) (s:=2790) (a:=193) (n:=192) (m:=192) (z:=113176) (w:=73879) t422138_422139 t422139_422140
private theorem t422137_422140 : SumOk 7786282 128431 2790 1 576 79949 := join (v:=7786282) (i:=128431) (s:=2790) (a:=1) (n:=192) (m:=384) (z:=(-107106)) (w:=187055) t422137_422138 t422138_422140
private theorem t422140_422141 : SumOk 7786282 128431 2790 577 192 (-78476) := Fast.checkedFast (by decide +kernel)
private theorem t422141_422142 : SumOk 7786282 128431 2790 769 192 36521 := Fast.checkedFast (by decide +kernel)
private theorem t422140_422142 : SumOk 7786282 128431 2790 577 384 (-41955) := join (v:=7786282) (i:=128431) (s:=2790) (a:=577) (n:=192) (m:=192) (z:=(-78476)) (w:=36521) t422140_422141 t422141_422142
private theorem t422142_422143 : SumOk 7786282 128431 2790 961 192 (-52120) := Fast.checkedFast (by decide +kernel)
private theorem t422143_422144 : SumOk 7786282 128431 2790 1153 192 22982 := Fast.checkedFast (by decide +kernel)
private theorem t422142_422144 : SumOk 7786282 128431 2790 961 384 (-29138) := join (v:=7786282) (i:=128431) (s:=2790) (a:=961) (n:=192) (m:=192) (z:=(-52120)) (w:=22982) t422142_422143 t422143_422144
private theorem t422140_422144 : SumOk 7786282 128431 2790 577 768 (-71093) := join (v:=7786282) (i:=128431) (s:=2790) (a:=577) (n:=384) (m:=384) (z:=(-41955)) (w:=(-29138)) t422140_422142 t422142_422144
private theorem t422137_422144 : SumOk 7786282 128431 2790 1 1344 8856 := join (v:=7786282) (i:=128431) (s:=2790) (a:=1) (n:=576) (m:=768) (z:=79949) (w:=(-71093)) t422137_422140 t422140_422144
private theorem t422144_422145 : SumOk 7786282 128431 2790 1345 192 (-920) := Fast.checkedFast (by decide +kernel)
private theorem t422145_422146 : SumOk 7786282 128431 2790 1537 192 (-13702) := Fast.checkedFast (by decide +kernel)
private theorem t422144_422146 : SumOk 7786282 128431 2790 1345 384 (-14622) := join (v:=7786282) (i:=128431) (s:=2790) (a:=1345) (n:=192) (m:=192) (z:=(-920)) (w:=(-13702)) t422144_422145 t422145_422146
private theorem t422146_422147 : SumOk 7786282 128431 2790 1729 192 2324 := Fast.checkedFast (by decide +kernel)
private theorem t422147_422148 : SumOk 7786282 128431 2790 1921 192 5356 := Fast.checkedFast (by decide +kernel)
private theorem t422146_422148 : SumOk 7786282 128431 2790 1729 384 7680 := join (v:=7786282) (i:=128431) (s:=2790) (a:=1729) (n:=192) (m:=192) (z:=2324) (w:=5356) t422146_422147 t422147_422148
private theorem t422144_422148 : SumOk 7786282 128431 2790 1345 768 (-6942) := join (v:=7786282) (i:=128431) (s:=2790) (a:=1345) (n:=384) (m:=384) (z:=(-14622)) (w:=7680) t422144_422146 t422146_422148
private theorem t422148_422149 : SumOk 7786282 128431 2790 2113 192 404 := Fast.checkedFast (by decide +kernel)
private theorem t422149_422150 : SumOk 7786282 128431 2790 2305 192 1063 := Fast.checkedFast (by decide +kernel)
private theorem t422148_422150 : SumOk 7786282 128431 2790 2113 384 1467 := join (v:=7786282) (i:=128431) (s:=2790) (a:=2113) (n:=192) (m:=192) (z:=404) (w:=1063) t422148_422149 t422149_422150
private theorem t422150_422151 : SumOk 7786282 128431 2790 2497 192 175 := Fast.checkedFast (by decide +kernel)
private theorem t422151_422152 : SumOk 7786282 128431 2790 2689 102 (-3555) := Fast.checkedFast (by decide +kernel)
private theorem t422150_422152 : SumOk 7786282 128431 2790 2497 294 (-3380) := join (v:=7786282) (i:=128431) (s:=2790) (a:=2497) (n:=192) (m:=102) (z:=175) (w:=(-3555)) t422150_422151 t422151_422152
private theorem t422148_422152 : SumOk 7786282 128431 2790 2113 678 (-1913) := join (v:=7786282) (i:=128431) (s:=2790) (a:=2113) (n:=384) (m:=294) (z:=1467) (w:=(-3380)) t422148_422150 t422150_422152
private theorem t422144_422152 : SumOk 7786282 128431 2790 1345 1446 (-8855) := join (v:=7786282) (i:=128431) (s:=2790) (a:=1345) (n:=768) (m:=678) (z:=(-6942)) (w:=(-1913)) t422144_422148 t422148_422152
private theorem t422137_422152 : SumOk 7786282 128431 2790 1 2790 1 := join (v:=7786282) (i:=128431) (s:=2790) (a:=1) (n:=1344) (m:=1446) (z:=8856) (w:=(-8855)) t422137_422144 t422144_422152
public theorem p9 : SumOk 7786282 128431 2790 1 2790 1 := t422137_422152
private theorem t422152_422153 : SumOk 7785918 128437 2790 1 192 (-107115) := Fast.checkedFast (by decide +kernel)
private theorem t422153_422154 : SumOk 7785918 128437 2790 193 192 113176 := Fast.checkedFast (by decide +kernel)
private theorem t422154_422155 : SumOk 7785918 128437 2790 385 192 73882 := Fast.checkedFast (by decide +kernel)
private theorem t422153_422155 : SumOk 7785918 128437 2790 193 384 187058 := join (v:=7785918) (i:=128437) (s:=2790) (a:=193) (n:=192) (m:=192) (z:=113176) (w:=73882) t422153_422154 t422154_422155
private theorem t422152_422155 : SumOk 7785918 128437 2790 1 576 79943 := join (v:=7785918) (i:=128437) (s:=2790) (a:=1) (n:=192) (m:=384) (z:=(-107115)) (w:=187058) t422152_422153 t422153_422155
private theorem t422155_422156 : SumOk 7785918 128437 2790 577 192 (-78468) := Fast.checkedFast (by decide +kernel)
private theorem t422156_422157 : SumOk 7785918 128437 2790 769 192 36519 := Fast.checkedFast (by decide +kernel)
private theorem t422155_422157 : SumOk 7785918 128437 2790 577 384 (-41949) := join (v:=7785918) (i:=128437) (s:=2790) (a:=577) (n:=192) (m:=192) (z:=(-78468)) (w:=36519) t422155_422156 t422156_422157
private theorem t422157_422158 : SumOk 7785918 128437 2790 961 192 (-52121) := Fast.checkedFast (by decide +kernel)
private theorem t422158_422159 : SumOk 7785918 128437 2790 1153 192 22977 := Fast.checkedFast (by decide +kernel)
private theorem t422157_422159 : SumOk 7785918 128437 2790 961 384 (-29144) := join (v:=7785918) (i:=128437) (s:=2790) (a:=961) (n:=192) (m:=192) (z:=(-52121)) (w:=22977) t422157_422158 t422158_422159
private theorem t422155_422159 : SumOk 7785918 128437 2790 577 768 (-71093) := join (v:=7785918) (i:=128437) (s:=2790) (a:=577) (n:=384) (m:=384) (z:=(-41949)) (w:=(-29144)) t422155_422157 t422157_422159
private theorem t422152_422159 : SumOk 7785918 128437 2790 1 1344 8850 := join (v:=7785918) (i:=128437) (s:=2790) (a:=1) (n:=576) (m:=768) (z:=79943) (w:=(-71093)) t422152_422155 t422155_422159
private theorem t422159_422160 : SumOk 7785918 128437 2790 1345 192 (-917) := Fast.checkedFast (by decide +kernel)
private theorem t422160_422161 : SumOk 7785918 128437 2790 1537 192 (-13707) := Fast.checkedFast (by decide +kernel)
private theorem t422159_422161 : SumOk 7785918 128437 2790 1345 384 (-14624) := join (v:=7785918) (i:=128437) (s:=2790) (a:=1345) (n:=192) (m:=192) (z:=(-917)) (w:=(-13707)) t422159_422160 t422160_422161
private theorem t422161_422162 : SumOk 7785918 128437 2790 1729 192 2323 := Fast.checkedFast (by decide +kernel)
private theorem t422162_422163 : SumOk 7785918 128437 2790 1921 192 5359 := Fast.checkedFast (by decide +kernel)
private theorem t422161_422163 : SumOk 7785918 128437 2790 1729 384 7682 := join (v:=7785918) (i:=128437) (s:=2790) (a:=1729) (n:=192) (m:=192) (z:=2323) (w:=5359) t422161_422162 t422162_422163
private theorem t422159_422163 : SumOk 7785918 128437 2790 1345 768 (-6942) := join (v:=7785918) (i:=128437) (s:=2790) (a:=1345) (n:=384) (m:=384) (z:=(-14624)) (w:=7682) t422159_422161 t422161_422163
private theorem t422163_422164 : SumOk 7785918 128437 2790 2113 192 410 := Fast.checkedFast (by decide +kernel)
private theorem t422164_422165 : SumOk 7785918 128437 2790 2305 192 1065 := Fast.checkedFast (by decide +kernel)
private theorem t422163_422165 : SumOk 7785918 128437 2790 2113 384 1475 := join (v:=7785918) (i:=128437) (s:=2790) (a:=2113) (n:=192) (m:=192) (z:=410) (w:=1065) t422163_422164 t422164_422165
private theorem t422165_422166 : SumOk 7785918 128437 2790 2497 192 167 := Fast.checkedFast (by decide +kernel)
private theorem t422166_422167 : SumOk 7785918 128437 2790 2689 102 (-3549) := Fast.checkedFast (by decide +kernel)
private theorem t422165_422167 : SumOk 7785918 128437 2790 2497 294 (-3382) := join (v:=7785918) (i:=128437) (s:=2790) (a:=2497) (n:=192) (m:=102) (z:=167) (w:=(-3549)) t422165_422166 t422166_422167
private theorem t422163_422167 : SumOk 7785918 128437 2790 2113 678 (-1907) := join (v:=7785918) (i:=128437) (s:=2790) (a:=2113) (n:=384) (m:=294) (z:=1475) (w:=(-3382)) t422163_422165 t422165_422167
private theorem t422159_422167 : SumOk 7785918 128437 2790 1345 1446 (-8849) := join (v:=7785918) (i:=128437) (s:=2790) (a:=1345) (n:=768) (m:=678) (z:=(-6942)) (w:=(-1907)) t422159_422163 t422163_422167
private theorem t422152_422167 : SumOk 7785918 128437 2790 1 2790 1 := join (v:=7785918) (i:=128437) (s:=2790) (a:=1) (n:=1344) (m:=1446) (z:=8850) (w:=(-8849)) t422152_422159 t422159_422167
public theorem p10 : SumOk 7785918 128437 2790 1 2790 1 := t422152_422167
private theorem t422167_422168 : SumOk 7785191 128449 2790 1 192 (-107107) := Fast.checkedFast (by decide +kernel)
private theorem t422168_422169 : SumOk 7785191 128449 2790 193 192 113181 := Fast.checkedFast (by decide +kernel)
private theorem t422169_422170 : SumOk 7785191 128449 2790 385 192 73845 := Fast.checkedFast (by decide +kernel)
private theorem t422168_422170 : SumOk 7785191 128449 2790 193 384 187026 := join (v:=7785191) (i:=128449) (s:=2790) (a:=193) (n:=192) (m:=192) (z:=113181) (w:=73845) t422168_422169 t422169_422170
private theorem t422167_422170 : SumOk 7785191 128449 2790 1 576 79919 := join (v:=7785191) (i:=128449) (s:=2790) (a:=1) (n:=192) (m:=384) (z:=(-107107)) (w:=187026) t422167_422168 t422168_422170
private theorem t422170_422171 : SumOk 7785191 128449 2790 577 192 (-78449) := Fast.checkedFast (by decide +kernel)
private theorem t422171_422172 : SumOk 7785191 128449 2790 769 192 36516 := Fast.checkedFast (by decide +kernel)
private theorem t422170_422172 : SumOk 7785191 128449 2790 577 384 (-41933) := join (v:=7785191) (i:=128449) (s:=2790) (a:=577) (n:=192) (m:=192) (z:=(-78449)) (w:=36516) t422170_422171 t422171_422172
private theorem t422172_422173 : SumOk 7785191 128449 2790 961 192 (-52112) := Fast.checkedFast (by decide +kernel)
private theorem t422173_422174 : SumOk 7785191 128449 2790 1153 192 22977 := Fast.checkedFast (by decide +kernel)
private theorem t422172_422174 : SumOk 7785191 128449 2790 961 384 (-29135) := join (v:=7785191) (i:=128449) (s:=2790) (a:=961) (n:=192) (m:=192) (z:=(-52112)) (w:=22977) t422172_422173 t422173_422174
private theorem t422170_422174 : SumOk 7785191 128449 2790 577 768 (-71068) := join (v:=7785191) (i:=128449) (s:=2790) (a:=577) (n:=384) (m:=384) (z:=(-41933)) (w:=(-29135)) t422170_422172 t422172_422174
private theorem t422167_422174 : SumOk 7785191 128449 2790 1 1344 8851 := join (v:=7785191) (i:=128449) (s:=2790) (a:=1) (n:=576) (m:=768) (z:=79919) (w:=(-71068)) t422167_422170 t422170_422174
private theorem t422174_422175 : SumOk 7785191 128449 2790 1345 192 (-920) := Fast.checkedFast (by decide +kernel)
private theorem t422175_422176 : SumOk 7785191 128449 2790 1537 192 (-13702) := Fast.checkedFast (by decide +kernel)
private theorem t422174_422176 : SumOk 7785191 128449 2790 1345 384 (-14622) := join (v:=7785191) (i:=128449) (s:=2790) (a:=1345) (n:=192) (m:=192) (z:=(-920)) (w:=(-13702)) t422174_422175 t422175_422176
private theorem t422176_422177 : SumOk 7785191 128449 2790 1729 192 2326 := Fast.checkedFast (by decide +kernel)
private theorem t422177_422178 : SumOk 7785191 128449 2790 1921 192 5355 := Fast.checkedFast (by decide +kernel)
private theorem t422176_422178 : SumOk 7785191 128449 2790 1729 384 7681 := join (v:=7785191) (i:=128449) (s:=2790) (a:=1729) (n:=192) (m:=192) (z:=2326) (w:=5355) t422176_422177 t422177_422178
private theorem t422174_422178 : SumOk 7785191 128449 2790 1345 768 (-6941) := join (v:=7785191) (i:=128449) (s:=2790) (a:=1345) (n:=384) (m:=384) (z:=(-14622)) (w:=7681) t422174_422176 t422176_422178
private theorem t422178_422179 : SumOk 7785191 128449 2790 2113 192 411 := Fast.checkedFast (by decide +kernel)
private theorem t422179_422180 : SumOk 7785191 128449 2790 2305 192 1065 := Fast.checkedFast (by decide +kernel)
private theorem t422178_422180 : SumOk 7785191 128449 2790 2113 384 1476 := join (v:=7785191) (i:=128449) (s:=2790) (a:=2113) (n:=192) (m:=192) (z:=411) (w:=1065) t422178_422179 t422179_422180
private theorem t422180_422181 : SumOk 7785191 128449 2790 2497 192 157 := Fast.checkedFast (by decide +kernel)
private theorem t422181_422182 : SumOk 7785191 128449 2790 2689 102 (-3542) := Fast.checkedFast (by decide +kernel)
private theorem t422180_422182 : SumOk 7785191 128449 2790 2497 294 (-3385) := join (v:=7785191) (i:=128449) (s:=2790) (a:=2497) (n:=192) (m:=102) (z:=157) (w:=(-3542)) t422180_422181 t422181_422182
private theorem t422178_422182 : SumOk 7785191 128449 2790 2113 678 (-1909) := join (v:=7785191) (i:=128449) (s:=2790) (a:=2113) (n:=384) (m:=294) (z:=1476) (w:=(-3385)) t422178_422180 t422180_422182
private theorem t422174_422182 : SumOk 7785191 128449 2790 1345 1446 (-8850) := join (v:=7785191) (i:=128449) (s:=2790) (a:=1345) (n:=768) (m:=678) (z:=(-6941)) (w:=(-1909)) t422174_422178 t422178_422182
private theorem t422167_422182 : SumOk 7785191 128449 2790 1 2790 1 := join (v:=7785191) (i:=128449) (s:=2790) (a:=1) (n:=1344) (m:=1446) (z:=8851) (w:=(-8850)) t422167_422174 t422174_422182
public theorem p11 : SumOk 7785191 128449 2790 1 2790 1 := t422167_422182
private theorem t422182_422183 : SumOk 7784463 128461 2790 1 192 (-107105) := Fast.checkedFast (by decide +kernel)
private theorem t422183_422184 : SumOk 7784463 128461 2790 193 192 113182 := Fast.checkedFast (by decide +kernel)
private theorem t422184_422185 : SumOk 7784463 128461 2790 385 192 73839 := Fast.checkedFast (by decide +kernel)
private theorem t422183_422185 : SumOk 7784463 128461 2790 193 384 187021 := join (v:=7784463) (i:=128461) (s:=2790) (a:=193) (n:=192) (m:=192) (z:=113182) (w:=73839) t422183_422184 t422184_422185
private theorem t422182_422185 : SumOk 7784463 128461 2790 1 576 79916 := join (v:=7784463) (i:=128461) (s:=2790) (a:=1) (n:=192) (m:=384) (z:=(-107105)) (w:=187021) t422182_422183 t422183_422185
private theorem t422185_422186 : SumOk 7784463 128461 2790 577 192 (-78436) := Fast.checkedFast (by decide +kernel)
private theorem t422186_422187 : SumOk 7784463 128461 2790 769 192 36515 := Fast.checkedFast (by decide +kernel)
private theorem t422185_422187 : SumOk 7784463 128461 2790 577 384 (-41921) := join (v:=7784463) (i:=128461) (s:=2790) (a:=577) (n:=192) (m:=192) (z:=(-78436)) (w:=36515) t422185_422186 t422186_422187
private theorem t422187_422188 : SumOk 7784463 128461 2790 961 192 (-52109) := Fast.checkedFast (by decide +kernel)
private theorem t422188_422189 : SumOk 7784463 128461 2790 1153 192 22960 := Fast.checkedFast (by decide +kernel)
private theorem t422187_422189 : SumOk 7784463 128461 2790 961 384 (-29149) := join (v:=7784463) (i:=128461) (s:=2790) (a:=961) (n:=192) (m:=192) (z:=(-52109)) (w:=22960) t422187_422188 t422188_422189
private theorem t422185_422189 : SumOk 7784463 128461 2790 577 768 (-71070) := join (v:=7784463) (i:=128461) (s:=2790) (a:=577) (n:=384) (m:=384) (z:=(-41921)) (w:=(-29149)) t422185_422187 t422187_422189
private theorem t422182_422189 : SumOk 7784463 128461 2790 1 1344 8846 := join (v:=7784463) (i:=128461) (s:=2790) (a:=1) (n:=576) (m:=768) (z:=79916) (w:=(-71070)) t422182_422185 t422185_422189
private theorem t422189_422190 : SumOk 7784463 128461 2790 1345 192 (-926) := Fast.checkedFast (by decide +kernel)
private theorem t422190_422191 : SumOk 7784463 128461 2790 1537 192 (-13703) := Fast.checkedFast (by decide +kernel)
private theorem t422189_422191 : SumOk 7784463 128461 2790 1345 384 (-14629) := join (v:=7784463) (i:=128461) (s:=2790) (a:=1345) (n:=192) (m:=192) (z:=(-926)) (w:=(-13703)) t422189_422190 t422190_422191
private theorem t422191_422192 : SumOk 7784463 128461 2790 1729 192 2329 := Fast.checkedFast (by decide +kernel)
private theorem t422192_422193 : SumOk 7784463 128461 2790 1921 192 5366 := Fast.checkedFast (by decide +kernel)
private theorem t422191_422193 : SumOk 7784463 128461 2790 1729 384 7695 := join (v:=7784463) (i:=128461) (s:=2790) (a:=1729) (n:=192) (m:=192) (z:=2329) (w:=5366) t422191_422192 t422192_422193
private theorem t422189_422193 : SumOk 7784463 128461 2790 1345 768 (-6934) := join (v:=7784463) (i:=128461) (s:=2790) (a:=1345) (n:=384) (m:=384) (z:=(-14629)) (w:=7695) t422189_422191 t422191_422193
private theorem t422193_422194 : SumOk 7784463 128461 2790 2113 192 418 := Fast.checkedFast (by decide +kernel)
private theorem t422194_422195 : SumOk 7784463 128461 2790 2305 192 1068 := Fast.checkedFast (by decide +kernel)
private theorem t422193_422195 : SumOk 7784463 128461 2790 2113 384 1486 := join (v:=7784463) (i:=128461) (s:=2790) (a:=2113) (n:=192) (m:=192) (z:=418) (w:=1068) t422193_422194 t422194_422195
private theorem t422195_422196 : SumOk 7784463 128461 2790 2497 192 147 := Fast.checkedFast (by decide +kernel)
private theorem t422196_422197 : SumOk 7784463 128461 2790 2689 102 (-3544) := Fast.checkedFast (by decide +kernel)
private theorem t422195_422197 : SumOk 7784463 128461 2790 2497 294 (-3397) := join (v:=7784463) (i:=128461) (s:=2790) (a:=2497) (n:=192) (m:=102) (z:=147) (w:=(-3544)) t422195_422196 t422196_422197
private theorem t422193_422197 : SumOk 7784463 128461 2790 2113 678 (-1911) := join (v:=7784463) (i:=128461) (s:=2790) (a:=2113) (n:=384) (m:=294) (z:=1486) (w:=(-3397)) t422193_422195 t422195_422197
private theorem t422189_422197 : SumOk 7784463 128461 2790 1345 1446 (-8845) := join (v:=7784463) (i:=128461) (s:=2790) (a:=1345) (n:=768) (m:=678) (z:=(-6934)) (w:=(-1911)) t422189_422193 t422193_422197
private theorem t422182_422197 : SumOk 7784463 128461 2790 1 2790 1 := join (v:=7784463) (i:=128461) (s:=2790) (a:=1) (n:=1344) (m:=1446) (z:=8846) (w:=(-8845)) t422182_422189 t422189_422197
public theorem p12 : SumOk 7784463 128461 2790 1 2790 1 := t422182_422197
private theorem t422197_422198 : SumOk 7784100 128467 2790 1 192 (-107129) := Fast.checkedFast (by decide +kernel)
private theorem t422198_422199 : SumOk 7784100 128467 2790 193 192 113187 := Fast.checkedFast (by decide +kernel)
private theorem t422199_422200 : SumOk 7784100 128467 2790 385 192 73841 := Fast.checkedFast (by decide +kernel)
private theorem t422198_422200 : SumOk 7784100 128467 2790 193 384 187028 := join (v:=7784100) (i:=128467) (s:=2790) (a:=193) (n:=192) (m:=192) (z:=113187) (w:=73841) t422198_422199 t422199_422200
private theorem t422197_422200 : SumOk 7784100 128467 2790 1 576 79899 := join (v:=7784100) (i:=128467) (s:=2790) (a:=1) (n:=192) (m:=384) (z:=(-107129)) (w:=187028) t422197_422198 t422198_422200
private theorem t422200_422201 : SumOk 7784100 128467 2790 577 192 (-78411) := Fast.checkedFast (by decide +kernel)
private theorem t422201_422202 : SumOk 7784100 128467 2790 769 192 36514 := Fast.checkedFast (by decide +kernel)
private theorem t422200_422202 : SumOk 7784100 128467 2790 577 384 (-41897) := join (v:=7784100) (i:=128467) (s:=2790) (a:=577) (n:=192) (m:=192) (z:=(-78411)) (w:=36514) t422200_422201 t422201_422202
private theorem t422202_422203 : SumOk 7784100 128467 2790 961 192 (-52095) := Fast.checkedFast (by decide +kernel)
private theorem t422203_422204 : SumOk 7784100 128467 2790 1153 192 22965 := Fast.checkedFast (by decide +kernel)
private theorem t422202_422204 : SumOk 7784100 128467 2790 961 384 (-29130) := join (v:=7784100) (i:=128467) (s:=2790) (a:=961) (n:=192) (m:=192) (z:=(-52095)) (w:=22965) t422202_422203 t422203_422204
private theorem t422200_422204 : SumOk 7784100 128467 2790 577 768 (-71027) := join (v:=7784100) (i:=128467) (s:=2790) (a:=577) (n:=384) (m:=384) (z:=(-41897)) (w:=(-29130)) t422200_422202 t422202_422204
private theorem t422197_422204 : SumOk 7784100 128467 2790 1 1344 8872 := join (v:=7784100) (i:=128467) (s:=2790) (a:=1) (n:=576) (m:=768) (z:=79899) (w:=(-71027)) t422197_422200 t422200_422204
private theorem t422204_422205 : SumOk 7784100 128467 2790 1345 192 (-932) := Fast.checkedFast (by decide +kernel)
private theorem t422205_422206 : SumOk 7784100 128467 2790 1537 192 (-13700) := Fast.checkedFast (by decide +kernel)
private theorem t422204_422206 : SumOk 7784100 128467 2790 1345 384 (-14632) := join (v:=7784100) (i:=128467) (s:=2790) (a:=1345) (n:=192) (m:=192) (z:=(-932)) (w:=(-13700)) t422204_422205 t422205_422206
private theorem t422206_422207 : SumOk 7784100 128467 2790 1729 192 2321 := Fast.checkedFast (by decide +kernel)
private theorem t422207_422208 : SumOk 7784100 128467 2790 1921 192 5356 := Fast.checkedFast (by decide +kernel)
private theorem t422206_422208 : SumOk 7784100 128467 2790 1729 384 7677 := join (v:=7784100) (i:=128467) (s:=2790) (a:=1729) (n:=192) (m:=192) (z:=2321) (w:=5356) t422206_422207 t422207_422208
private theorem t422204_422208 : SumOk 7784100 128467 2790 1345 768 (-6955) := join (v:=7784100) (i:=128467) (s:=2790) (a:=1345) (n:=384) (m:=384) (z:=(-14632)) (w:=7677) t422204_422206 t422206_422208
private theorem t422208_422209 : SumOk 7784100 128467 2790 2113 192 406 := Fast.checkedFast (by decide +kernel)
private theorem t422209_422210 : SumOk 7784100 128467 2790 2305 192 1061 := Fast.checkedFast (by decide +kernel)
private theorem t422208_422210 : SumOk 7784100 128467 2790 2113 384 1467 := join (v:=7784100) (i:=128467) (s:=2790) (a:=2113) (n:=192) (m:=192) (z:=406) (w:=1061) t422208_422209 t422209_422210
private theorem t422210_422211 : SumOk 7784100 128467 2790 2497 192 157 := Fast.checkedFast (by decide +kernel)
private theorem t422211_422212 : SumOk 7784100 128467 2790 2689 102 (-3540) := Fast.checkedFast (by decide +kernel)
private theorem t422210_422212 : SumOk 7784100 128467 2790 2497 294 (-3383) := join (v:=7784100) (i:=128467) (s:=2790) (a:=2497) (n:=192) (m:=102) (z:=157) (w:=(-3540)) t422210_422211 t422211_422212
private theorem t422208_422212 : SumOk 7784100 128467 2790 2113 678 (-1916) := join (v:=7784100) (i:=128467) (s:=2790) (a:=2113) (n:=384) (m:=294) (z:=1467) (w:=(-3383)) t422208_422210 t422210_422212
private theorem t422204_422212 : SumOk 7784100 128467 2790 1345 1446 (-8871) := join (v:=7784100) (i:=128467) (s:=2790) (a:=1345) (n:=768) (m:=678) (z:=(-6955)) (w:=(-1916)) t422204_422208 t422208_422212
private theorem t422197_422212 : SumOk 7784100 128467 2790 1 2790 1 := join (v:=7784100) (i:=128467) (s:=2790) (a:=1) (n:=1344) (m:=1446) (z:=8872) (w:=(-8871)) t422197_422204 t422204_422212
public theorem p13 : SumOk 7784100 128467 2790 1 2790 1 := t422197_422212
private theorem t422212_422213 : SumOk 7783736 128473 2789 1 192 (-107131) := Fast.checkedFast (by decide +kernel)
private theorem t422213_422214 : SumOk 7783736 128473 2789 193 192 113189 := Fast.checkedFast (by decide +kernel)
private theorem t422214_422215 : SumOk 7783736 128473 2789 385 192 73838 := Fast.checkedFast (by decide +kernel)
private theorem t422213_422215 : SumOk 7783736 128473 2789 193 384 187027 := join (v:=7783736) (i:=128473) (s:=2789) (a:=193) (n:=192) (m:=192) (z:=113189) (w:=73838) t422213_422214 t422214_422215
private theorem t422212_422215 : SumOk 7783736 128473 2789 1 576 79896 := join (v:=7783736) (i:=128473) (s:=2789) (a:=1) (n:=192) (m:=384) (z:=(-107131)) (w:=187027) t422212_422213 t422213_422215
private theorem t422215_422216 : SumOk 7783736 128473 2789 577 192 (-78432) := Fast.checkedFast (by decide +kernel)
private theorem t422216_422217 : SumOk 7783736 128473 2789 769 192 36512 := Fast.checkedFast (by decide +kernel)
private theorem t422215_422217 : SumOk 7783736 128473 2789 577 384 (-41920) := join (v:=7783736) (i:=128473) (s:=2789) (a:=577) (n:=192) (m:=192) (z:=(-78432)) (w:=36512) t422215_422216 t422216_422217
private theorem t422217_422218 : SumOk 7783736 128473 2789 961 192 (-52113) := Fast.checkedFast (by decide +kernel)
private theorem t422218_422219 : SumOk 7783736 128473 2789 1153 192 22970 := Fast.checkedFast (by decide +kernel)
private theorem t422217_422219 : SumOk 7783736 128473 2789 961 384 (-29143) := join (v:=7783736) (i:=128473) (s:=2789) (a:=961) (n:=192) (m:=192) (z:=(-52113)) (w:=22970) t422217_422218 t422218_422219
private theorem t422215_422219 : SumOk 7783736 128473 2789 577 768 (-71063) := join (v:=7783736) (i:=128473) (s:=2789) (a:=577) (n:=384) (m:=384) (z:=(-41920)) (w:=(-29143)) t422215_422217 t422217_422219
private theorem t422212_422219 : SumOk 7783736 128473 2789 1 1344 8833 := join (v:=7783736) (i:=128473) (s:=2789) (a:=1) (n:=576) (m:=768) (z:=79896) (w:=(-71063)) t422212_422215 t422215_422219
private theorem t422219_422220 : SumOk 7783736 128473 2789 1345 192 (-924) := Fast.checkedFast (by decide +kernel)
private theorem t422220_422221 : SumOk 7783736 128473 2789 1537 192 (-13700) := Fast.checkedFast (by decide +kernel)
private theorem t422219_422221 : SumOk 7783736 128473 2789 1345 384 (-14624) := join (v:=7783736) (i:=128473) (s:=2789) (a:=1345) (n:=192) (m:=192) (z:=(-924)) (w:=(-13700)) t422219_422220 t422220_422221
private theorem t422221_422222 : SumOk 7783736 128473 2789 1729 192 2324 := Fast.checkedFast (by decide +kernel)
private theorem t422222_422223 : SumOk 7783736 128473 2789 1921 192 5368 := Fast.checkedFast (by decide +kernel)
private theorem t422221_422223 : SumOk 7783736 128473 2789 1729 384 7692 := join (v:=7783736) (i:=128473) (s:=2789) (a:=1729) (n:=192) (m:=192) (z:=2324) (w:=5368) t422221_422222 t422222_422223
private theorem t422219_422223 : SumOk 7783736 128473 2789 1345 768 (-6932) := join (v:=7783736) (i:=128473) (s:=2789) (a:=1345) (n:=384) (m:=384) (z:=(-14624)) (w:=7692) t422219_422221 t422221_422223
private theorem t422223_422224 : SumOk 7783736 128473 2789 2113 192 415 := Fast.checkedFast (by decide +kernel)
private theorem t422224_422225 : SumOk 7783736 128473 2789 2305 192 1068 := Fast.checkedFast (by decide +kernel)
private theorem t422223_422225 : SumOk 7783736 128473 2789 2113 384 1483 := join (v:=7783736) (i:=128473) (s:=2789) (a:=2113) (n:=192) (m:=192) (z:=415) (w:=1068) t422223_422224 t422224_422225
private theorem t422225_422226 : SumOk 7783736 128473 2789 2497 192 153 := Fast.checkedFast (by decide +kernel)
private theorem t422226_422227 : SumOk 7783736 128473 2789 2689 101 (-3536) := Fast.checkedFast (by decide +kernel)
private theorem t422225_422227 : SumOk 7783736 128473 2789 2497 293 (-3383) := join (v:=7783736) (i:=128473) (s:=2789) (a:=2497) (n:=192) (m:=101) (z:=153) (w:=(-3536)) t422225_422226 t422226_422227
private theorem t422223_422227 : SumOk 7783736 128473 2789 2113 677 (-1900) := join (v:=7783736) (i:=128473) (s:=2789) (a:=2113) (n:=384) (m:=293) (z:=1483) (w:=(-3383)) t422223_422225 t422225_422227
private theorem t422219_422227 : SumOk 7783736 128473 2789 1345 1445 (-8832) := join (v:=7783736) (i:=128473) (s:=2789) (a:=1345) (n:=768) (m:=677) (z:=(-6932)) (w:=(-1900)) t422219_422223 t422223_422227
private theorem t422212_422227 : SumOk 7783736 128473 2789 1 2789 1 := join (v:=7783736) (i:=128473) (s:=2789) (a:=1) (n:=1344) (m:=1445) (z:=8833) (w:=(-8832)) t422212_422219 t422219_422227
public theorem p14 : SumOk 7783736 128473 2789 1 2789 1 := t422212_422227
private theorem t422227_422228 : SumOk 7783494 128477 2789 1 192 (-107134) := Fast.checkedFast (by decide +kernel)
private theorem t422228_422229 : SumOk 7783494 128477 2789 193 192 113180 := Fast.checkedFast (by decide +kernel)
private theorem t422229_422230 : SumOk 7783494 128477 2789 385 192 73836 := Fast.checkedFast (by decide +kernel)
private theorem t422228_422230 : SumOk 7783494 128477 2789 193 384 187016 := join (v:=7783494) (i:=128477) (s:=2789) (a:=193) (n:=192) (m:=192) (z:=113180) (w:=73836) t422228_422229 t422229_422230
private theorem t422227_422230 : SumOk 7783494 128477 2789 1 576 79882 := join (v:=7783494) (i:=128477) (s:=2789) (a:=1) (n:=192) (m:=384) (z:=(-107134)) (w:=187016) t422227_422228 t422228_422230
private theorem t422230_422231 : SumOk 7783494 128477 2789 577 192 (-78427) := Fast.checkedFast (by decide +kernel)
private theorem t422231_422232 : SumOk 7783494 128477 2789 769 192 36508 := Fast.checkedFast (by decide +kernel)
private theorem t422230_422232 : SumOk 7783494 128477 2789 577 384 (-41919) := join (v:=7783494) (i:=128477) (s:=2789) (a:=577) (n:=192) (m:=192) (z:=(-78427)) (w:=36508) t422230_422231 t422231_422232
private theorem t422232_422233 : SumOk 7783494 128477 2789 961 192 (-52109) := Fast.checkedFast (by decide +kernel)
private theorem t422233_422234 : SumOk 7783494 128477 2789 1153 192 22969 := Fast.checkedFast (by decide +kernel)
private theorem t422232_422234 : SumOk 7783494 128477 2789 961 384 (-29140) := join (v:=7783494) (i:=128477) (s:=2789) (a:=961) (n:=192) (m:=192) (z:=(-52109)) (w:=22969) t422232_422233 t422233_422234
private theorem t422230_422234 : SumOk 7783494 128477 2789 577 768 (-71059) := join (v:=7783494) (i:=128477) (s:=2789) (a:=577) (n:=384) (m:=384) (z:=(-41919)) (w:=(-29140)) t422230_422232 t422232_422234
private theorem t422227_422234 : SumOk 7783494 128477 2789 1 1344 8823 := join (v:=7783494) (i:=128477) (s:=2789) (a:=1) (n:=576) (m:=768) (z:=79882) (w:=(-71059)) t422227_422230 t422230_422234
private theorem t422234_422235 : SumOk 7783494 128477 2789 1345 192 (-923) := Fast.checkedFast (by decide +kernel)
private theorem t422235_422236 : SumOk 7783494 128477 2789 1537 192 (-13690) := Fast.checkedFast (by decide +kernel)
private theorem t422234_422236 : SumOk 7783494 128477 2789 1345 384 (-14613) := join (v:=7783494) (i:=128477) (s:=2789) (a:=1345) (n:=192) (m:=192) (z:=(-923)) (w:=(-13690)) t422234_422235 t422235_422236
private theorem t422236_422237 : SumOk 7783494 128477 2789 1729 192 2324 := Fast.checkedFast (by decide +kernel)
private theorem t422237_422238 : SumOk 7783494 128477 2789 1921 192 5368 := Fast.checkedFast (by decide +kernel)
private theorem t422236_422238 : SumOk 7783494 128477 2789 1729 384 7692 := join (v:=7783494) (i:=128477) (s:=2789) (a:=1729) (n:=192) (m:=192) (z:=2324) (w:=5368) t422236_422237 t422237_422238
private theorem t422234_422238 : SumOk 7783494 128477 2789 1345 768 (-6921) := join (v:=7783494) (i:=128477) (s:=2789) (a:=1345) (n:=384) (m:=384) (z:=(-14613)) (w:=7692) t422234_422236 t422236_422238
private theorem t422238_422239 : SumOk 7783494 128477 2789 2113 192 422 := Fast.checkedFast (by decide +kernel)
private theorem t422239_422240 : SumOk 7783494 128477 2789 2305 192 1061 := Fast.checkedFast (by decide +kernel)
private theorem t422238_422240 : SumOk 7783494 128477 2789 2113 384 1483 := join (v:=7783494) (i:=128477) (s:=2789) (a:=2113) (n:=192) (m:=192) (z:=422) (w:=1061) t422238_422239 t422239_422240
private theorem t422240_422241 : SumOk 7783494 128477 2789 2497 192 151 := Fast.checkedFast (by decide +kernel)
private theorem t422241_422242 : SumOk 7783494 128477 2789 2689 101 (-3535) := Fast.checkedFast (by decide +kernel)
private theorem t422240_422242 : SumOk 7783494 128477 2789 2497 293 (-3384) := join (v:=7783494) (i:=128477) (s:=2789) (a:=2497) (n:=192) (m:=101) (z:=151) (w:=(-3535)) t422240_422241 t422241_422242
private theorem t422238_422242 : SumOk 7783494 128477 2789 2113 677 (-1901) := join (v:=7783494) (i:=128477) (s:=2789) (a:=2113) (n:=384) (m:=293) (z:=1483) (w:=(-3384)) t422238_422240 t422240_422242
private theorem t422234_422242 : SumOk 7783494 128477 2789 1345 1445 (-8822) := join (v:=7783494) (i:=128477) (s:=2789) (a:=1345) (n:=768) (m:=677) (z:=(-6921)) (w:=(-1901)) t422234_422238 t422238_422242
private theorem t422227_422242 : SumOk 7783494 128477 2789 1 2789 1 := join (v:=7783494) (i:=128477) (s:=2789) (a:=1) (n:=1344) (m:=1445) (z:=8823) (w:=(-8822)) t422227_422234 t422234_422242
public theorem p15 : SumOk 7783494 128477 2789 1 2789 1 := t422227_422242
private theorem t422242_422243 : SumOk 7783130 128483 2789 1 192 (-107132) := Fast.checkedFast (by decide +kernel)
private theorem t422243_422244 : SumOk 7783130 128483 2789 193 192 113195 := Fast.checkedFast (by decide +kernel)
private theorem t422244_422245 : SumOk 7783130 128483 2789 385 192 73844 := Fast.checkedFast (by decide +kernel)
private theorem t422243_422245 : SumOk 7783130 128483 2789 193 384 187039 := join (v:=7783130) (i:=128483) (s:=2789) (a:=193) (n:=192) (m:=192) (z:=113195) (w:=73844) t422243_422244 t422244_422245
private theorem t422242_422245 : SumOk 7783130 128483 2789 1 576 79907 := join (v:=7783130) (i:=128483) (s:=2789) (a:=1) (n:=192) (m:=384) (z:=(-107132)) (w:=187039) t422242_422243 t422243_422245
private theorem t422245_422246 : SumOk 7783130 128483 2789 577 192 (-78430) := Fast.checkedFast (by decide +kernel)
private theorem t422246_422247 : SumOk 7783130 128483 2789 769 192 36510 := Fast.checkedFast (by decide +kernel)
private theorem t422245_422247 : SumOk 7783130 128483 2789 577 384 (-41920) := join (v:=7783130) (i:=128483) (s:=2789) (a:=577) (n:=192) (m:=192) (z:=(-78430)) (w:=36510) t422245_422246 t422246_422247
private theorem t422247_422248 : SumOk 7783130 128483 2789 961 192 (-52113) := Fast.checkedFast (by decide +kernel)
private theorem t422248_422249 : SumOk 7783130 128483 2789 1153 192 22975 := Fast.checkedFast (by decide +kernel)
private theorem t422247_422249 : SumOk 7783130 128483 2789 961 384 (-29138) := join (v:=7783130) (i:=128483) (s:=2789) (a:=961) (n:=192) (m:=192) (z:=(-52113)) (w:=22975) t422247_422248 t422248_422249
private theorem t422245_422249 : SumOk 7783130 128483 2789 577 768 (-71058) := join (v:=7783130) (i:=128483) (s:=2789) (a:=577) (n:=384) (m:=384) (z:=(-41920)) (w:=(-29138)) t422245_422247 t422247_422249
private theorem t422242_422249 : SumOk 7783130 128483 2789 1 1344 8849 := join (v:=7783130) (i:=128483) (s:=2789) (a:=1) (n:=576) (m:=768) (z:=79907) (w:=(-71058)) t422242_422245 t422245_422249
private theorem t422249_422250 : SumOk 7783130 128483 2789 1345 192 (-938) := Fast.checkedFast (by decide +kernel)
private theorem t422250_422251 : SumOk 7783130 128483 2789 1537 192 (-13689) := Fast.checkedFast (by decide +kernel)
private theorem t422249_422251 : SumOk 7783130 128483 2789 1345 384 (-14627) := join (v:=7783130) (i:=128483) (s:=2789) (a:=1345) (n:=192) (m:=192) (z:=(-938)) (w:=(-13689)) t422249_422250 t422250_422251
private theorem t422251_422252 : SumOk 7783130 128483 2789 1729 192 2316 := Fast.checkedFast (by decide +kernel)
private theorem t422252_422253 : SumOk 7783130 128483 2789 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t422251_422253 : SumOk 7783130 128483 2789 1729 384 7683 := join (v:=7783130) (i:=128483) (s:=2789) (a:=1729) (n:=192) (m:=192) (z:=2316) (w:=5367) t422251_422252 t422252_422253
private theorem t422249_422253 : SumOk 7783130 128483 2789 1345 768 (-6944) := join (v:=7783130) (i:=128483) (s:=2789) (a:=1345) (n:=384) (m:=384) (z:=(-14627)) (w:=7683) t422249_422251 t422251_422253
private theorem t422253_422254 : SumOk 7783130 128483 2789 2113 192 418 := Fast.checkedFast (by decide +kernel)
private theorem t422254_422255 : SumOk 7783130 128483 2789 2305 192 1062 := Fast.checkedFast (by decide +kernel)
private theorem t422253_422255 : SumOk 7783130 128483 2789 2113 384 1480 := join (v:=7783130) (i:=128483) (s:=2789) (a:=2113) (n:=192) (m:=192) (z:=418) (w:=1062) t422253_422254 t422254_422255
private theorem t422255_422256 : SumOk 7783130 128483 2789 2497 192 148 := Fast.checkedFast (by decide +kernel)
private theorem t422256_422257 : SumOk 7783130 128483 2789 2689 101 (-3532) := Fast.checkedFast (by decide +kernel)
private theorem t422255_422257 : SumOk 7783130 128483 2789 2497 293 (-3384) := join (v:=7783130) (i:=128483) (s:=2789) (a:=2497) (n:=192) (m:=101) (z:=148) (w:=(-3532)) t422255_422256 t422256_422257
private theorem t422253_422257 : SumOk 7783130 128483 2789 2113 677 (-1904) := join (v:=7783130) (i:=128483) (s:=2789) (a:=2113) (n:=384) (m:=293) (z:=1480) (w:=(-3384)) t422253_422255 t422255_422257
private theorem t422249_422257 : SumOk 7783130 128483 2789 1345 1445 (-8848) := join (v:=7783130) (i:=128483) (s:=2789) (a:=1345) (n:=768) (m:=677) (z:=(-6944)) (w:=(-1904)) t422249_422253 t422253_422257
private theorem t422242_422257 : SumOk 7783130 128483 2789 1 2789 1 := join (v:=7783130) (i:=128483) (s:=2789) (a:=1) (n:=1344) (m:=1445) (z:=8849) (w:=(-8848)) t422242_422249 t422249_422257
public theorem p16 : SumOk 7783130 128483 2789 1 2789 1 := t422242_422257
private theorem t422257_422258 : SumOk 7782767 128489 2789 1 192 (-107114) := Fast.checkedFast (by decide +kernel)
private theorem t422258_422259 : SumOk 7782767 128489 2789 193 192 113182 := Fast.checkedFast (by decide +kernel)
private theorem t422259_422260 : SumOk 7782767 128489 2789 385 192 73833 := Fast.checkedFast (by decide +kernel)
private theorem t422258_422260 : SumOk 7782767 128489 2789 193 384 187015 := join (v:=7782767) (i:=128489) (s:=2789) (a:=193) (n:=192) (m:=192) (z:=113182) (w:=73833) t422258_422259 t422259_422260
private theorem t422257_422260 : SumOk 7782767 128489 2789 1 576 79901 := join (v:=7782767) (i:=128489) (s:=2789) (a:=1) (n:=192) (m:=384) (z:=(-107114)) (w:=187015) t422257_422258 t422258_422260
private theorem t422260_422261 : SumOk 7782767 128489 2789 577 192 (-78413) := Fast.checkedFast (by decide +kernel)
private theorem t422261_422262 : SumOk 7782767 128489 2789 769 192 36512 := Fast.checkedFast (by decide +kernel)
private theorem t422260_422262 : SumOk 7782767 128489 2789 577 384 (-41901) := join (v:=7782767) (i:=128489) (s:=2789) (a:=577) (n:=192) (m:=192) (z:=(-78413)) (w:=36512) t422260_422261 t422261_422262
private theorem t422262_422263 : SumOk 7782767 128489 2789 961 192 (-52110) := Fast.checkedFast (by decide +kernel)
private theorem t422263_422264 : SumOk 7782767 128489 2789 1153 192 22985 := Fast.checkedFast (by decide +kernel)
private theorem t422262_422264 : SumOk 7782767 128489 2789 961 384 (-29125) := join (v:=7782767) (i:=128489) (s:=2789) (a:=961) (n:=192) (m:=192) (z:=(-52110)) (w:=22985) t422262_422263 t422263_422264
private theorem t422260_422264 : SumOk 7782767 128489 2789 577 768 (-71026) := join (v:=7782767) (i:=128489) (s:=2789) (a:=577) (n:=384) (m:=384) (z:=(-41901)) (w:=(-29125)) t422260_422262 t422262_422264
private theorem t422257_422264 : SumOk 7782767 128489 2789 1 1344 8875 := join (v:=7782767) (i:=128489) (s:=2789) (a:=1) (n:=576) (m:=768) (z:=79901) (w:=(-71026)) t422257_422260 t422260_422264
private theorem t422264_422265 : SumOk 7782767 128489 2789 1345 192 (-936) := Fast.checkedFast (by decide +kernel)
private theorem t422265_422266 : SumOk 7782767 128489 2789 1537 192 (-13693) := Fast.checkedFast (by decide +kernel)
private theorem t422264_422266 : SumOk 7782767 128489 2789 1345 384 (-14629) := join (v:=7782767) (i:=128489) (s:=2789) (a:=1345) (n:=192) (m:=192) (z:=(-936)) (w:=(-13693)) t422264_422265 t422265_422266
private theorem t422266_422267 : SumOk 7782767 128489 2789 1729 192 2310 := Fast.checkedFast (by decide +kernel)
private theorem t422267_422268 : SumOk 7782767 128489 2789 1921 192 5360 := Fast.checkedFast (by decide +kernel)
private theorem t422266_422268 : SumOk 7782767 128489 2789 1729 384 7670 := join (v:=7782767) (i:=128489) (s:=2789) (a:=1729) (n:=192) (m:=192) (z:=2310) (w:=5360) t422266_422267 t422267_422268
private theorem t422264_422268 : SumOk 7782767 128489 2789 1345 768 (-6959) := join (v:=7782767) (i:=128489) (s:=2789) (a:=1345) (n:=384) (m:=384) (z:=(-14629)) (w:=7670) t422264_422266 t422266_422268
private theorem t422268_422269 : SumOk 7782767 128489 2789 2113 192 415 := Fast.checkedFast (by decide +kernel)
private theorem t422269_422270 : SumOk 7782767 128489 2789 2305 192 1060 := Fast.checkedFast (by decide +kernel)
private theorem t422268_422270 : SumOk 7782767 128489 2789 2113 384 1475 := join (v:=7782767) (i:=128489) (s:=2789) (a:=2113) (n:=192) (m:=192) (z:=415) (w:=1060) t422268_422269 t422269_422270
private theorem t422270_422271 : SumOk 7782767 128489 2789 2497 192 137 := Fast.checkedFast (by decide +kernel)
private theorem t422271_422272 : SumOk 7782767 128489 2789 2689 101 (-3527) := Fast.checkedFast (by decide +kernel)
private theorem t422270_422272 : SumOk 7782767 128489 2789 2497 293 (-3390) := join (v:=7782767) (i:=128489) (s:=2789) (a:=2497) (n:=192) (m:=101) (z:=137) (w:=(-3527)) t422270_422271 t422271_422272
private theorem t422268_422272 : SumOk 7782767 128489 2789 2113 677 (-1915) := join (v:=7782767) (i:=128489) (s:=2789) (a:=2113) (n:=384) (m:=293) (z:=1475) (w:=(-3390)) t422268_422270 t422270_422272
private theorem t422264_422272 : SumOk 7782767 128489 2789 1345 1445 (-8874) := join (v:=7782767) (i:=128489) (s:=2789) (a:=1345) (n:=768) (m:=677) (z:=(-6959)) (w:=(-1915)) t422264_422268 t422268_422272
private theorem t422257_422272 : SumOk 7782767 128489 2789 1 2789 1 := join (v:=7782767) (i:=128489) (s:=2789) (a:=1) (n:=1344) (m:=1445) (z:=8875) (w:=(-8874)) t422257_422264 t422264_422272
public theorem p17 : SumOk 7782767 128489 2789 1 2789 1 := t422257_422272
private theorem t422272_422273 : SumOk 7781556 128509 2789 1 192 (-107098) := Fast.checkedFast (by decide +kernel)
private theorem t422273_422274 : SumOk 7781556 128509 2789 193 192 113168 := Fast.checkedFast (by decide +kernel)
private theorem t422274_422275 : SumOk 7781556 128509 2789 385 192 73816 := Fast.checkedFast (by decide +kernel)
private theorem t422273_422275 : SumOk 7781556 128509 2789 193 384 186984 := join (v:=7781556) (i:=128509) (s:=2789) (a:=193) (n:=192) (m:=192) (z:=113168) (w:=73816) t422273_422274 t422274_422275
private theorem t422272_422275 : SumOk 7781556 128509 2789 1 576 79886 := join (v:=7781556) (i:=128509) (s:=2789) (a:=1) (n:=192) (m:=384) (z:=(-107098)) (w:=186984) t422272_422273 t422273_422275
private theorem t422275_422276 : SumOk 7781556 128509 2789 577 192 (-78419) := Fast.checkedFast (by decide +kernel)
private theorem t422276_422277 : SumOk 7781556 128509 2789 769 192 36507 := Fast.checkedFast (by decide +kernel)
private theorem t422275_422277 : SumOk 7781556 128509 2789 577 384 (-41912) := join (v:=7781556) (i:=128509) (s:=2789) (a:=577) (n:=192) (m:=192) (z:=(-78419)) (w:=36507) t422275_422276 t422276_422277
private theorem t422277_422278 : SumOk 7781556 128509 2789 961 192 (-52101) := Fast.checkedFast (by decide +kernel)
private theorem t422278_422279 : SumOk 7781556 128509 2789 1153 192 22982 := Fast.checkedFast (by decide +kernel)
private theorem t422277_422279 : SumOk 7781556 128509 2789 961 384 (-29119) := join (v:=7781556) (i:=128509) (s:=2789) (a:=961) (n:=192) (m:=192) (z:=(-52101)) (w:=22982) t422277_422278 t422278_422279
private theorem t422275_422279 : SumOk 7781556 128509 2789 577 768 (-71031) := join (v:=7781556) (i:=128509) (s:=2789) (a:=577) (n:=384) (m:=384) (z:=(-41912)) (w:=(-29119)) t422275_422277 t422277_422279
private theorem t422272_422279 : SumOk 7781556 128509 2789 1 1344 8855 := join (v:=7781556) (i:=128509) (s:=2789) (a:=1) (n:=576) (m:=768) (z:=79886) (w:=(-71031)) t422272_422275 t422275_422279
private theorem t422279_422280 : SumOk 7781556 128509 2789 1345 192 (-935) := Fast.checkedFast (by decide +kernel)
private theorem t422280_422281 : SumOk 7781556 128509 2789 1537 192 (-13689) := Fast.checkedFast (by decide +kernel)
private theorem t422279_422281 : SumOk 7781556 128509 2789 1345 384 (-14624) := join (v:=7781556) (i:=128509) (s:=2789) (a:=1345) (n:=192) (m:=192) (z:=(-935)) (w:=(-13689)) t422279_422280 t422280_422281
private theorem t422281_422282 : SumOk 7781556 128509 2789 1729 192 2311 := Fast.checkedFast (by decide +kernel)
private theorem t422282_422283 : SumOk 7781556 128509 2789 1921 192 5357 := Fast.checkedFast (by decide +kernel)
private theorem t422281_422283 : SumOk 7781556 128509 2789 1729 384 7668 := join (v:=7781556) (i:=128509) (s:=2789) (a:=1729) (n:=192) (m:=192) (z:=2311) (w:=5357) t422281_422282 t422282_422283
private theorem t422279_422283 : SumOk 7781556 128509 2789 1345 768 (-6956) := join (v:=7781556) (i:=128509) (s:=2789) (a:=1345) (n:=384) (m:=384) (z:=(-14624)) (w:=7668) t422279_422281 t422281_422283
private theorem t422283_422284 : SumOk 7781556 128509 2789 2113 192 435 := Fast.checkedFast (by decide +kernel)
private theorem t422284_422285 : SumOk 7781556 128509 2789 2305 192 1063 := Fast.checkedFast (by decide +kernel)
private theorem t422283_422285 : SumOk 7781556 128509 2789 2113 384 1498 := join (v:=7781556) (i:=128509) (s:=2789) (a:=2113) (n:=192) (m:=192) (z:=435) (w:=1063) t422283_422284 t422284_422285
private theorem t422285_422286 : SumOk 7781556 128509 2789 2497 192 131 := Fast.checkedFast (by decide +kernel)
private theorem t422286_422287 : SumOk 7781556 128509 2789 2689 101 (-3527) := Fast.checkedFast (by decide +kernel)
private theorem t422285_422287 : SumOk 7781556 128509 2789 2497 293 (-3396) := join (v:=7781556) (i:=128509) (s:=2789) (a:=2497) (n:=192) (m:=101) (z:=131) (w:=(-3527)) t422285_422286 t422286_422287
private theorem t422283_422287 : SumOk 7781556 128509 2789 2113 677 (-1898) := join (v:=7781556) (i:=128509) (s:=2789) (a:=2113) (n:=384) (m:=293) (z:=1498) (w:=(-3396)) t422283_422285 t422285_422287
private theorem t422279_422287 : SumOk 7781556 128509 2789 1345 1445 (-8854) := join (v:=7781556) (i:=128509) (s:=2789) (a:=1345) (n:=768) (m:=677) (z:=(-6956)) (w:=(-1898)) t422279_422283 t422283_422287
private theorem t422272_422287 : SumOk 7781556 128509 2789 1 2789 1 := join (v:=7781556) (i:=128509) (s:=2789) (a:=1) (n:=1344) (m:=1445) (z:=8855) (w:=(-8854)) t422272_422279 t422279_422287
public theorem p18 : SumOk 7781556 128509 2789 1 2789 1 := t422272_422287
private theorem t422287_422288 : SumOk 7780950 128519 2789 1 192 (-107110) := Fast.checkedFast (by decide +kernel)
private theorem t422288_422289 : SumOk 7780950 128519 2789 193 192 113161 := Fast.checkedFast (by decide +kernel)
private theorem t422289_422290 : SumOk 7780950 128519 2789 385 192 73813 := Fast.checkedFast (by decide +kernel)
private theorem t422288_422290 : SumOk 7780950 128519 2789 193 384 186974 := join (v:=7780950) (i:=128519) (s:=2789) (a:=193) (n:=192) (m:=192) (z:=113161) (w:=73813) t422288_422289 t422289_422290
private theorem t422287_422290 : SumOk 7780950 128519 2789 1 576 79864 := join (v:=7780950) (i:=128519) (s:=2789) (a:=1) (n:=192) (m:=384) (z:=(-107110)) (w:=186974) t422287_422288 t422288_422290
private theorem t422290_422291 : SumOk 7780950 128519 2789 577 192 (-78415) := Fast.checkedFast (by decide +kernel)
private theorem t422291_422292 : SumOk 7780950 128519 2789 769 192 36504 := Fast.checkedFast (by decide +kernel)
private theorem t422290_422292 : SumOk 7780950 128519 2789 577 384 (-41911) := join (v:=7780950) (i:=128519) (s:=2789) (a:=577) (n:=192) (m:=192) (z:=(-78415)) (w:=36504) t422290_422291 t422291_422292
private theorem t422292_422293 : SumOk 7780950 128519 2789 961 192 (-52090) := Fast.checkedFast (by decide +kernel)
private theorem t422293_422294 : SumOk 7780950 128519 2789 1153 192 22969 := Fast.checkedFast (by decide +kernel)
private theorem t422292_422294 : SumOk 7780950 128519 2789 961 384 (-29121) := join (v:=7780950) (i:=128519) (s:=2789) (a:=961) (n:=192) (m:=192) (z:=(-52090)) (w:=22969) t422292_422293 t422293_422294
private theorem t422290_422294 : SumOk 7780950 128519 2789 577 768 (-71032) := join (v:=7780950) (i:=128519) (s:=2789) (a:=577) (n:=384) (m:=384) (z:=(-41911)) (w:=(-29121)) t422290_422292 t422292_422294
private theorem t422287_422294 : SumOk 7780950 128519 2789 1 1344 8832 := join (v:=7780950) (i:=128519) (s:=2789) (a:=1) (n:=576) (m:=768) (z:=79864) (w:=(-71032)) t422287_422290 t422290_422294
private theorem t422294_422295 : SumOk 7780950 128519 2789 1345 192 (-925) := Fast.checkedFast (by decide +kernel)
private theorem t422295_422296 : SumOk 7780950 128519 2789 1537 192 (-13690) := Fast.checkedFast (by decide +kernel)
private theorem t422294_422296 : SumOk 7780950 128519 2789 1345 384 (-14615) := join (v:=7780950) (i:=128519) (s:=2789) (a:=1345) (n:=192) (m:=192) (z:=(-925)) (w:=(-13690)) t422294_422295 t422295_422296
private theorem t422296_422297 : SumOk 7780950 128519 2789 1729 192 2315 := Fast.checkedFast (by decide +kernel)
private theorem t422297_422298 : SumOk 7780950 128519 2789 1921 192 5362 := Fast.checkedFast (by decide +kernel)
private theorem t422296_422298 : SumOk 7780950 128519 2789 1729 384 7677 := join (v:=7780950) (i:=128519) (s:=2789) (a:=1729) (n:=192) (m:=192) (z:=2315) (w:=5362) t422296_422297 t422297_422298
private theorem t422294_422298 : SumOk 7780950 128519 2789 1345 768 (-6938) := join (v:=7780950) (i:=128519) (s:=2789) (a:=1345) (n:=384) (m:=384) (z:=(-14615)) (w:=7677) t422294_422296 t422296_422298
private theorem t422298_422299 : SumOk 7780950 128519 2789 2113 192 432 := Fast.checkedFast (by decide +kernel)
private theorem t422299_422300 : SumOk 7780950 128519 2789 2305 192 1062 := Fast.checkedFast (by decide +kernel)
private theorem t422298_422300 : SumOk 7780950 128519 2789 2113 384 1494 := join (v:=7780950) (i:=128519) (s:=2789) (a:=2113) (n:=192) (m:=192) (z:=432) (w:=1062) t422298_422299 t422299_422300
private theorem t422300_422301 : SumOk 7780950 128519 2789 2497 192 131 := Fast.checkedFast (by decide +kernel)
private theorem t422301_422302 : SumOk 7780950 128519 2789 2689 101 (-3518) := Fast.checkedFast (by decide +kernel)
private theorem t422300_422302 : SumOk 7780950 128519 2789 2497 293 (-3387) := join (v:=7780950) (i:=128519) (s:=2789) (a:=2497) (n:=192) (m:=101) (z:=131) (w:=(-3518)) t422300_422301 t422301_422302
private theorem t422298_422302 : SumOk 7780950 128519 2789 2113 677 (-1893) := join (v:=7780950) (i:=128519) (s:=2789) (a:=2113) (n:=384) (m:=293) (z:=1494) (w:=(-3387)) t422298_422300 t422300_422302
private theorem t422294_422302 : SumOk 7780950 128519 2789 1345 1445 (-8831) := join (v:=7780950) (i:=128519) (s:=2789) (a:=1345) (n:=768) (m:=677) (z:=(-6938)) (w:=(-1893)) t422294_422298 t422298_422302
private theorem t422287_422302 : SumOk 7780950 128519 2789 1 2789 1 := join (v:=7780950) (i:=128519) (s:=2789) (a:=1) (n:=1344) (m:=1445) (z:=8832) (w:=(-8831)) t422287_422294 t422294_422302
public theorem p19 : SumOk 7780950 128519 2789 1 2789 1 := t422287_422302
private theorem t422302_422303 : SumOk 7780829 128521 2789 1 192 (-107120) := Fast.checkedFast (by decide +kernel)
private theorem t422303_422304 : SumOk 7780829 128521 2789 193 192 113179 := Fast.checkedFast (by decide +kernel)
private theorem t422304_422305 : SumOk 7780829 128521 2789 385 192 73805 := Fast.checkedFast (by decide +kernel)
private theorem t422303_422305 : SumOk 7780829 128521 2789 193 384 186984 := join (v:=7780829) (i:=128521) (s:=2789) (a:=193) (n:=192) (m:=192) (z:=113179) (w:=73805) t422303_422304 t422304_422305
private theorem t422302_422305 : SumOk 7780829 128521 2789 1 576 79864 := join (v:=7780829) (i:=128521) (s:=2789) (a:=1) (n:=192) (m:=384) (z:=(-107120)) (w:=186984) t422302_422303 t422303_422305
private theorem t422305_422306 : SumOk 7780829 128521 2789 577 192 (-78421) := Fast.checkedFast (by decide +kernel)
private theorem t422306_422307 : SumOk 7780829 128521 2789 769 192 36504 := Fast.checkedFast (by decide +kernel)
private theorem t422305_422307 : SumOk 7780829 128521 2789 577 384 (-41917) := join (v:=7780829) (i:=128521) (s:=2789) (a:=577) (n:=192) (m:=192) (z:=(-78421)) (w:=36504) t422305_422306 t422306_422307
private theorem t422307_422308 : SumOk 7780829 128521 2789 961 192 (-52092) := Fast.checkedFast (by decide +kernel)
private theorem t422308_422309 : SumOk 7780829 128521 2789 1153 192 22963 := Fast.checkedFast (by decide +kernel)
private theorem t422307_422309 : SumOk 7780829 128521 2789 961 384 (-29129) := join (v:=7780829) (i:=128521) (s:=2789) (a:=961) (n:=192) (m:=192) (z:=(-52092)) (w:=22963) t422307_422308 t422308_422309
private theorem t422305_422309 : SumOk 7780829 128521 2789 577 768 (-71046) := join (v:=7780829) (i:=128521) (s:=2789) (a:=577) (n:=384) (m:=384) (z:=(-41917)) (w:=(-29129)) t422305_422307 t422307_422309
private theorem t422302_422309 : SumOk 7780829 128521 2789 1 1344 8818 := join (v:=7780829) (i:=128521) (s:=2789) (a:=1) (n:=576) (m:=768) (z:=79864) (w:=(-71046)) t422302_422305 t422305_422309
private theorem t422309_422310 : SumOk 7780829 128521 2789 1345 192 (-921) := Fast.checkedFast (by decide +kernel)
private theorem t422310_422311 : SumOk 7780829 128521 2789 1537 192 (-13689) := Fast.checkedFast (by decide +kernel)
private theorem t422309_422311 : SumOk 7780829 128521 2789 1345 384 (-14610) := join (v:=7780829) (i:=128521) (s:=2789) (a:=1345) (n:=192) (m:=192) (z:=(-921)) (w:=(-13689)) t422309_422310 t422310_422311
private theorem t422311_422312 : SumOk 7780829 128521 2789 1729 192 2311 := Fast.checkedFast (by decide +kernel)
private theorem t422312_422313 : SumOk 7780829 128521 2789 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t422311_422313 : SumOk 7780829 128521 2789 1729 384 7678 := join (v:=7780829) (i:=128521) (s:=2789) (a:=1729) (n:=192) (m:=192) (z:=2311) (w:=5367) t422311_422312 t422312_422313
private theorem t422309_422313 : SumOk 7780829 128521 2789 1345 768 (-6932) := join (v:=7780829) (i:=128521) (s:=2789) (a:=1345) (n:=384) (m:=384) (z:=(-14610)) (w:=7678) t422309_422311 t422311_422313
private theorem t422313_422314 : SumOk 7780829 128521 2789 2113 192 434 := Fast.checkedFast (by decide +kernel)
private theorem t422314_422315 : SumOk 7780829 128521 2789 2305 192 1063 := Fast.checkedFast (by decide +kernel)
private theorem t422313_422315 : SumOk 7780829 128521 2789 2113 384 1497 := join (v:=7780829) (i:=128521) (s:=2789) (a:=2113) (n:=192) (m:=192) (z:=434) (w:=1063) t422313_422314 t422314_422315
private theorem t422315_422316 : SumOk 7780829 128521 2789 2497 192 133 := Fast.checkedFast (by decide +kernel)
private theorem t422316_422317 : SumOk 7780829 128521 2789 2689 101 (-3515) := Fast.checkedFast (by decide +kernel)
private theorem t422315_422317 : SumOk 7780829 128521 2789 2497 293 (-3382) := join (v:=7780829) (i:=128521) (s:=2789) (a:=2497) (n:=192) (m:=101) (z:=133) (w:=(-3515)) t422315_422316 t422316_422317
private theorem t422313_422317 : SumOk 7780829 128521 2789 2113 677 (-1885) := join (v:=7780829) (i:=128521) (s:=2789) (a:=2113) (n:=384) (m:=293) (z:=1497) (w:=(-3382)) t422313_422315 t422315_422317
private theorem t422309_422317 : SumOk 7780829 128521 2789 1345 1445 (-8817) := join (v:=7780829) (i:=128521) (s:=2789) (a:=1345) (n:=768) (m:=677) (z:=(-6932)) (w:=(-1885)) t422309_422313 t422313_422317
private theorem t422302_422317 : SumOk 7780829 128521 2789 1 2789 1 := join (v:=7780829) (i:=128521) (s:=2789) (a:=1) (n:=1344) (m:=1445) (z:=8818) (w:=(-8817)) t422302_422309 t422309_422317
public theorem p20 : SumOk 7780829 128521 2789 1 2789 1 := t422302_422317
private theorem t422317_422318 : SumOk 7779134 128549 2789 1 192 (-107070) := Fast.checkedFast (by decide +kernel)
private theorem t422318_422319 : SumOk 7779134 128549 2789 193 192 113182 := Fast.checkedFast (by decide +kernel)
private theorem t422319_422320 : SumOk 7779134 128549 2789 385 192 73765 := Fast.checkedFast (by decide +kernel)
private theorem t422318_422320 : SumOk 7779134 128549 2789 193 384 186947 := join (v:=7779134) (i:=128549) (s:=2789) (a:=193) (n:=192) (m:=192) (z:=113182) (w:=73765) t422318_422319 t422319_422320
private theorem t422317_422320 : SumOk 7779134 128549 2789 1 576 79877 := join (v:=7779134) (i:=128549) (s:=2789) (a:=1) (n:=192) (m:=384) (z:=(-107070)) (w:=186947) t422317_422318 t422318_422320
private theorem t422320_422321 : SumOk 7779134 128549 2789 577 192 (-78400) := Fast.checkedFast (by decide +kernel)
private theorem t422321_422322 : SumOk 7779134 128549 2789 769 192 36495 := Fast.checkedFast (by decide +kernel)
private theorem t422320_422322 : SumOk 7779134 128549 2789 577 384 (-41905) := join (v:=7779134) (i:=128549) (s:=2789) (a:=577) (n:=192) (m:=192) (z:=(-78400)) (w:=36495) t422320_422321 t422321_422322
private theorem t422322_422323 : SumOk 7779134 128549 2789 961 192 (-52102) := Fast.checkedFast (by decide +kernel)
private theorem t422323_422324 : SumOk 7779134 128549 2789 1153 192 22973 := Fast.checkedFast (by decide +kernel)
private theorem t422322_422324 : SumOk 7779134 128549 2789 961 384 (-29129) := join (v:=7779134) (i:=128549) (s:=2789) (a:=961) (n:=192) (m:=192) (z:=(-52102)) (w:=22973) t422322_422323 t422323_422324
private theorem t422320_422324 : SumOk 7779134 128549 2789 577 768 (-71034) := join (v:=7779134) (i:=128549) (s:=2789) (a:=577) (n:=384) (m:=384) (z:=(-41905)) (w:=(-29129)) t422320_422322 t422322_422324
private theorem t422317_422324 : SumOk 7779134 128549 2789 1 1344 8843 := join (v:=7779134) (i:=128549) (s:=2789) (a:=1) (n:=576) (m:=768) (z:=79877) (w:=(-71034)) t422317_422320 t422320_422324
private theorem t422324_422325 : SumOk 7779134 128549 2789 1345 192 (-930) := Fast.checkedFast (by decide +kernel)
private theorem t422325_422326 : SumOk 7779134 128549 2789 1537 192 (-13684) := Fast.checkedFast (by decide +kernel)
private theorem t422324_422326 : SumOk 7779134 128549 2789 1345 384 (-14614) := join (v:=7779134) (i:=128549) (s:=2789) (a:=1345) (n:=192) (m:=192) (z:=(-930)) (w:=(-13684)) t422324_422325 t422325_422326
private theorem t422326_422327 : SumOk 7779134 128549 2789 1729 192 2302 := Fast.checkedFast (by decide +kernel)
private theorem t422327_422328 : SumOk 7779134 128549 2789 1921 192 5369 := Fast.checkedFast (by decide +kernel)
private theorem t422326_422328 : SumOk 7779134 128549 2789 1729 384 7671 := join (v:=7779134) (i:=128549) (s:=2789) (a:=1729) (n:=192) (m:=192) (z:=2302) (w:=5369) t422326_422327 t422327_422328
private theorem t422324_422328 : SumOk 7779134 128549 2789 1345 768 (-6943) := join (v:=7779134) (i:=128549) (s:=2789) (a:=1345) (n:=384) (m:=384) (z:=(-14614)) (w:=7671) t422324_422326 t422326_422328
private theorem t422328_422329 : SumOk 7779134 128549 2789 2113 192 445 := Fast.checkedFast (by decide +kernel)
private theorem t422329_422330 : SumOk 7779134 128549 2789 2305 192 1057 := Fast.checkedFast (by decide +kernel)
private theorem t422328_422330 : SumOk 7779134 128549 2789 2113 384 1502 := join (v:=7779134) (i:=128549) (s:=2789) (a:=2113) (n:=192) (m:=192) (z:=445) (w:=1057) t422328_422329 t422329_422330
private theorem t422330_422331 : SumOk 7779134 128549 2789 2497 192 109 := Fast.checkedFast (by decide +kernel)
private theorem t422331_422332 : SumOk 7779134 128549 2789 2689 101 (-3510) := Fast.checkedFast (by decide +kernel)
private theorem t422330_422332 : SumOk 7779134 128549 2789 2497 293 (-3401) := join (v:=7779134) (i:=128549) (s:=2789) (a:=2497) (n:=192) (m:=101) (z:=109) (w:=(-3510)) t422330_422331 t422331_422332
private theorem t422328_422332 : SumOk 7779134 128549 2789 2113 677 (-1899) := join (v:=7779134) (i:=128549) (s:=2789) (a:=2113) (n:=384) (m:=293) (z:=1502) (w:=(-3401)) t422328_422330 t422330_422332
private theorem t422324_422332 : SumOk 7779134 128549 2789 1345 1445 (-8842) := join (v:=7779134) (i:=128549) (s:=2789) (a:=1345) (n:=768) (m:=677) (z:=(-6943)) (w:=(-1899)) t422324_422328 t422328_422332
private theorem t422317_422332 : SumOk 7779134 128549 2789 1 2789 1 := join (v:=7779134) (i:=128549) (s:=2789) (a:=1) (n:=1344) (m:=1445) (z:=8843) (w:=(-8842)) t422317_422324 t422324_422332
public theorem p21 : SumOk 7779134 128549 2789 1 2789 1 := t422317_422332
private theorem t422332_422333 : SumOk 7779013 128551 2789 1 192 (-107069) := Fast.checkedFast (by decide +kernel)
private theorem t422333_422334 : SumOk 7779013 128551 2789 193 192 113179 := Fast.checkedFast (by decide +kernel)
private theorem t422334_422335 : SumOk 7779013 128551 2789 385 192 73749 := Fast.checkedFast (by decide +kernel)
private theorem t422333_422335 : SumOk 7779013 128551 2789 193 384 186928 := join (v:=7779013) (i:=128551) (s:=2789) (a:=193) (n:=192) (m:=192) (z:=113179) (w:=73749) t422333_422334 t422334_422335
private theorem t422332_422335 : SumOk 7779013 128551 2789 1 576 79859 := join (v:=7779013) (i:=128551) (s:=2789) (a:=1) (n:=192) (m:=384) (z:=(-107069)) (w:=186928) t422332_422333 t422333_422335
private theorem t422335_422336 : SumOk 7779013 128551 2789 577 192 (-78392) := Fast.checkedFast (by decide +kernel)
private theorem t422336_422337 : SumOk 7779013 128551 2789 769 192 36493 := Fast.checkedFast (by decide +kernel)
private theorem t422335_422337 : SumOk 7779013 128551 2789 577 384 (-41899) := join (v:=7779013) (i:=128551) (s:=2789) (a:=577) (n:=192) (m:=192) (z:=(-78392)) (w:=36493) t422335_422336 t422336_422337
private theorem t422337_422338 : SumOk 7779013 128551 2789 961 192 (-52089) := Fast.checkedFast (by decide +kernel)
private theorem t422338_422339 : SumOk 7779013 128551 2789 1153 192 22971 := Fast.checkedFast (by decide +kernel)
private theorem t422337_422339 : SumOk 7779013 128551 2789 961 384 (-29118) := join (v:=7779013) (i:=128551) (s:=2789) (a:=961) (n:=192) (m:=192) (z:=(-52089)) (w:=22971) t422337_422338 t422338_422339
private theorem t422335_422339 : SumOk 7779013 128551 2789 577 768 (-71017) := join (v:=7779013) (i:=128551) (s:=2789) (a:=577) (n:=384) (m:=384) (z:=(-41899)) (w:=(-29118)) t422335_422337 t422337_422339
private theorem t422332_422339 : SumOk 7779013 128551 2789 1 1344 8842 := join (v:=7779013) (i:=128551) (s:=2789) (a:=1) (n:=576) (m:=768) (z:=79859) (w:=(-71017)) t422332_422335 t422335_422339
private theorem t422339_422340 : SumOk 7779013 128551 2789 1345 192 (-935) := Fast.checkedFast (by decide +kernel)
private theorem t422340_422341 : SumOk 7779013 128551 2789 1537 192 (-13677) := Fast.checkedFast (by decide +kernel)
private theorem t422339_422341 : SumOk 7779013 128551 2789 1345 384 (-14612) := join (v:=7779013) (i:=128551) (s:=2789) (a:=1345) (n:=192) (m:=192) (z:=(-935)) (w:=(-13677)) t422339_422340 t422340_422341
private theorem t422341_422342 : SumOk 7779013 128551 2789 1729 192 2301 := Fast.checkedFast (by decide +kernel)
private theorem t422342_422343 : SumOk 7779013 128551 2789 1921 192 5367 := Fast.checkedFast (by decide +kernel)
private theorem t422341_422343 : SumOk 7779013 128551 2789 1729 384 7668 := join (v:=7779013) (i:=128551) (s:=2789) (a:=1729) (n:=192) (m:=192) (z:=2301) (w:=5367) t422341_422342 t422342_422343
private theorem t422339_422343 : SumOk 7779013 128551 2789 1345 768 (-6944) := join (v:=7779013) (i:=128551) (s:=2789) (a:=1345) (n:=384) (m:=384) (z:=(-14612)) (w:=7668) t422339_422341 t422341_422343
private theorem t422343_422344 : SumOk 7779013 128551 2789 2113 192 444 := Fast.checkedFast (by decide +kernel)
private theorem t422344_422345 : SumOk 7779013 128551 2789 2305 192 1055 := Fast.checkedFast (by decide +kernel)
private theorem t422343_422345 : SumOk 7779013 128551 2789 2113 384 1499 := join (v:=7779013) (i:=128551) (s:=2789) (a:=2113) (n:=192) (m:=192) (z:=444) (w:=1055) t422343_422344 t422344_422345
private theorem t422345_422346 : SumOk 7779013 128551 2789 2497 192 108 := Fast.checkedFast (by decide +kernel)
private theorem t422346_422347 : SumOk 7779013 128551 2789 2689 101 (-3504) := Fast.checkedFast (by decide +kernel)
private theorem t422345_422347 : SumOk 7779013 128551 2789 2497 293 (-3396) := join (v:=7779013) (i:=128551) (s:=2789) (a:=2497) (n:=192) (m:=101) (z:=108) (w:=(-3504)) t422345_422346 t422346_422347
private theorem t422343_422347 : SumOk 7779013 128551 2789 2113 677 (-1897) := join (v:=7779013) (i:=128551) (s:=2789) (a:=2113) (n:=384) (m:=293) (z:=1499) (w:=(-3396)) t422343_422345 t422345_422347
private theorem t422339_422347 : SumOk 7779013 128551 2789 1345 1445 (-8841) := join (v:=7779013) (i:=128551) (s:=2789) (a:=1345) (n:=768) (m:=677) (z:=(-6944)) (w:=(-1897)) t422339_422343 t422343_422347
private theorem t422332_422347 : SumOk 7779013 128551 2789 1 2789 1 := join (v:=7779013) (i:=128551) (s:=2789) (a:=1) (n:=1344) (m:=1445) (z:=8842) (w:=(-8841)) t422332_422339 t422339_422347
public theorem p22 : SumOk 7779013 128551 2789 1 2789 1 := t422332_422347
private theorem t422347_422348 : SumOk 7778287 128563 2788 1 192 (-107020) := Fast.checkedFast (by decide +kernel)
private theorem t422348_422349 : SumOk 7778287 128563 2788 193 192 113126 := Fast.checkedFast (by decide +kernel)
private theorem t422349_422350 : SumOk 7778287 128563 2788 385 192 73745 := Fast.checkedFast (by decide +kernel)
private theorem t422348_422350 : SumOk 7778287 128563 2788 193 384 186871 := join (v:=7778287) (i:=128563) (s:=2788) (a:=193) (n:=192) (m:=192) (z:=113126) (w:=73745) t422348_422349 t422349_422350
private theorem t422347_422350 : SumOk 7778287 128563 2788 1 576 79851 := join (v:=7778287) (i:=128563) (s:=2788) (a:=1) (n:=192) (m:=384) (z:=(-107020)) (w:=186871) t422347_422348 t422348_422350
private theorem t422350_422351 : SumOk 7778287 128563 2788 577 192 (-78367) := Fast.checkedFast (by decide +kernel)
private theorem t422351_422352 : SumOk 7778287 128563 2788 769 192 36496 := Fast.checkedFast (by decide +kernel)
private theorem t422350_422352 : SumOk 7778287 128563 2788 577 384 (-41871) := join (v:=7778287) (i:=128563) (s:=2788) (a:=577) (n:=192) (m:=192) (z:=(-78367)) (w:=36496) t422350_422351 t422351_422352
private theorem t422352_422353 : SumOk 7778287 128563 2788 961 192 (-52094) := Fast.checkedFast (by decide +kernel)
private theorem t422353_422354 : SumOk 7778287 128563 2788 1153 192 22964 := Fast.checkedFast (by decide +kernel)
private theorem t422352_422354 : SumOk 7778287 128563 2788 961 384 (-29130) := join (v:=7778287) (i:=128563) (s:=2788) (a:=961) (n:=192) (m:=192) (z:=(-52094)) (w:=22964) t422352_422353 t422353_422354
private theorem t422350_422354 : SumOk 7778287 128563 2788 577 768 (-71001) := join (v:=7778287) (i:=128563) (s:=2788) (a:=577) (n:=384) (m:=384) (z:=(-41871)) (w:=(-29130)) t422350_422352 t422352_422354
private theorem t422347_422354 : SumOk 7778287 128563 2788 1 1344 8850 := join (v:=7778287) (i:=128563) (s:=2788) (a:=1) (n:=576) (m:=768) (z:=79851) (w:=(-71001)) t422347_422350 t422350_422354
private theorem t422354_422355 : SumOk 7778287 128563 2788 1345 192 (-937) := Fast.checkedFast (by decide +kernel)
private theorem t422355_422356 : SumOk 7778287 128563 2788 1537 192 (-13678) := Fast.checkedFast (by decide +kernel)
private theorem t422354_422356 : SumOk 7778287 128563 2788 1345 384 (-14615) := join (v:=7778287) (i:=128563) (s:=2788) (a:=1345) (n:=192) (m:=192) (z:=(-937)) (w:=(-13678)) t422354_422355 t422355_422356
private theorem t422356_422357 : SumOk 7778287 128563 2788 1729 192 2288 := Fast.checkedFast (by decide +kernel)
private theorem t422357_422358 : SumOk 7778287 128563 2788 1921 192 5362 := Fast.checkedFast (by decide +kernel)
private theorem t422356_422358 : SumOk 7778287 128563 2788 1729 384 7650 := join (v:=7778287) (i:=128563) (s:=2788) (a:=1729) (n:=192) (m:=192) (z:=2288) (w:=5362) t422356_422357 t422357_422358
private theorem t422354_422358 : SumOk 7778287 128563 2788 1345 768 (-6965) := join (v:=7778287) (i:=128563) (s:=2788) (a:=1345) (n:=384) (m:=384) (z:=(-14615)) (w:=7650) t422354_422356 t422356_422358
private theorem t422358_422359 : SumOk 7778287 128563 2788 2113 192 445 := Fast.checkedFast (by decide +kernel)
private theorem t422359_422360 : SumOk 7778287 128563 2788 2305 192 1060 := Fast.checkedFast (by decide +kernel)
private theorem t422358_422360 : SumOk 7778287 128563 2788 2113 384 1505 := join (v:=7778287) (i:=128563) (s:=2788) (a:=2113) (n:=192) (m:=192) (z:=445) (w:=1060) t422358_422359 t422359_422360
private theorem t422360_422361 : SumOk 7778287 128563 2788 2497 192 104 := Fast.checkedFast (by decide +kernel)
private theorem t422361_422362 : SumOk 7778287 128563 2788 2689 100 (-3493) := Fast.checkedFast (by decide +kernel)
private theorem t422360_422362 : SumOk 7778287 128563 2788 2497 292 (-3389) := join (v:=7778287) (i:=128563) (s:=2788) (a:=2497) (n:=192) (m:=100) (z:=104) (w:=(-3493)) t422360_422361 t422361_422362
private theorem t422358_422362 : SumOk 7778287 128563 2788 2113 676 (-1884) := join (v:=7778287) (i:=128563) (s:=2788) (a:=2113) (n:=384) (m:=292) (z:=1505) (w:=(-3389)) t422358_422360 t422360_422362
private theorem t422354_422362 : SumOk 7778287 128563 2788 1345 1444 (-8849) := join (v:=7778287) (i:=128563) (s:=2788) (a:=1345) (n:=768) (m:=676) (z:=(-6965)) (w:=(-1884)) t422354_422358 t422358_422362
private theorem t422347_422362 : SumOk 7778287 128563 2788 1 2788 1 := join (v:=7778287) (i:=128563) (s:=2788) (a:=1) (n:=1344) (m:=1444) (z:=8850) (w:=(-8849)) t422347_422354 t422354_422362
public theorem p23 : SumOk 7778287 128563 2788 1 2788 1 := t422347_422362
private theorem t422362_422363 : SumOk 7776594 128591 2788 1 192 (-106968) := Fast.checkedFast (by decide +kernel)
private theorem t422363_422364 : SumOk 7776594 128591 2788 193 192 113052 := Fast.checkedFast (by decide +kernel)
private theorem t422364_422365 : SumOk 7776594 128591 2788 385 192 73740 := Fast.checkedFast (by decide +kernel)
private theorem t422363_422365 : SumOk 7776594 128591 2788 193 384 186792 := join (v:=7776594) (i:=128591) (s:=2788) (a:=193) (n:=192) (m:=192) (z:=113052) (w:=73740) t422363_422364 t422364_422365
private theorem t422362_422365 : SumOk 7776594 128591 2788 1 576 79824 := join (v:=7776594) (i:=128591) (s:=2788) (a:=1) (n:=192) (m:=384) (z:=(-106968)) (w:=186792) t422362_422363 t422363_422365
private theorem t422365_422366 : SumOk 7776594 128591 2788 577 192 (-78345) := Fast.checkedFast (by decide +kernel)
private theorem t422366_422367 : SumOk 7776594 128591 2788 769 192 36498 := Fast.checkedFast (by decide +kernel)
private theorem t422365_422367 : SumOk 7776594 128591 2788 577 384 (-41847) := join (v:=7776594) (i:=128591) (s:=2788) (a:=577) (n:=192) (m:=192) (z:=(-78345)) (w:=36498) t422365_422366 t422366_422367
private theorem t422367_422368 : SumOk 7776594 128591 2788 961 192 (-52070) := Fast.checkedFast (by decide +kernel)
private theorem t422368_422369 : SumOk 7776594 128591 2788 1153 192 22964 := Fast.checkedFast (by decide +kernel)
private theorem t422367_422369 : SumOk 7776594 128591 2788 961 384 (-29106) := join (v:=7776594) (i:=128591) (s:=2788) (a:=961) (n:=192) (m:=192) (z:=(-52070)) (w:=22964) t422367_422368 t422368_422369
private theorem t422365_422369 : SumOk 7776594 128591 2788 577 768 (-70953) := join (v:=7776594) (i:=128591) (s:=2788) (a:=577) (n:=384) (m:=384) (z:=(-41847)) (w:=(-29106)) t422365_422367 t422367_422369
private theorem t422362_422369 : SumOk 7776594 128591 2788 1 1344 8871 := join (v:=7776594) (i:=128591) (s:=2788) (a:=1) (n:=576) (m:=768) (z:=79824) (w:=(-70953)) t422362_422365 t422365_422369
private theorem t422369_422370 : SumOk 7776594 128591 2788 1345 192 (-945) := Fast.checkedFast (by decide +kernel)
private theorem t422370_422371 : SumOk 7776594 128591 2788 1537 192 (-13678) := Fast.checkedFast (by decide +kernel)
private theorem t422369_422371 : SumOk 7776594 128591 2788 1345 384 (-14623) := join (v:=7776594) (i:=128591) (s:=2788) (a:=1345) (n:=192) (m:=192) (z:=(-945)) (w:=(-13678)) t422369_422370 t422370_422371
private theorem t422371_422372 : SumOk 7776594 128591 2788 1729 192 2295 := Fast.checkedFast (by decide +kernel)
private theorem t422372_422373 : SumOk 7776594 128591 2788 1921 192 5362 := Fast.checkedFast (by decide +kernel)
private theorem t422371_422373 : SumOk 7776594 128591 2788 1729 384 7657 := join (v:=7776594) (i:=128591) (s:=2788) (a:=1729) (n:=192) (m:=192) (z:=2295) (w:=5362) t422371_422372 t422372_422373
private theorem t422369_422373 : SumOk 7776594 128591 2788 1345 768 (-6966) := join (v:=7776594) (i:=128591) (s:=2788) (a:=1345) (n:=384) (m:=384) (z:=(-14623)) (w:=7657) t422369_422371 t422371_422373
private theorem t422373_422374 : SumOk 7776594 128591 2788 2113 192 451 := Fast.checkedFast (by decide +kernel)
private theorem t422374_422375 : SumOk 7776594 128591 2788 2305 192 1049 := Fast.checkedFast (by decide +kernel)
private theorem t422373_422375 : SumOk 7776594 128591 2788 2113 384 1500 := join (v:=7776594) (i:=128591) (s:=2788) (a:=2113) (n:=192) (m:=192) (z:=451) (w:=1049) t422373_422374 t422374_422375
private theorem t422375_422376 : SumOk 7776594 128591 2788 2497 192 89 := Fast.checkedFast (by decide +kernel)
private theorem t422376_422377 : SumOk 7776594 128591 2788 2689 100 (-3493) := Fast.checkedFast (by decide +kernel)
private theorem t422375_422377 : SumOk 7776594 128591 2788 2497 292 (-3404) := join (v:=7776594) (i:=128591) (s:=2788) (a:=2497) (n:=192) (m:=100) (z:=89) (w:=(-3493)) t422375_422376 t422376_422377
private theorem t422373_422377 : SumOk 7776594 128591 2788 2113 676 (-1904) := join (v:=7776594) (i:=128591) (s:=2788) (a:=2113) (n:=384) (m:=292) (z:=1500) (w:=(-3404)) t422373_422375 t422375_422377
private theorem t422369_422377 : SumOk 7776594 128591 2788 1345 1444 (-8870) := join (v:=7776594) (i:=128591) (s:=2788) (a:=1345) (n:=768) (m:=676) (z:=(-6966)) (w:=(-1904)) t422369_422373 t422373_422377
private theorem t422362_422377 : SumOk 7776594 128591 2788 1 2788 1 := join (v:=7776594) (i:=128591) (s:=2788) (a:=1) (n:=1344) (m:=1444) (z:=8871) (w:=(-8870)) t422362_422369 t422369_422377
public theorem p24 : SumOk 7776594 128591 2788 1 2788 1 := t422362_422377
private theorem t422377_422378 : SumOk 7776110 128599 2788 1 192 (-106979) := Fast.checkedFast (by decide +kernel)
private theorem t422378_422379 : SumOk 7776110 128599 2788 193 192 113040 := Fast.checkedFast (by decide +kernel)
private theorem t422379_422380 : SumOk 7776110 128599 2788 385 192 73744 := Fast.checkedFast (by decide +kernel)
private theorem t422378_422380 : SumOk 7776110 128599 2788 193 384 186784 := join (v:=7776110) (i:=128599) (s:=2788) (a:=193) (n:=192) (m:=192) (z:=113040) (w:=73744) t422378_422379 t422379_422380
private theorem t422377_422380 : SumOk 7776110 128599 2788 1 576 79805 := join (v:=7776110) (i:=128599) (s:=2788) (a:=1) (n:=192) (m:=384) (z:=(-106979)) (w:=186784) t422377_422378 t422378_422380
private theorem t422380_422381 : SumOk 7776110 128599 2788 577 192 (-78349) := Fast.checkedFast (by decide +kernel)
private theorem t422381_422382 : SumOk 7776110 128599 2788 769 192 36498 := Fast.checkedFast (by decide +kernel)
private theorem t422380_422382 : SumOk 7776110 128599 2788 577 384 (-41851) := join (v:=7776110) (i:=128599) (s:=2788) (a:=577) (n:=192) (m:=192) (z:=(-78349)) (w:=36498) t422380_422381 t422381_422382
private theorem t422382_422383 : SumOk 7776110 128599 2788 961 192 (-52075) := Fast.checkedFast (by decide +kernel)
private theorem t422383_422384 : SumOk 7776110 128599 2788 1153 192 22971 := Fast.checkedFast (by decide +kernel)
private theorem t422382_422384 : SumOk 7776110 128599 2788 961 384 (-29104) := join (v:=7776110) (i:=128599) (s:=2788) (a:=961) (n:=192) (m:=192) (z:=(-52075)) (w:=22971) t422382_422383 t422383_422384
private theorem t422380_422384 : SumOk 7776110 128599 2788 577 768 (-70955) := join (v:=7776110) (i:=128599) (s:=2788) (a:=577) (n:=384) (m:=384) (z:=(-41851)) (w:=(-29104)) t422380_422382 t422382_422384
private theorem t422377_422384 : SumOk 7776110 128599 2788 1 1344 8850 := join (v:=7776110) (i:=128599) (s:=2788) (a:=1) (n:=576) (m:=768) (z:=79805) (w:=(-70955)) t422377_422380 t422380_422384
private theorem t422384_422385 : SumOk 7776110 128599 2788 1345 192 (-940) := Fast.checkedFast (by decide +kernel)
private theorem t422385_422386 : SumOk 7776110 128599 2788 1537 192 (-13677) := Fast.checkedFast (by decide +kernel)
private theorem t422384_422386 : SumOk 7776110 128599 2788 1345 384 (-14617) := join (v:=7776110) (i:=128599) (s:=2788) (a:=1345) (n:=192) (m:=192) (z:=(-940)) (w:=(-13677)) t422384_422385 t422385_422386
private theorem t422386_422387 : SumOk 7776110 128599 2788 1729 192 2297 := Fast.checkedFast (by decide +kernel)
private theorem t422387_422388 : SumOk 7776110 128599 2788 1921 192 5368 := Fast.checkedFast (by decide +kernel)
private theorem t422386_422388 : SumOk 7776110 128599 2788 1729 384 7665 := join (v:=7776110) (i:=128599) (s:=2788) (a:=1729) (n:=192) (m:=192) (z:=2297) (w:=5368) t422386_422387 t422387_422388
private theorem t422384_422388 : SumOk 7776110 128599 2788 1345 768 (-6952) := join (v:=7776110) (i:=128599) (s:=2788) (a:=1345) (n:=384) (m:=384) (z:=(-14617)) (w:=7665) t422384_422386 t422386_422388
private theorem t422388_422389 : SumOk 7776110 128599 2788 2113 192 454 := Fast.checkedFast (by decide +kernel)
private theorem t422389_422390 : SumOk 7776110 128599 2788 2305 192 1055 := Fast.checkedFast (by decide +kernel)
private theorem t422388_422390 : SumOk 7776110 128599 2788 2113 384 1509 := join (v:=7776110) (i:=128599) (s:=2788) (a:=2113) (n:=192) (m:=192) (z:=454) (w:=1055) t422388_422389 t422389_422390
private theorem t422390_422391 : SumOk 7776110 128599 2788 2497 192 80 := Fast.checkedFast (by decide +kernel)
private theorem t422391_422392 : SumOk 7776110 128599 2788 2689 100 (-3486) := Fast.checkedFast (by decide +kernel)
private theorem t422390_422392 : SumOk 7776110 128599 2788 2497 292 (-3406) := join (v:=7776110) (i:=128599) (s:=2788) (a:=2497) (n:=192) (m:=100) (z:=80) (w:=(-3486)) t422390_422391 t422391_422392
private theorem t422388_422392 : SumOk 7776110 128599 2788 2113 676 (-1897) := join (v:=7776110) (i:=128599) (s:=2788) (a:=2113) (n:=384) (m:=292) (z:=1509) (w:=(-3406)) t422388_422390 t422390_422392
private theorem t422384_422392 : SumOk 7776110 128599 2788 1345 1444 (-8849) := join (v:=7776110) (i:=128599) (s:=2788) (a:=1345) (n:=768) (m:=676) (z:=(-6952)) (w:=(-1897)) t422384_422388 t422388_422392
private theorem t422377_422392 : SumOk 7776110 128599 2788 1 2788 1 := join (v:=7776110) (i:=128599) (s:=2788) (a:=1) (n:=1344) (m:=1444) (z:=8850) (w:=(-8849)) t422377_422384 t422384_422392
public theorem p25 : SumOk 7776110 128599 2788 1 2788 1 := t422377_422392
private theorem t422392_422393 : SumOk 7775868 128603 2788 1 192 (-106983) := Fast.checkedFast (by decide +kernel)
private theorem t422393_422394 : SumOk 7775868 128603 2788 193 192 113021 := Fast.checkedFast (by decide +kernel)
private theorem t422392_422394 : SumOk 7775868 128603 2788 1 384 6038 := join (v:=7775868) (i:=128603) (s:=2788) (a:=1) (n:=192) (m:=192) (z:=(-106983)) (w:=113021) t422392_422393 t422393_422394
private theorem t422394_422395 : SumOk 7775868 128603 2788 385 192 73746 := Fast.checkedFast (by decide +kernel)
private theorem t422395_422396 : SumOk 7775868 128603 2788 577 192 (-78343) := Fast.checkedFast (by decide +kernel)
private theorem t422394_422396 : SumOk 7775868 128603 2788 385 384 (-4597) := join (v:=7775868) (i:=128603) (s:=2788) (a:=385) (n:=192) (m:=192) (z:=73746) (w:=(-78343)) t422394_422395 t422395_422396
private theorem t422392_422396 : SumOk 7775868 128603 2788 1 768 1441 := join (v:=7775868) (i:=128603) (s:=2788) (a:=1) (n:=384) (m:=384) (z:=6038) (w:=(-4597)) t422392_422394 t422394_422396
private theorem t422396_422397 : SumOk 7775868 128603 2788 769 192 36501 := Fast.checkedFast (by decide +kernel)
private theorem t422397_422398 : SumOk 7775868 128603 2788 961 192 (-52079) := Fast.checkedFast (by decide +kernel)
private theorem t422396_422398 : SumOk 7775868 128603 2788 769 384 (-15578) := join (v:=7775868) (i:=128603) (s:=2788) (a:=769) (n:=192) (m:=192) (z:=36501) (w:=(-52079)) t422396_422397 t422397_422398
private theorem t422398_422399 : SumOk 7775868 128603 2788 1153 192 22976 := Fast.checkedFast (by decide +kernel)
private theorem t422399_422400 : SumOk 7775868 128603 2788 1345 192 (-936) := Fast.checkedFast (by decide +kernel)
private theorem t422398_422400 : SumOk 7775868 128603 2788 1153 384 22040 := join (v:=7775868) (i:=128603) (s:=2788) (a:=1153) (n:=192) (m:=192) (z:=22976) (w:=(-936)) t422398_422399 t422399_422400
private theorem t422396_422400 : SumOk 7775868 128603 2788 769 768 6462 := join (v:=7775868) (i:=128603) (s:=2788) (a:=769) (n:=384) (m:=384) (z:=(-15578)) (w:=22040) t422396_422398 t422398_422400
private theorem t422392_422400 : SumOk 7775868 128603 2788 1 1536 7903 := join (v:=7775868) (i:=128603) (s:=2788) (a:=1) (n:=768) (m:=768) (z:=1441) (w:=6462) t422392_422396 t422396_422400
public theorem p26 : SumOk 7775868 128603 2788 1 1536 7903 := t422392_422400
end ButheNumeric.SparseBlock1099
