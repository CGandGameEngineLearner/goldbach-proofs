import WideBlock0032
import WideBlock0033
import WideBlock0034
import WideBlock0035
import WideBlock0036
import WideBlock0037
import WideBlock0038
import WideBlock0039
import WideBlock0040
import WideBlock0041
import WideBlock0042
import WideBlock0043
import WideBlock0044
import WideBlock0045
import WideBlock0046
import WideBlock0047
import WideBlock0048
import WideBlock0049
import WideBlock0050
import WideBlock0051
import WideBlock0052
import WideBlock0053
import WideBlock0054
import WideBlock0055
import WideBlock0056
import WideBlock0057
import WideBlock0058
import WideBlock0059
import WideBlock0060
import WideBlock0061
import WideBlock0062
import WideBlock0063
namespace ButheAnchor.Seven.Extended.WideBatch01
private theorem h32_33 : ScanCert 2939973 49152 (-18) 118 := WideBlock0032.bound
private theorem h33_34 : ScanCert 2989125 49152 118 333 := WideBlock0033.bound
private theorem h32_34 : ScanCert 2939973 98304 (-18) 333 := scan_join (a:=2939973) (n:=49152) (m:=49152) (v:=(-18)) (z:=118) (t:=333) h32_33 h33_34
private theorem h34_35 : ScanCert 3038277 49152 333 250 := WideBlock0034.bound
private theorem h35_36 : ScanCert 3087429 49152 250 (-4) := WideBlock0035.bound
private theorem h34_36 : ScanCert 3038277 98304 333 (-4) := scan_join (a:=3038277) (n:=49152) (m:=49152) (v:=333) (z:=250) (t:=(-4)) h34_35 h35_36
private theorem h32_36 : ScanCert 2939973 196608 (-18) (-4) := scan_join (a:=2939973) (n:=98304) (m:=98304) (v:=(-18)) (z:=333) (t:=(-4)) h32_34 h34_36
private theorem h36_37 : ScanCert 3136581 49152 (-4) (-264) := WideBlock0036.bound
private theorem h37_38 : ScanCert 3185733 49152 (-264) (-651) := WideBlock0037.bound
private theorem h36_38 : ScanCert 3136581 98304 (-4) (-651) := scan_join (a:=3136581) (n:=49152) (m:=49152) (v:=(-4)) (z:=(-264)) (t:=(-651)) h36_37 h37_38
private theorem h38_39 : ScanCert 3234885 49152 (-651) (-582) := WideBlock0038.bound
private theorem h39_40 : ScanCert 3284037 49152 (-582) (-361) := WideBlock0039.bound
private theorem h38_40 : ScanCert 3234885 98304 (-651) (-361) := scan_join (a:=3234885) (n:=49152) (m:=49152) (v:=(-651)) (z:=(-582)) (t:=(-361)) h38_39 h39_40
private theorem h36_40 : ScanCert 3136581 196608 (-4) (-361) := scan_join (a:=3136581) (n:=98304) (m:=98304) (v:=(-4)) (z:=(-651)) (t:=(-361)) h36_38 h38_40
private theorem h32_40 : ScanCert 2939973 393216 (-18) (-361) := scan_join (a:=2939973) (n:=196608) (m:=196608) (v:=(-18)) (z:=(-4)) (t:=(-361)) h32_36 h36_40
private theorem h40_41 : ScanCert 3333189 49152 (-361) (-318) := WideBlock0040.bound
private theorem h41_42 : ScanCert 3382341 49152 (-318) (-371) := WideBlock0041.bound
private theorem h40_42 : ScanCert 3333189 98304 (-361) (-371) := scan_join (a:=3333189) (n:=49152) (m:=49152) (v:=(-361)) (z:=(-318)) (t:=(-371)) h40_41 h41_42
private theorem h42_43 : ScanCert 3431493 49152 (-371) (-397) := WideBlock0042.bound
private theorem h43_44 : ScanCert 3480645 49152 (-397) (-5) := WideBlock0043.bound
private theorem h42_44 : ScanCert 3431493 98304 (-371) (-5) := scan_join (a:=3431493) (n:=49152) (m:=49152) (v:=(-371)) (z:=(-397)) (t:=(-5)) h42_43 h43_44
private theorem h40_44 : ScanCert 3333189 196608 (-361) (-5) := scan_join (a:=3333189) (n:=98304) (m:=98304) (v:=(-361)) (z:=(-371)) (t:=(-5)) h40_42 h42_44
private theorem h44_45 : ScanCert 3529797 49152 (-5) 190 := WideBlock0044.bound
private theorem h45_46 : ScanCert 3578949 49152 190 (-15) := WideBlock0045.bound
private theorem h44_46 : ScanCert 3529797 98304 (-5) (-15) := scan_join (a:=3529797) (n:=49152) (m:=49152) (v:=(-5)) (z:=190) (t:=(-15)) h44_45 h45_46
private theorem h46_47 : ScanCert 3628101 49152 (-15) 97 := WideBlock0046.bound
private theorem h47_48 : ScanCert 3677253 49152 97 (-99) := WideBlock0047.bound
private theorem h46_48 : ScanCert 3628101 98304 (-15) (-99) := scan_join (a:=3628101) (n:=49152) (m:=49152) (v:=(-15)) (z:=97) (t:=(-99)) h46_47 h47_48
private theorem h44_48 : ScanCert 3529797 196608 (-5) (-99) := scan_join (a:=3529797) (n:=98304) (m:=98304) (v:=(-5)) (z:=(-15)) (t:=(-99)) h44_46 h46_48
private theorem h40_48 : ScanCert 3333189 393216 (-361) (-99) := scan_join (a:=3333189) (n:=196608) (m:=196608) (v:=(-361)) (z:=(-5)) (t:=(-99)) h40_44 h44_48
private theorem h32_48 : ScanCert 2939973 786432 (-18) (-99) := scan_join (a:=2939973) (n:=393216) (m:=393216) (v:=(-18)) (z:=(-361)) (t:=(-99)) h32_40 h40_48
private theorem h48_49 : ScanCert 3726405 49152 (-99) 135 := WideBlock0048.bound
private theorem h49_50 : ScanCert 3775557 49152 135 66 := WideBlock0049.bound
private theorem h48_50 : ScanCert 3726405 98304 (-99) 66 := scan_join (a:=3726405) (n:=49152) (m:=49152) (v:=(-99)) (z:=135) (t:=66) h48_49 h49_50
private theorem h50_51 : ScanCert 3824709 49152 66 202 := WideBlock0050.bound
private theorem h51_52 : ScanCert 3873861 49152 202 193 := WideBlock0051.bound
private theorem h50_52 : ScanCert 3824709 98304 66 193 := scan_join (a:=3824709) (n:=49152) (m:=49152) (v:=66) (z:=202) (t:=193) h50_51 h51_52
private theorem h48_52 : ScanCert 3726405 196608 (-99) 193 := scan_join (a:=3726405) (n:=98304) (m:=98304) (v:=(-99)) (z:=66) (t:=193) h48_50 h50_52
private theorem h52_53 : ScanCert 3923013 49152 193 115 := WideBlock0052.bound
private theorem h53_54 : ScanCert 3972165 49152 115 279 := WideBlock0053.bound
private theorem h52_54 : ScanCert 3923013 98304 193 279 := scan_join (a:=3923013) (n:=49152) (m:=49152) (v:=193) (z:=115) (t:=279) h52_53 h53_54
private theorem h54_55 : ScanCert 4021317 49152 279 252 := WideBlock0054.bound
private theorem h55_56 : ScanCert 4070469 49152 252 219 := WideBlock0055.bound
private theorem h54_56 : ScanCert 4021317 98304 279 219 := scan_join (a:=4021317) (n:=49152) (m:=49152) (v:=279) (z:=252) (t:=219) h54_55 h55_56
private theorem h52_56 : ScanCert 3923013 196608 193 219 := scan_join (a:=3923013) (n:=98304) (m:=98304) (v:=193) (z:=279) (t:=219) h52_54 h54_56
private theorem h48_56 : ScanCert 3726405 393216 (-99) 219 := scan_join (a:=3726405) (n:=196608) (m:=196608) (v:=(-99)) (z:=193) (t:=219) h48_52 h52_56
private theorem h56_57 : ScanCert 4119621 49152 219 262 := WideBlock0056.bound
private theorem h57_58 : ScanCert 4168773 49152 262 297 := WideBlock0057.bound
private theorem h56_58 : ScanCert 4119621 98304 219 297 := scan_join (a:=4119621) (n:=49152) (m:=49152) (v:=219) (z:=262) (t:=297) h56_57 h57_58
private theorem h58_59 : ScanCert 4217925 49152 297 161 := WideBlock0058.bound
private theorem h59_60 : ScanCert 4267077 49152 161 519 := WideBlock0059.bound
private theorem h58_60 : ScanCert 4217925 98304 297 519 := scan_join (a:=4217925) (n:=49152) (m:=49152) (v:=297) (z:=161) (t:=519) h58_59 h59_60
private theorem h56_60 : ScanCert 4119621 196608 219 519 := scan_join (a:=4119621) (n:=98304) (m:=98304) (v:=219) (z:=297) (t:=519) h56_58 h58_60
private theorem h60_61 : ScanCert 4316229 49152 519 574 := WideBlock0060.bound
private theorem h61_62 : ScanCert 4365381 49152 574 393 := WideBlock0061.bound
private theorem h60_62 : ScanCert 4316229 98304 519 393 := scan_join (a:=4316229) (n:=49152) (m:=49152) (v:=519) (z:=574) (t:=393) h60_61 h61_62
private theorem h62_63 : ScanCert 4414533 49152 393 237 := WideBlock0062.bound
private theorem h63_64 : ScanCert 4463685 49152 237 281 := WideBlock0063.bound
private theorem h62_64 : ScanCert 4414533 98304 393 281 := scan_join (a:=4414533) (n:=49152) (m:=49152) (v:=393) (z:=237) (t:=281) h62_63 h63_64
private theorem h60_64 : ScanCert 4316229 196608 519 281 := scan_join (a:=4316229) (n:=98304) (m:=98304) (v:=519) (z:=393) (t:=281) h60_62 h62_64
private theorem h56_64 : ScanCert 4119621 393216 219 281 := scan_join (a:=4119621) (n:=196608) (m:=196608) (v:=219) (z:=519) (t:=281) h56_60 h60_64
private theorem h48_64 : ScanCert 3726405 786432 (-99) 281 := scan_join (a:=3726405) (n:=393216) (m:=393216) (v:=(-99)) (z:=219) (t:=281) h48_56 h56_64
private theorem h32_64 : ScanCert 2939973 1572864 (-18) 281 := scan_join (a:=2939973) (n:=786432) (m:=786432) (v:=(-18)) (z:=(-99)) (t:=281) h32_48 h48_64
theorem bound : ScanCert 2939973 1572864 (-18) 281 := h32_64
end ButheAnchor.Seven.Extended.WideBatch01
