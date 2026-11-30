import WideBlock0064
import WideBlock0065
import WideBlock0066
import WideBlock0067
import WideBlock0068
import WideBlock0069
import WideBlock0070
import WideBlock0071
import WideBlock0072
import WideBlock0073
import WideBlock0074
import WideBlock0075
import WideBlock0076
import WideBlock0077
import WideBlock0078
import WideBlock0079
import WideBlock0080
import WideBlock0081
import WideBlock0082
import WideBlock0083
import WideBlock0084
import WideBlock0085
import WideBlock0086
import WideBlock0087
import WideBlock0088
import WideBlock0089
import WideBlock0090
import WideBlock0091
import WideBlock0092
import WideBlock0093
import WideBlock0094
import WideBlock0095
namespace ButheAnchor.Seven.Extended.WideBatch02
private theorem h64_65 : ScanCert 4512837 49152 281 480 := WideBlock0064.bound
private theorem h65_66 : ScanCert 4561989 49152 480 256 := WideBlock0065.bound
private theorem h64_66 : ScanCert 4512837 98304 281 256 := scan_join (a:=4512837) (n:=49152) (m:=49152) (v:=281) (z:=480) (t:=256) h64_65 h65_66
private theorem h66_67 : ScanCert 4611141 49152 256 265 := WideBlock0066.bound
private theorem h67_68 : ScanCert 4660293 49152 265 (-108) := WideBlock0067.bound
private theorem h66_68 : ScanCert 4611141 98304 256 (-108) := scan_join (a:=4611141) (n:=49152) (m:=49152) (v:=256) (z:=265) (t:=(-108)) h66_67 h67_68
private theorem h64_68 : ScanCert 4512837 196608 281 (-108) := scan_join (a:=4512837) (n:=98304) (m:=98304) (v:=281) (z:=256) (t:=(-108)) h64_66 h66_68
private theorem h68_69 : ScanCert 4709445 49152 (-108) (-79) := WideBlock0068.bound
private theorem h69_70 : ScanCert 4758597 49152 (-79) (-142) := WideBlock0069.bound
private theorem h68_70 : ScanCert 4709445 98304 (-108) (-142) := scan_join (a:=4709445) (n:=49152) (m:=49152) (v:=(-108)) (z:=(-79)) (t:=(-142)) h68_69 h69_70
private theorem h70_71 : ScanCert 4807749 49152 (-142) (-136) := WideBlock0070.bound
private theorem h71_72 : ScanCert 4856901 49152 (-136) (-334) := WideBlock0071.bound
private theorem h70_72 : ScanCert 4807749 98304 (-142) (-334) := scan_join (a:=4807749) (n:=49152) (m:=49152) (v:=(-142)) (z:=(-136)) (t:=(-334)) h70_71 h71_72
private theorem h68_72 : ScanCert 4709445 196608 (-108) (-334) := scan_join (a:=4709445) (n:=98304) (m:=98304) (v:=(-108)) (z:=(-142)) (t:=(-334)) h68_70 h70_72
private theorem h64_72 : ScanCert 4512837 393216 281 (-334) := scan_join (a:=4512837) (n:=196608) (m:=196608) (v:=281) (z:=(-108)) (t:=(-334)) h64_68 h68_72
private theorem h72_73 : ScanCert 4906053 49152 (-334) (-673) := WideBlock0072.bound
private theorem h73_74 : ScanCert 4955205 49152 (-673) (-636) := WideBlock0073.bound
private theorem h72_74 : ScanCert 4906053 98304 (-334) (-636) := scan_join (a:=4906053) (n:=49152) (m:=49152) (v:=(-334)) (z:=(-673)) (t:=(-636)) h72_73 h73_74
private theorem h74_75 : ScanCert 5004357 49152 (-636) (-543) := WideBlock0074.bound
private theorem h75_76 : ScanCert 5053509 49152 (-543) (-556) := WideBlock0075.bound
private theorem h74_76 : ScanCert 5004357 98304 (-636) (-556) := scan_join (a:=5004357) (n:=49152) (m:=49152) (v:=(-636)) (z:=(-543)) (t:=(-556)) h74_75 h75_76
private theorem h72_76 : ScanCert 4906053 196608 (-334) (-556) := scan_join (a:=4906053) (n:=98304) (m:=98304) (v:=(-334)) (z:=(-636)) (t:=(-556)) h72_74 h74_76
private theorem h76_77 : ScanCert 5102661 49152 (-556) (-340) := WideBlock0076.bound
private theorem h77_78 : ScanCert 5151813 49152 (-340) (-410) := WideBlock0077.bound
private theorem h76_78 : ScanCert 5102661 98304 (-556) (-410) := scan_join (a:=5102661) (n:=49152) (m:=49152) (v:=(-556)) (z:=(-340)) (t:=(-410)) h76_77 h77_78
private theorem h78_79 : ScanCert 5200965 49152 (-410) (-655) := WideBlock0078.bound
private theorem h79_80 : ScanCert 5250117 49152 (-655) (-659) := WideBlock0079.bound
private theorem h78_80 : ScanCert 5200965 98304 (-410) (-659) := scan_join (a:=5200965) (n:=49152) (m:=49152) (v:=(-410)) (z:=(-655)) (t:=(-659)) h78_79 h79_80
private theorem h76_80 : ScanCert 5102661 196608 (-556) (-659) := scan_join (a:=5102661) (n:=98304) (m:=98304) (v:=(-556)) (z:=(-410)) (t:=(-659)) h76_78 h78_80
private theorem h72_80 : ScanCert 4906053 393216 (-334) (-659) := scan_join (a:=4906053) (n:=196608) (m:=196608) (v:=(-334)) (z:=(-556)) (t:=(-659)) h72_76 h76_80
private theorem h64_80 : ScanCert 4512837 786432 281 (-659) := scan_join (a:=4512837) (n:=393216) (m:=393216) (v:=281) (z:=(-334)) (t:=(-659)) h64_72 h72_80
private theorem h80_81 : ScanCert 5299269 49152 (-659) (-763) := WideBlock0080.bound
private theorem h81_82 : ScanCert 5348421 49152 (-763) (-599) := WideBlock0081.bound
private theorem h80_82 : ScanCert 5299269 98304 (-659) (-599) := scan_join (a:=5299269) (n:=49152) (m:=49152) (v:=(-659)) (z:=(-763)) (t:=(-599)) h80_81 h81_82
private theorem h82_83 : ScanCert 5397573 49152 (-599) (-494) := WideBlock0082.bound
private theorem h83_84 : ScanCert 5446725 49152 (-494) (-481) := WideBlock0083.bound
private theorem h82_84 : ScanCert 5397573 98304 (-599) (-481) := scan_join (a:=5397573) (n:=49152) (m:=49152) (v:=(-599)) (z:=(-494)) (t:=(-481)) h82_83 h83_84
private theorem h80_84 : ScanCert 5299269 196608 (-659) (-481) := scan_join (a:=5299269) (n:=98304) (m:=98304) (v:=(-659)) (z:=(-599)) (t:=(-481)) h80_82 h82_84
private theorem h84_85 : ScanCert 5495877 49152 (-481) (-341) := WideBlock0084.bound
private theorem h85_86 : ScanCert 5545029 49152 (-341) (-152) := WideBlock0085.bound
private theorem h84_86 : ScanCert 5495877 98304 (-481) (-152) := scan_join (a:=5495877) (n:=49152) (m:=49152) (v:=(-481)) (z:=(-341)) (t:=(-152)) h84_85 h85_86
private theorem h86_87 : ScanCert 5594181 49152 (-152) 181 := WideBlock0086.bound
private theorem h87_88 : ScanCert 5643333 49152 181 389 := WideBlock0087.bound
private theorem h86_88 : ScanCert 5594181 98304 (-152) 389 := scan_join (a:=5594181) (n:=49152) (m:=49152) (v:=(-152)) (z:=181) (t:=389) h86_87 h87_88
private theorem h84_88 : ScanCert 5495877 196608 (-481) 389 := scan_join (a:=5495877) (n:=98304) (m:=98304) (v:=(-481)) (z:=(-152)) (t:=389) h84_86 h86_88
private theorem h80_88 : ScanCert 5299269 393216 (-659) 389 := scan_join (a:=5299269) (n:=196608) (m:=196608) (v:=(-659)) (z:=(-481)) (t:=389) h80_84 h84_88
private theorem h88_89 : ScanCert 5692485 49152 389 332 := WideBlock0088.bound
private theorem h89_90 : ScanCert 5741637 49152 332 492 := WideBlock0089.bound
private theorem h88_90 : ScanCert 5692485 98304 389 492 := scan_join (a:=5692485) (n:=49152) (m:=49152) (v:=389) (z:=332) (t:=492) h88_89 h89_90
private theorem h90_91 : ScanCert 5790789 49152 492 498 := WideBlock0090.bound
private theorem h91_92 : ScanCert 5839941 49152 498 405 := WideBlock0091.bound
private theorem h90_92 : ScanCert 5790789 98304 492 405 := scan_join (a:=5790789) (n:=49152) (m:=49152) (v:=492) (z:=498) (t:=405) h90_91 h91_92
private theorem h88_92 : ScanCert 5692485 196608 389 405 := scan_join (a:=5692485) (n:=98304) (m:=98304) (v:=389) (z:=492) (t:=405) h88_90 h90_92
private theorem h92_93 : ScanCert 5889093 49152 405 131 := WideBlock0092.bound
private theorem h93_94 : ScanCert 5938245 49152 131 180 := WideBlock0093.bound
private theorem h92_94 : ScanCert 5889093 98304 405 180 := scan_join (a:=5889093) (n:=49152) (m:=49152) (v:=405) (z:=131) (t:=180) h92_93 h93_94
private theorem h94_95 : ScanCert 5987397 49152 180 226 := WideBlock0094.bound
private theorem h95_96 : ScanCert 6036549 49152 226 261 := WideBlock0095.bound
private theorem h94_96 : ScanCert 5987397 98304 180 261 := scan_join (a:=5987397) (n:=49152) (m:=49152) (v:=180) (z:=226) (t:=261) h94_95 h95_96
private theorem h92_96 : ScanCert 5889093 196608 405 261 := scan_join (a:=5889093) (n:=98304) (m:=98304) (v:=405) (z:=180) (t:=261) h92_94 h94_96
private theorem h88_96 : ScanCert 5692485 393216 389 261 := scan_join (a:=5692485) (n:=196608) (m:=196608) (v:=389) (z:=405) (t:=261) h88_92 h92_96
private theorem h80_96 : ScanCert 5299269 786432 (-659) 261 := scan_join (a:=5299269) (n:=393216) (m:=393216) (v:=(-659)) (z:=389) (t:=261) h80_88 h88_96
private theorem h64_96 : ScanCert 4512837 1572864 281 261 := scan_join (a:=4512837) (n:=786432) (m:=786432) (v:=281) (z:=(-659)) (t:=261) h64_80 h80_96
theorem bound : ScanCert 4512837 1572864 281 261 := h64_96
end ButheAnchor.Seven.Extended.WideBatch02
