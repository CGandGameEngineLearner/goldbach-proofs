import WideBlock0096
import WideBlock0097
import WideBlock0098
import WideBlock0099
import WideBlock0100
import WideBlock0101
import WideBlock0102
import WideBlock0103
import WideBlock0104
import WideBlock0105
import WideBlock0106
import WideBlock0107
import WideBlock0108
import WideBlock0109
import WideBlock0110
import WideBlock0111
import WideBlock0112
import WideBlock0113
import WideBlock0114
import WideBlock0115
import WideBlock0116
import WideBlock0117
import WideBlock0118
import WideBlock0119
import WideBlock0120
import WideBlock0121
import WideBlock0122
import WideBlock0123
import WideBlock0124
import WideBlock0125
import WideBlock0126
import WideBlock0127
namespace ButheAnchor.Seven.Extended.WideBatch03
private theorem h96_97 : ScanCert 6085701 49152 261 137 := WideBlock0096.bound
private theorem h97_98 : ScanCert 6134853 49152 137 184 := WideBlock0097.bound
private theorem h96_98 : ScanCert 6085701 98304 261 184 := scan_join (a:=6085701) (n:=49152) (m:=49152) (v:=261) (z:=137) (t:=184) h96_97 h97_98
private theorem h98_99 : ScanCert 6184005 49152 184 263 := WideBlock0098.bound
private theorem h99_100 : ScanCert 6233157 49152 263 342 := WideBlock0099.bound
private theorem h98_100 : ScanCert 6184005 98304 184 342 := scan_join (a:=6184005) (n:=49152) (m:=49152) (v:=184) (z:=263) (t:=342) h98_99 h99_100
private theorem h96_100 : ScanCert 6085701 196608 261 342 := scan_join (a:=6085701) (n:=98304) (m:=98304) (v:=261) (z:=184) (t:=342) h96_98 h98_100
private theorem h100_101 : ScanCert 6282309 49152 342 158 := WideBlock0100.bound
private theorem h101_102 : ScanCert 6331461 49152 158 528 := WideBlock0101.bound
private theorem h100_102 : ScanCert 6282309 98304 342 528 := scan_join (a:=6282309) (n:=49152) (m:=49152) (v:=342) (z:=158) (t:=528) h100_101 h101_102
private theorem h102_103 : ScanCert 6380613 49152 528 837 := WideBlock0102.bound
private theorem h103_104 : ScanCert 6429765 49152 837 1039 := WideBlock0103.bound
private theorem h102_104 : ScanCert 6380613 98304 528 1039 := scan_join (a:=6380613) (n:=49152) (m:=49152) (v:=528) (z:=837) (t:=1039) h102_103 h103_104
private theorem h100_104 : ScanCert 6282309 196608 342 1039 := scan_join (a:=6282309) (n:=98304) (m:=98304) (v:=342) (z:=528) (t:=1039) h100_102 h102_104
private theorem h96_104 : ScanCert 6085701 393216 261 1039 := scan_join (a:=6085701) (n:=196608) (m:=196608) (v:=261) (z:=342) (t:=1039) h96_100 h100_104
private theorem h104_105 : ScanCert 6478917 49152 1039 906 := WideBlock0104.bound
private theorem h105_106 : ScanCert 6528069 49152 906 827 := WideBlock0105.bound
private theorem h104_106 : ScanCert 6478917 98304 1039 827 := scan_join (a:=6478917) (n:=49152) (m:=49152) (v:=1039) (z:=906) (t:=827) h104_105 h105_106
private theorem h106_107 : ScanCert 6577221 49152 827 681 := WideBlock0106.bound
private theorem h107_108 : ScanCert 6626373 49152 681 505 := WideBlock0107.bound
private theorem h106_108 : ScanCert 6577221 98304 827 505 := scan_join (a:=6577221) (n:=49152) (m:=49152) (v:=827) (z:=681) (t:=505) h106_107 h107_108
private theorem h104_108 : ScanCert 6478917 196608 1039 505 := scan_join (a:=6478917) (n:=98304) (m:=98304) (v:=1039) (z:=827) (t:=505) h104_106 h106_108
private theorem h108_109 : ScanCert 6675525 49152 505 388 := WideBlock0108.bound
private theorem h109_110 : ScanCert 6724677 49152 388 372 := WideBlock0109.bound
private theorem h108_110 : ScanCert 6675525 98304 505 372 := scan_join (a:=6675525) (n:=49152) (m:=49152) (v:=505) (z:=388) (t:=372) h108_109 h109_110
private theorem h110_111 : ScanCert 6773829 49152 372 539 := WideBlock0110.bound
private theorem h111_112 : ScanCert 6822981 49152 539 370 := WideBlock0111.bound
private theorem h110_112 : ScanCert 6773829 98304 372 370 := scan_join (a:=6773829) (n:=49152) (m:=49152) (v:=372) (z:=539) (t:=370) h110_111 h111_112
private theorem h108_112 : ScanCert 6675525 196608 505 370 := scan_join (a:=6675525) (n:=98304) (m:=98304) (v:=505) (z:=372) (t:=370) h108_110 h110_112
private theorem h104_112 : ScanCert 6478917 393216 1039 370 := scan_join (a:=6478917) (n:=196608) (m:=196608) (v:=1039) (z:=505) (t:=370) h104_108 h108_112
private theorem h96_112 : ScanCert 6085701 786432 261 370 := scan_join (a:=6085701) (n:=393216) (m:=393216) (v:=261) (z:=1039) (t:=370) h96_104 h104_112
private theorem h112_113 : ScanCert 6872133 49152 370 129 := WideBlock0112.bound
private theorem h113_114 : ScanCert 6921285 49152 129 (-188) := WideBlock0113.bound
private theorem h112_114 : ScanCert 6872133 98304 370 (-188) := scan_join (a:=6872133) (n:=49152) (m:=49152) (v:=370) (z:=129) (t:=(-188)) h112_113 h113_114
private theorem h114_115 : ScanCert 6970437 49152 (-188) (-297) := WideBlock0114.bound
private theorem h115_116 : ScanCert 7019589 49152 (-297) (-637) := WideBlock0115.bound
private theorem h114_116 : ScanCert 6970437 98304 (-188) (-637) := scan_join (a:=6970437) (n:=49152) (m:=49152) (v:=(-188)) (z:=(-297)) (t:=(-637)) h114_115 h115_116
private theorem h112_116 : ScanCert 6872133 196608 370 (-637) := scan_join (a:=6872133) (n:=98304) (m:=98304) (v:=370) (z:=(-188)) (t:=(-637)) h112_114 h114_116
private theorem h116_117 : ScanCert 7068741 49152 (-637) (-967) := WideBlock0116.bound
private theorem h117_118 : ScanCert 7117893 49152 (-967) (-765) := WideBlock0117.bound
private theorem h116_118 : ScanCert 7068741 98304 (-637) (-765) := scan_join (a:=7068741) (n:=49152) (m:=49152) (v:=(-637)) (z:=(-967)) (t:=(-765)) h116_117 h117_118
private theorem h118_119 : ScanCert 7167045 49152 (-765) (-530) := WideBlock0118.bound
private theorem h119_120 : ScanCert 7216197 49152 (-530) (-572) := WideBlock0119.bound
private theorem h118_120 : ScanCert 7167045 98304 (-765) (-572) := scan_join (a:=7167045) (n:=49152) (m:=49152) (v:=(-765)) (z:=(-530)) (t:=(-572)) h118_119 h119_120
private theorem h116_120 : ScanCert 7068741 196608 (-637) (-572) := scan_join (a:=7068741) (n:=98304) (m:=98304) (v:=(-637)) (z:=(-765)) (t:=(-572)) h116_118 h118_120
private theorem h112_120 : ScanCert 6872133 393216 370 (-572) := scan_join (a:=6872133) (n:=196608) (m:=196608) (v:=370) (z:=(-637)) (t:=(-572)) h112_116 h116_120
private theorem h120_121 : ScanCert 7265349 49152 (-572) (-646) := WideBlock0120.bound
private theorem h121_122 : ScanCert 7314501 49152 (-646) (-603) := WideBlock0121.bound
private theorem h120_122 : ScanCert 7265349 98304 (-572) (-603) := scan_join (a:=7265349) (n:=49152) (m:=49152) (v:=(-572)) (z:=(-646)) (t:=(-603)) h120_121 h121_122
private theorem h122_123 : ScanCert 7363653 49152 (-603) (-370) := WideBlock0122.bound
private theorem h123_124 : ScanCert 7412805 49152 (-370) (-225) := WideBlock0123.bound
private theorem h122_124 : ScanCert 7363653 98304 (-603) (-225) := scan_join (a:=7363653) (n:=49152) (m:=49152) (v:=(-603)) (z:=(-370)) (t:=(-225)) h122_123 h123_124
private theorem h120_124 : ScanCert 7265349 196608 (-572) (-225) := scan_join (a:=7265349) (n:=98304) (m:=98304) (v:=(-572)) (z:=(-603)) (t:=(-225)) h120_122 h122_124
private theorem h124_125 : ScanCert 7461957 49152 (-225) 13 := WideBlock0124.bound
private theorem h125_126 : ScanCert 7511109 49152 13 (-273) := WideBlock0125.bound
private theorem h124_126 : ScanCert 7461957 98304 (-225) (-273) := scan_join (a:=7461957) (n:=49152) (m:=49152) (v:=(-225)) (z:=13) (t:=(-273)) h124_125 h125_126
private theorem h126_127 : ScanCert 7560261 49152 (-273) (-283) := WideBlock0126.bound
private theorem h127_128 : ScanCert 7609413 49152 (-283) (-210) := WideBlock0127.bound
private theorem h126_128 : ScanCert 7560261 98304 (-273) (-210) := scan_join (a:=7560261) (n:=49152) (m:=49152) (v:=(-273)) (z:=(-283)) (t:=(-210)) h126_127 h127_128
private theorem h124_128 : ScanCert 7461957 196608 (-225) (-210) := scan_join (a:=7461957) (n:=98304) (m:=98304) (v:=(-225)) (z:=(-273)) (t:=(-210)) h124_126 h126_128
private theorem h120_128 : ScanCert 7265349 393216 (-572) (-210) := scan_join (a:=7265349) (n:=196608) (m:=196608) (v:=(-572)) (z:=(-225)) (t:=(-210)) h120_124 h124_128
private theorem h112_128 : ScanCert 6872133 786432 370 (-210) := scan_join (a:=6872133) (n:=393216) (m:=393216) (v:=370) (z:=(-572)) (t:=(-210)) h112_120 h120_128
private theorem h96_128 : ScanCert 6085701 1572864 261 (-210) := scan_join (a:=6085701) (n:=786432) (m:=786432) (v:=261) (z:=370) (t:=(-210)) h96_112 h112_128
theorem bound : ScanCert 6085701 1572864 261 (-210) := h96_128
end ButheAnchor.Seven.Extended.WideBatch03
