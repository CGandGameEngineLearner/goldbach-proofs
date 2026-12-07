module
public import SparseRows
import SparseBlock1093
import SparseBlock1094
import SparseBlock1095
namespace ButheNumeric.SparseGroup250
private theorem b126751_0_1 : SumOk 7889484 126751 2808 1 2808 1 := SparseBlock1093.p23
private theorem s126751 : Sparse 126751 126752 := certified_single (of_row_sum (s:=2808) (by decide) (by decide) b126751_0_1)
private theorem gap126751 : Sparse 126752 126757 := skip_interval (n:=5) (w:=0x4028080620) (by decide +kernel)
private theorem b126757_0_1 : SumOk 7889110 126757 2808 1 2808 1 := SparseBlock1093.p24
private theorem s126757 : Sparse 126757 126758 := certified_single (of_row_sum (s:=2808) (by decide) (by decide) b126757_0_1)
private theorem gap126757 : Sparse 126758 126761 := skip_interval (n:=3) (w:=0x200602) (by decide +kernel)
private theorem b126761_0_1 : SumOk 7888861 126761 2808 1 2688 4221 := SparseBlock1093.p25
private theorem b126761_1_2 : SumOk 7888861 126761 2808 2689 120 (-4220) := SparseBlock1094.p0
private theorem b126761_0_2 : SumOk 7888861 126761 2808 1 2808 1 := join (v:=7888861) (i:=126761) (s:=2808) (a:=1) (n:=2688) (m:=120) (z:=4221) (w:=(-4220)) b126761_0_1 b126761_1_2
private theorem s126761 : Sparse 126761 126762 := certified_single (of_row_sum (s:=2808) (by decide) (by decide) b126761_0_2)
private theorem gap126761 : Sparse 126762 126781 := skip_interval (n:=19) (w:=0x10c202018203202a5810060208840da02288106202) (by decide +kernel)
private theorem b126781_0_1 : SumOk 7887617 126781 2808 1 2808 1 := SparseBlock1094.p1
private theorem s126781 : Sparse 126781 126782 := certified_single (of_row_sum (s:=2808) (by decide) (by decide) b126781_0_1)
private theorem gap126781 : Sparse 126782 126823 := skip_interval (n:=41) (w:=0x20f81036020e8800a0201811a602568200602028102202048402e02058100602338200e02018102602029001202) (by decide +kernel)
private theorem b126823_0_1 : SumOk 7885005 126823 2808 1 2808 1 := SparseBlock1094.p2
private theorem s126823 : Sparse 126823 126824 := certified_single (of_row_sum (s:=2808) (by decide) (by decide) b126823_0_1)
private theorem gap126823 : Sparse 126824 126827 := skip_interval (n:=3) (w:=0x80608) (by decide +kernel)
private theorem b126827_0_1 : SumOk 7884756 126827 2807 1 2807 1 := SparseBlock1094.p3
private theorem s126827 : Sparse 126827 126828 := certified_single (of_row_sum (s:=2807) (by decide) (by decide) b126827_0_1)
private theorem gap126827 : Sparse 126828 126839 := skip_interval (n:=11) (w:=0x81204028080e10018086a04) (by decide +kernel)
private theorem b126839_0_1 : SumOk 7884010 126839 2807 1 2807 1 := SparseBlock1094.p4
private theorem s126839 : Sparse 126839 126840 := certified_single (of_row_sum (s:=2807) (by decide) (by decide) b126839_0_1)
private theorem gap126839 : Sparse 126840 126851 := skip_interval (n:=11) (w:=0x80680038080a04018081608) (by decide +kernel)
private theorem b126851_0_1 : SumOk 7883264 126851 2807 1 2807 1 := SparseBlock1094.p5
private theorem s126851 : Sparse 126851 126852 := certified_single (of_row_sum (s:=2807) (by decide) (by decide) b126851_0_1)
private theorem gap126851 : Sparse 126852 126857 := skip_interval (n:=5) (w:=0x8048085e04) (by decide +kernel)
private theorem b126857_0_1 : SumOk 7882891 126857 2807 1 2807 1 := SparseBlock1094.p6
private theorem s126857 : Sparse 126857 126858 := certified_single (of_row_sum (s:=2807) (by decide) (by decide) b126857_0_1)
private theorem gap126857 : Sparse 126858 126859 := skip_interval (n:=1) (w:=0x2) (by decide +kernel)
private theorem b126859_0_1 : SumOk 7882767 126859 2807 1 2807 1 := SparseBlock1094.p7
private theorem s126859 : Sparse 126859 126860 := certified_single (of_row_sum (s:=2807) (by decide) (by decide) b126859_0_1)
private theorem gap126859 : Sparse 126860 126913 := skip_interval (n:=53) (w:=0x40598081204058080a08018082604388080610028081a04048080e086f80806040f8096a20018088e046580836089080a4a04018080a10058080604) (by decide +kernel)
private theorem b126913_0_1 : SumOk 7879413 126913 2807 1 2807 1 := SparseBlock1094.p8
private theorem s126913 : Sparse 126913 126914 := certified_single (of_row_sum (s:=2807) (by decide) (by decide) b126913_0_1)
private theorem gap126913 : Sparse 126914 126923 := skip_interval (n:=9) (w:=0x2018215202038100602) (by decide +kernel)
private theorem b126923_0_1 : SumOk 7878792 126923 2806 1 2806 1 := SparseBlock1094.p9
private theorem s126923 : Sparse 126923 126924 := certified_single (of_row_sum (s:=2806) (by decide) (by decide) b126923_0_1)
private theorem gap126923 : Sparse 126924 126943 := skip_interval (n:=19) (w:=0x87a04018082e0802808060403808f210288083204) (by decide +kernel)
private theorem b126943_0_1 : SumOk 7877551 126943 2806 1 2806 1 := SparseBlock1094.p10
private theorem s126943 : Sparse 126943 126944 := certified_single (of_row_sum (s:=2806) (by decide) (by decide) b126943_0_1)
private theorem gap126943 : Sparse 126944 126949 := skip_interval (n:=5) (w:=0x4128081220) (by decide +kernel)
private theorem b126949_0_1 : SumOk 7877179 126949 2806 1 2806 1 := SparseBlock1094.p11
private theorem s126949 : Sparse 126949 126950 := certified_single (of_row_sum (s:=2806) (by decide) (by decide) b126949_0_1)
private theorem gap126949 : Sparse 126950 126961 := skip_interval (n:=11) (w:=0x406202018100a02278200602) (by decide +kernel)
private theorem b126961_0_1 : SumOk 7876434 126961 2806 1 2806 1 := SparseBlock1094.p12
private theorem s126961 : Sparse 126961 126962 := certified_single (of_row_sum (s:=2806) (by decide) (by decide) b126961_0_1)
private theorem gap126961 : Sparse 126962 126967 := skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel)
private theorem b126967_0_1 : SumOk 7876062 126967 2806 1 2806 1 := SparseBlock1094.p13
private theorem s126967 : Sparse 126967 126968 := certified_single (of_row_sum (s:=2806) (by decide) (by decide) b126967_0_1)
private theorem gap126967 : Sparse 126968 126989 := skip_interval (n:=21) (w:=0x4018080a080b808360415808261f018080e04068080608) (by decide +kernel)
private theorem b126989_0_1 : SumOk 7874697 126989 2806 1 2806 1 := SparseBlock1094.p14
private theorem s126989 : Sparse 126989 126990 := certified_single (of_row_sum (s:=2806) (by decide) (by decide) b126989_0_1)
private theorem gap126989 : Sparse 126990 127031 := skip_interval (n:=41) (w:=0x20181076020c8400602128108e02048200a024e810060235880220201810b202038201202068100a02018412e02) (by decide +kernel)
private theorem b127031_0_1 : SumOk 7872094 127031 2805 1 2805 1 := SparseBlock1094.p15
private theorem s127031 : Sparse 127031 127032 := certified_single (of_row_sum (s:=2805) (by decide) (by decide) b127031_0_1)
private theorem gap127031 : Sparse 127032 127033 := skip_interval (n:=1) (w:=0x8) (by decide +kernel)
private theorem b127033_0_1 : SumOk 7871970 127033 2805 1 2805 1 := SparseBlock1094.p16
private theorem s127033 : Sparse 127033 127034 := certified_single (of_row_sum (s:=2805) (by decide) (by decide) b127033_0_1)
private theorem gap127033 : Sparse 127034 127037 := skip_interval (n:=3) (w:=0x103602) (by decide +kernel)
private theorem b127037_0_1 : SumOk 7871722 127037 2805 1 2805 1 := SparseBlock1094.p17
private theorem s127037 : Sparse 127037 127038 := certified_single (of_row_sum (s:=2805) (by decide) (by decide) b127037_0_1)
private theorem gap127037 : Sparse 127038 127051 := skip_interval (n:=13) (w:=0x2068200602028100e02019001602) (by decide +kernel)
private theorem b127051_0_1 : SumOk 7870855 127051 2805 1 2805 1 := SparseBlock1094.p18
private theorem s127051 : Sparse 127051 127052 := certified_single (of_row_sum (s:=2805) (by decide) (by decide) b127051_0_1)
private theorem gap127051 : Sparse 127052 127079 := skip_interval (n:=27) (w:=0x806040c808a620048083e048d80806081e8081604018086210028081204) (by decide +kernel)
private theorem b127079_0_1 : SumOk 7869120 127079 2805 1 2805 1 := SparseBlock1094.p19
private theorem s127079 : Sparse 127079 127080 := certified_single (of_row_sum (s:=2805) (by decide) (by decide) b127079_0_1)
private theorem gap127079 : Sparse 127080 127081 := skip_interval (n:=1) (w:=0x8) (by decide +kernel)
private theorem b127081_0_1 : SumOk 7868996 127081 2805 1 2805 1 := SparseBlock1094.p20
private theorem s127081 : Sparse 127081 127082 := certified_single (of_row_sum (s:=2805) (by decide) (by decide) b127081_0_1)
private theorem gap127081 : Sparse 127082 127103 := skip_interval (n:=21) (w:=0x2018100e024a8200602248102602798414e02028100602) (by decide +kernel)
private theorem b127103_0_1 : SumOk 7867634 127103 2804 1 2804 1 := SparseBlock1094.p21
private theorem s127103 : Sparse 127103 127104 := certified_single (of_row_sum (s:=2804) (by decide) (by decide) b127103_0_1)
private theorem gap127103 : Sparse 127104 127123 := skip_interval (n:=19) (w:=0x82e100180a7a04028080608278082204048080a80) (by decide +kernel)
private theorem b127123_0_1 : SumOk 7866397 127123 2804 1 2804 1 := SparseBlock1094.p22
private theorem s127123 : Sparse 127123 127124 := certified_single (of_row_sum (s:=2804) (by decide) (by decide) b127123_0_1)
private theorem gap127123 : Sparse 127124 127133 := skip_interval (n:=9) (w:=0x4018082608038081204) (by decide +kernel)
private theorem b127133_0_1 : SumOk 7865778 127133 2804 1 2804 1 := SparseBlock1094.p23
private theorem s127133 : Sparse 127133 127134 := certified_single (of_row_sum (s:=2804) (by decide) (by decide) b127133_0_1)
private theorem gap127133 : Sparse 127134 127139 := skip_interval (n:=5) (w:=0x2018800a02) (by decide +kernel)
private theorem b127139_0_1 : SumOk 7865407 127139 2804 1 2804 1 := SparseBlock1094.p24
private theorem s127139 : Sparse 127139 127140 := certified_single (of_row_sum (s:=2804) (by decide) (by decide) b127139_0_1)
private theorem gap127139 : Sparse 127140 127157 := skip_interval (n:=17) (w:=0x4018081a101580806041a8080a080d8080e04) (by decide +kernel)
private theorem b127157_0_1 : SumOk 7864293 127157 2804 1 2804 1 := SparseBlock1094.p25
private theorem s127157 : Sparse 127157 127158 := certified_single (of_row_sum (s:=2804) (by decide) (by decide) b127157_0_1)
private theorem gap127157 : Sparse 127158 127163 := skip_interval (n:=5) (w:=0x204820ca02) (by decide +kernel)
private theorem b127163_0_1 : SumOk 7863922 127163 2804 1 1536 8012 := SparseBlock1094.p26
private theorem b127163_1_2 : SumOk 7863922 127163 2804 1537 1268 (-8011) := SparseBlock1095.p0
private theorem b127163_0_2 : SumOk 7863922 127163 2804 1 2804 1 := join (v:=7863922) (i:=127163) (s:=2804) (a:=1) (n:=1536) (m:=1268) (z:=8012) (w:=(-8011)) b127163_0_1 b127163_1_2
private theorem s127163 : Sparse 127163 127164 := certified_single (of_row_sum (s:=2804) (by decide) (by decide) b127163_0_2)
private theorem gap127163 : Sparse 127164 127189 := skip_interval (n:=25) (w:=0x460808061003808b2040480822080c80806043c8080e40018080a04) (by decide +kernel)
private theorem b127189_0_1 : SumOk 7862315 127189 2803 1 2803 1 := SparseBlock1095.p1
private theorem s127189 : Sparse 127189 127190 := certified_single (of_row_sum (s:=2803) (by decide) (by decide) b127189_0_1)
private theorem gap127189 : Sparse 127190 127207 := skip_interval (n:=17) (w:=0x2028100602418826e020d8100a02058200602) (by decide +kernel)
private theorem b127207_0_1 : SumOk 7861202 127207 2803 1 2803 1 := SparseBlock1095.p2
private theorem s127207 : Sparse 127207 127208 := certified_single (of_row_sum (s:=2803) (by decide) (by decide) b127207_0_1)
private theorem gap127207 : Sparse 127208 127217 := skip_interval (n:=9) (w:=0x10048082e04038080608) (by decide +kernel)
private theorem b127217_0_1 : SumOk 7860584 127217 2803 1 2803 1 := SparseBlock1095.p3
private theorem s127217 : Sparse 127217 127218 := certified_single (of_row_sum (s:=2803) (by decide) (by decide) b127217_0_1)
private theorem gap127217 : Sparse 127218 127219 := skip_interval (n:=1) (w:=0x2) (by decide +kernel)
private theorem b127219_0_1 : SumOk 7860461 127219 2803 1 2803 1 := SparseBlock1095.p4
private theorem s127219 : Sparse 127219 127220 := certified_single (of_row_sum (s:=2803) (by decide) (by decide) b127219_0_1)
private theorem gap127219 : Sparse 127220 127241 := skip_interval (n:=21) (w:=0x8018081604028081300068085e040180832080e8080604) (by decide +kernel)
private theorem b127241_0_1 : SumOk 7859102 127241 2803 1 2803 1 := SparseBlock1095.p5
private theorem s127241 : Sparse 127241 127242 := certified_single (of_row_sum (s:=2803) (by decide) (by decide) b127241_0_1)
private theorem gap127241 : Sparse 127242 127247 := skip_interval (n:=5) (w:=0x2018102602) (by decide +kernel)
private theorem b127247_0_1 : SumOk 7858731 127247 2803 1 2803 1 := SparseBlock1095.p6
private theorem s127247 : Sparse 127247 127248 := certified_single (of_row_sum (s:=2803) (by decide) (by decide) b127247_0_1)
private theorem gap127247 : Sparse 127248 127249 := skip_interval (n:=1) (w:=0x10) (by decide +kernel)
private theorem b127249_0_1 : SumOk 7858607 127249 2803 1 2803 1 := SparseBlock1095.p7
private theorem s127249 : Sparse 127249 127250 := certified_single (of_row_sum (s:=2803) (by decide) (by decide) b127249_0_1)
private theorem gap127249 : Sparse 127250 127261 := skip_interval (n:=11) (w:=0x101602018200a021a810a202) (by decide +kernel)
private theorem b127261_0_1 : SumOk 7857866 127261 2803 1 2803 1 := SparseBlock1095.p8
private theorem s127261 : Sparse 127261 127262 := certified_single (of_row_sum (s:=2803) (by decide) (by decide) b127261_0_1)
private theorem gap127261 : Sparse 127262 127271 := skip_interval (n:=9) (w:=0x2048100e02028800602) (by decide +kernel)
private theorem b127271_0_1 : SumOk 7857249 127271 2803 1 2803 1 := SparseBlock1095.p9
private theorem s127271 : Sparse 127271 127272 := certified_single (of_row_sum (s:=2803) (by decide) (by decide) b127271_0_1)
private theorem gap127271 : Sparse 127272 127277 := skip_interval (n:=5) (w:=0x4018091208) (by decide +kernel)
private theorem b127277_0_1 : SumOk 7856879 127277 2803 1 2803 1 := SparseBlock1095.p10
private theorem s127277 : Sparse 127277 127278 := certified_single (of_row_sum (s:=2803) (by decide) (by decide) b127277_0_1)
private theorem gap127277 : Sparse 127278 127289 := skip_interval (n:=11) (w:=0x201202028101a02018402202) (by decide +kernel)
private theorem b127289_0_1 : SumOk 7856138 127289 2802 1 2802 1 := SparseBlock1095.p11
private theorem s127289 : Sparse 127289 127290 := certified_single (of_row_sum (s:=2802) (by decide) (by decide) b127289_0_1)
private theorem gap127289 : Sparse 127290 127291 := skip_interval (n:=1) (w:=0x2) (by decide +kernel)
private theorem b127291_0_1 : SumOk 7856014 127291 2802 1 2802 1 := SparseBlock1095.p12
private theorem s127291 : Sparse 127291 127292 := certified_single (of_row_sum (s:=2802) (by decide) (by decide) b127291_0_1)
private theorem gap127291 : Sparse 127292 127297 := skip_interval (n:=5) (w:=0x40028080604) (by decide +kernel)
private theorem b127297_0_1 : SumOk 7855644 127297 2802 1 2802 1 := SparseBlock1095.p13
private theorem s127297 : Sparse 127297 127298 := certified_single (of_row_sum (s:=2802) (by decide) (by decide) b127297_0_1)
private theorem gap127297 : Sparse 127298 127301 := skip_interval (n:=3) (w:=0x100602) (by decide +kernel)
private theorem b127301_0_1 : SumOk 7855397 127301 2802 1 2802 1 := SparseBlock1095.p14
private theorem s127301 : Sparse 127301 127302 := certified_single (of_row_sum (s:=2802) (by decide) (by decide) b127301_0_1)
private theorem gap127301 : Sparse 127302 127321 := skip_interval (n:=19) (w:=0x202602018100a02088400602038107a020d8201602) (by decide +kernel)
private theorem b127321_0_1 : SumOk 7854163 127321 2802 1 2802 1 := SparseBlock1095.p15
private theorem s127321 : Sparse 127321 127322 := certified_single (of_row_sum (s:=2802) (by decide) (by decide) b127321_0_1)
private theorem gap127321 : Sparse 127322 127331 := skip_interval (n:=9) (w:=0x2018813a020c8101202) (by decide +kernel)
private theorem b127331_0_1 : SumOk 7853547 127331 2802 1 2802 1 := SparseBlock1095.p16
private theorem s127331 : Sparse 127331 127332 := certified_single (of_row_sum (s:=2802) (by decide) (by decide) b127331_0_1)
private theorem gap127331 : Sparse 127332 127343 := skip_interval (n:=11) (w:=0x812040e8080e0801809be04) (by decide +kernel)
private theorem b127343_0_1 : SumOk 7852806 127343 2802 1 2802 1 := SparseBlock1095.p17
private theorem s127343 : Sparse 127343 127344 := certified_single (of_row_sum (s:=2802) (by decide) (by decide) b127343_0_1)
private theorem gap127343 : Sparse 127344 127363 := skip_interval (n:=19) (w:=0x81a800d80826040280806081880ab604018080a10) (by decide +kernel)
private theorem b127363_0_1 : SumOk 7851573 127363 2802 1 2802 1 := SparseBlock1095.p18
private theorem s127363 : Sparse 127363 127364 := certified_single (of_row_sum (s:=2802) (by decide) (by decide) b127363_0_1)
private theorem gap127363 : Sparse 127364 127373 := skip_interval (n:=9) (w:=0x4018081608218080604) (by decide +kernel)
private theorem b127373_0_1 : SumOk 7850957 127373 2801 1 2801 1 := SparseBlock1095.p19
private theorem s127373 : Sparse 127373 127374 := certified_single (of_row_sum (s:=2801) (by decide) (by decide) b127373_0_1)
private theorem gap127373 : Sparse 127374 127399 := skip_interval (n:=25) (w:=0x20b8101202038801602018101a02028200602088100e0204840fa02) (by decide +kernel)
private theorem h0_1 : Sparse 126751 126752 := s126751
private theorem h1_2 : Sparse 126752 126757 := gap126751
private theorem h2_3 : Sparse 126757 126758 := s126757
private theorem h1_3 : Sparse 126752 126758 := sparse_join (b:=126757) h1_2 h2_3
private theorem h0_3 : Sparse 126751 126758 := sparse_join (b:=126752) h0_1 h1_3
private theorem h3_4 : Sparse 126758 126761 := gap126757
private theorem h4_5 : Sparse 126761 126762 := s126761
private theorem h5_6 : Sparse 126762 126781 := gap126761
private theorem h4_6 : Sparse 126761 126781 := sparse_join (b:=126762) h4_5 h5_6
private theorem h3_6 : Sparse 126758 126781 := sparse_join (b:=126761) h3_4 h4_6
private theorem h0_6 : Sparse 126751 126781 := sparse_join (b:=126758) h0_3 h3_6
private theorem h6_7 : Sparse 126781 126782 := s126781
private theorem h7_8 : Sparse 126782 126823 := gap126781
private theorem h8_9 : Sparse 126823 126824 := s126823
private theorem h7_9 : Sparse 126782 126824 := sparse_join (b:=126823) h7_8 h8_9
private theorem h6_9 : Sparse 126781 126824 := sparse_join (b:=126782) h6_7 h7_9
private theorem h9_10 : Sparse 126824 126827 := gap126823
private theorem h10_11 : Sparse 126827 126828 := s126827
private theorem h11_12 : Sparse 126828 126839 := gap126827
private theorem h10_12 : Sparse 126827 126839 := sparse_join (b:=126828) h10_11 h11_12
private theorem h9_12 : Sparse 126824 126839 := sparse_join (b:=126827) h9_10 h10_12
private theorem h6_12 : Sparse 126781 126839 := sparse_join (b:=126824) h6_9 h9_12
private theorem h0_12 : Sparse 126751 126839 := sparse_join (b:=126781) h0_6 h6_12
private theorem h12_13 : Sparse 126839 126840 := s126839
private theorem h13_14 : Sparse 126840 126851 := gap126839
private theorem h14_15 : Sparse 126851 126852 := s126851
private theorem h13_15 : Sparse 126840 126852 := sparse_join (b:=126851) h13_14 h14_15
private theorem h12_15 : Sparse 126839 126852 := sparse_join (b:=126840) h12_13 h13_15
private theorem h15_16 : Sparse 126852 126857 := gap126851
private theorem h16_17 : Sparse 126857 126858 := s126857
private theorem h17_18 : Sparse 126858 126859 := gap126857
private theorem h16_18 : Sparse 126857 126859 := sparse_join (b:=126858) h16_17 h17_18
private theorem h15_18 : Sparse 126852 126859 := sparse_join (b:=126857) h15_16 h16_18
private theorem h12_18 : Sparse 126839 126859 := sparse_join (b:=126852) h12_15 h15_18
private theorem h18_19 : Sparse 126859 126860 := s126859
private theorem h19_20 : Sparse 126860 126913 := gap126859
private theorem h20_21 : Sparse 126913 126914 := s126913
private theorem h19_21 : Sparse 126860 126914 := sparse_join (b:=126913) h19_20 h20_21
private theorem h18_21 : Sparse 126859 126914 := sparse_join (b:=126860) h18_19 h19_21
private theorem h21_22 : Sparse 126914 126923 := gap126913
private theorem h22_23 : Sparse 126923 126924 := s126923
private theorem h23_24 : Sparse 126924 126943 := gap126923
private theorem h22_24 : Sparse 126923 126943 := sparse_join (b:=126924) h22_23 h23_24
private theorem h21_24 : Sparse 126914 126943 := sparse_join (b:=126923) h21_22 h22_24
private theorem h18_24 : Sparse 126859 126943 := sparse_join (b:=126914) h18_21 h21_24
private theorem h12_24 : Sparse 126839 126943 := sparse_join (b:=126859) h12_18 h18_24
private theorem h0_24 : Sparse 126751 126943 := sparse_join (b:=126839) h0_12 h12_24
private theorem h24_25 : Sparse 126943 126944 := s126943
private theorem h25_26 : Sparse 126944 126949 := gap126943
private theorem h26_27 : Sparse 126949 126950 := s126949
private theorem h25_27 : Sparse 126944 126950 := sparse_join (b:=126949) h25_26 h26_27
private theorem h24_27 : Sparse 126943 126950 := sparse_join (b:=126944) h24_25 h25_27
private theorem h27_28 : Sparse 126950 126961 := gap126949
private theorem h28_29 : Sparse 126961 126962 := s126961
private theorem h29_30 : Sparse 126962 126967 := gap126961
private theorem h28_30 : Sparse 126961 126967 := sparse_join (b:=126962) h28_29 h29_30
private theorem h27_30 : Sparse 126950 126967 := sparse_join (b:=126961) h27_28 h28_30
private theorem h24_30 : Sparse 126943 126967 := sparse_join (b:=126950) h24_27 h27_30
private theorem h30_31 : Sparse 126967 126968 := s126967
private theorem h31_32 : Sparse 126968 126989 := gap126967
private theorem h32_33 : Sparse 126989 126990 := s126989
private theorem h31_33 : Sparse 126968 126990 := sparse_join (b:=126989) h31_32 h32_33
private theorem h30_33 : Sparse 126967 126990 := sparse_join (b:=126968) h30_31 h31_33
private theorem h33_34 : Sparse 126990 127031 := gap126989
private theorem h34_35 : Sparse 127031 127032 := s127031
private theorem h35_36 : Sparse 127032 127033 := gap127031
private theorem h34_36 : Sparse 127031 127033 := sparse_join (b:=127032) h34_35 h35_36
private theorem h33_36 : Sparse 126990 127033 := sparse_join (b:=127031) h33_34 h34_36
private theorem h30_36 : Sparse 126967 127033 := sparse_join (b:=126990) h30_33 h33_36
private theorem h24_36 : Sparse 126943 127033 := sparse_join (b:=126967) h24_30 h30_36
private theorem h36_37 : Sparse 127033 127034 := s127033
private theorem h37_38 : Sparse 127034 127037 := gap127033
private theorem h38_39 : Sparse 127037 127038 := s127037
private theorem h37_39 : Sparse 127034 127038 := sparse_join (b:=127037) h37_38 h38_39
private theorem h36_39 : Sparse 127033 127038 := sparse_join (b:=127034) h36_37 h37_39
private theorem h39_40 : Sparse 127038 127051 := gap127037
private theorem h40_41 : Sparse 127051 127052 := s127051
private theorem h41_42 : Sparse 127052 127079 := gap127051
private theorem h40_42 : Sparse 127051 127079 := sparse_join (b:=127052) h40_41 h41_42
private theorem h39_42 : Sparse 127038 127079 := sparse_join (b:=127051) h39_40 h40_42
private theorem h36_42 : Sparse 127033 127079 := sparse_join (b:=127038) h36_39 h39_42
private theorem h42_43 : Sparse 127079 127080 := s127079
private theorem h43_44 : Sparse 127080 127081 := gap127079
private theorem h44_45 : Sparse 127081 127082 := s127081
private theorem h43_45 : Sparse 127080 127082 := sparse_join (b:=127081) h43_44 h44_45
private theorem h42_45 : Sparse 127079 127082 := sparse_join (b:=127080) h42_43 h43_45
private theorem h45_46 : Sparse 127082 127103 := gap127081
private theorem h46_47 : Sparse 127103 127104 := s127103
private theorem h47_48 : Sparse 127104 127123 := gap127103
private theorem h46_48 : Sparse 127103 127123 := sparse_join (b:=127104) h46_47 h47_48
private theorem h45_48 : Sparse 127082 127123 := sparse_join (b:=127103) h45_46 h46_48
private theorem h42_48 : Sparse 127079 127123 := sparse_join (b:=127082) h42_45 h45_48
private theorem h36_48 : Sparse 127033 127123 := sparse_join (b:=127079) h36_42 h42_48
private theorem h24_48 : Sparse 126943 127123 := sparse_join (b:=127033) h24_36 h36_48
private theorem h0_48 : Sparse 126751 127123 := sparse_join (b:=126943) h0_24 h24_48
private theorem h48_49 : Sparse 127123 127124 := s127123
private theorem h49_50 : Sparse 127124 127133 := gap127123
private theorem h50_51 : Sparse 127133 127134 := s127133
private theorem h49_51 : Sparse 127124 127134 := sparse_join (b:=127133) h49_50 h50_51
private theorem h48_51 : Sparse 127123 127134 := sparse_join (b:=127124) h48_49 h49_51
private theorem h51_52 : Sparse 127134 127139 := gap127133
private theorem h52_53 : Sparse 127139 127140 := s127139
private theorem h53_54 : Sparse 127140 127157 := gap127139
private theorem h52_54 : Sparse 127139 127157 := sparse_join (b:=127140) h52_53 h53_54
private theorem h51_54 : Sparse 127134 127157 := sparse_join (b:=127139) h51_52 h52_54
private theorem h48_54 : Sparse 127123 127157 := sparse_join (b:=127134) h48_51 h51_54
private theorem h54_55 : Sparse 127157 127158 := s127157
private theorem h55_56 : Sparse 127158 127163 := gap127157
private theorem h56_57 : Sparse 127163 127164 := s127163
private theorem h55_57 : Sparse 127158 127164 := sparse_join (b:=127163) h55_56 h56_57
private theorem h54_57 : Sparse 127157 127164 := sparse_join (b:=127158) h54_55 h55_57
private theorem h57_58 : Sparse 127164 127189 := gap127163
private theorem h58_59 : Sparse 127189 127190 := s127189
private theorem h59_60 : Sparse 127190 127207 := gap127189
private theorem h58_60 : Sparse 127189 127207 := sparse_join (b:=127190) h58_59 h59_60
private theorem h57_60 : Sparse 127164 127207 := sparse_join (b:=127189) h57_58 h58_60
private theorem h54_60 : Sparse 127157 127207 := sparse_join (b:=127164) h54_57 h57_60
private theorem h48_60 : Sparse 127123 127207 := sparse_join (b:=127157) h48_54 h54_60
private theorem h60_61 : Sparse 127207 127208 := s127207
private theorem h61_62 : Sparse 127208 127217 := gap127207
private theorem h62_63 : Sparse 127217 127218 := s127217
private theorem h61_63 : Sparse 127208 127218 := sparse_join (b:=127217) h61_62 h62_63
private theorem h60_63 : Sparse 127207 127218 := sparse_join (b:=127208) h60_61 h61_63
private theorem h63_64 : Sparse 127218 127219 := gap127217
private theorem h64_65 : Sparse 127219 127220 := s127219
private theorem h65_66 : Sparse 127220 127241 := gap127219
private theorem h64_66 : Sparse 127219 127241 := sparse_join (b:=127220) h64_65 h65_66
private theorem h63_66 : Sparse 127218 127241 := sparse_join (b:=127219) h63_64 h64_66
private theorem h60_66 : Sparse 127207 127241 := sparse_join (b:=127218) h60_63 h63_66
private theorem h66_67 : Sparse 127241 127242 := s127241
private theorem h67_68 : Sparse 127242 127247 := gap127241
private theorem h68_69 : Sparse 127247 127248 := s127247
private theorem h67_69 : Sparse 127242 127248 := sparse_join (b:=127247) h67_68 h68_69
private theorem h66_69 : Sparse 127241 127248 := sparse_join (b:=127242) h66_67 h67_69
private theorem h69_70 : Sparse 127248 127249 := gap127247
private theorem h70_71 : Sparse 127249 127250 := s127249
private theorem h71_72 : Sparse 127250 127261 := gap127249
private theorem h70_72 : Sparse 127249 127261 := sparse_join (b:=127250) h70_71 h71_72
private theorem h69_72 : Sparse 127248 127261 := sparse_join (b:=127249) h69_70 h70_72
private theorem h66_72 : Sparse 127241 127261 := sparse_join (b:=127248) h66_69 h69_72
private theorem h60_72 : Sparse 127207 127261 := sparse_join (b:=127241) h60_66 h66_72
private theorem h48_72 : Sparse 127123 127261 := sparse_join (b:=127207) h48_60 h60_72
private theorem h72_73 : Sparse 127261 127262 := s127261
private theorem h73_74 : Sparse 127262 127271 := gap127261
private theorem h74_75 : Sparse 127271 127272 := s127271
private theorem h73_75 : Sparse 127262 127272 := sparse_join (b:=127271) h73_74 h74_75
private theorem h72_75 : Sparse 127261 127272 := sparse_join (b:=127262) h72_73 h73_75
private theorem h75_76 : Sparse 127272 127277 := gap127271
private theorem h76_77 : Sparse 127277 127278 := s127277
private theorem h77_78 : Sparse 127278 127289 := gap127277
private theorem h76_78 : Sparse 127277 127289 := sparse_join (b:=127278) h76_77 h77_78
private theorem h75_78 : Sparse 127272 127289 := sparse_join (b:=127277) h75_76 h76_78
private theorem h72_78 : Sparse 127261 127289 := sparse_join (b:=127272) h72_75 h75_78
private theorem h78_79 : Sparse 127289 127290 := s127289
private theorem h79_80 : Sparse 127290 127291 := gap127289
private theorem h80_81 : Sparse 127291 127292 := s127291
private theorem h79_81 : Sparse 127290 127292 := sparse_join (b:=127291) h79_80 h80_81
private theorem h78_81 : Sparse 127289 127292 := sparse_join (b:=127290) h78_79 h79_81
private theorem h81_82 : Sparse 127292 127297 := gap127291
private theorem h82_83 : Sparse 127297 127298 := s127297
private theorem h83_84 : Sparse 127298 127301 := gap127297
private theorem h82_84 : Sparse 127297 127301 := sparse_join (b:=127298) h82_83 h83_84
private theorem h81_84 : Sparse 127292 127301 := sparse_join (b:=127297) h81_82 h82_84
private theorem h78_84 : Sparse 127289 127301 := sparse_join (b:=127292) h78_81 h81_84
private theorem h72_84 : Sparse 127261 127301 := sparse_join (b:=127289) h72_78 h78_84
private theorem h84_85 : Sparse 127301 127302 := s127301
private theorem h85_86 : Sparse 127302 127321 := gap127301
private theorem h86_87 : Sparse 127321 127322 := s127321
private theorem h85_87 : Sparse 127302 127322 := sparse_join (b:=127321) h85_86 h86_87
private theorem h84_87 : Sparse 127301 127322 := sparse_join (b:=127302) h84_85 h85_87
private theorem h87_88 : Sparse 127322 127331 := gap127321
private theorem h88_89 : Sparse 127331 127332 := s127331
private theorem h89_90 : Sparse 127332 127343 := gap127331
private theorem h88_90 : Sparse 127331 127343 := sparse_join (b:=127332) h88_89 h89_90
private theorem h87_90 : Sparse 127322 127343 := sparse_join (b:=127331) h87_88 h88_90
private theorem h84_90 : Sparse 127301 127343 := sparse_join (b:=127322) h84_87 h87_90
private theorem h90_91 : Sparse 127343 127344 := s127343
private theorem h91_92 : Sparse 127344 127363 := gap127343
private theorem h92_93 : Sparse 127363 127364 := s127363
private theorem h91_93 : Sparse 127344 127364 := sparse_join (b:=127363) h91_92 h92_93
private theorem h90_93 : Sparse 127343 127364 := sparse_join (b:=127344) h90_91 h91_93
private theorem h93_94 : Sparse 127364 127373 := gap127363
private theorem h94_95 : Sparse 127373 127374 := s127373
private theorem h95_96 : Sparse 127374 127399 := gap127373
private theorem h94_96 : Sparse 127373 127399 := sparse_join (b:=127374) h94_95 h95_96
private theorem h93_96 : Sparse 127364 127399 := sparse_join (b:=127373) h93_94 h94_96
private theorem h90_96 : Sparse 127343 127399 := sparse_join (b:=127364) h90_93 h93_96
private theorem h84_96 : Sparse 127301 127399 := sparse_join (b:=127343) h84_90 h90_96
private theorem h72_96 : Sparse 127261 127399 := sparse_join (b:=127301) h72_84 h84_96
private theorem h48_96 : Sparse 127123 127399 := sparse_join (b:=127261) h48_72 h72_96
private theorem h0_96 : Sparse 126751 127399 := sparse_join (b:=127123) h0_48 h48_96
public theorem rows : Sparse 126751 127399 := h0_96
end ButheNumeric.SparseGroup250
