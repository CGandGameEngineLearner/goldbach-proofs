module
public import SparseRows
import SparseBlock1095
import SparseBlock1096
import SparseBlock1097
namespace ButheNumeric.SparseGroup251
private theorem b127399_0_1 : SumOk 7849355 127399 2801 1 2801 1 := SparseBlock1095.p20
private theorem s127399 : Sparse 127399 127400 := certified_single (of_row_sum (s:=2801) (by decide) (by decide) b127399_0_1)
private theorem gap127399 : Sparse 127400 127403 := skip_interval (n:=3) (w:=0x80608) (by decide +kernel)
private theorem b127403_0_1 : SumOk 7849108 127403 2801 1 2801 1 := SparseBlock1095.p21
private theorem s127403 : Sparse 127403 127404 := certified_single (of_row_sum (s:=2801) (by decide) (by decide) b127403_0_1)
private theorem gap127403 : Sparse 127404 127423 := skip_interval (n:=19) (w:=0x80e04018085e0802808a204338085610018080a04) (by decide +kernel)
private theorem b127423_0_1 : SumOk 7847876 127423 2801 1 2801 1 := SparseBlock1095.p22
private theorem s127423 : Sparse 127423 127424 := certified_single (of_row_sum (s:=2801) (by decide) (by decide) b127423_0_1)
private theorem gap127423 : Sparse 127424 127447 := skip_interval (n:=23) (w:=0x80a04018083e100680806040280ac208048087a04278080640) (by decide +kernel)
private theorem b127447_0_1 : SumOk 7846398 127447 2801 1 2801 1 := SparseBlock1095.p23
private theorem s127447 : Sparse 127447 127448 := certified_single (of_row_sum (s:=2801) (by decide) (by decide) b127447_0_1)
private theorem gap127447 : Sparse 127448 127453 := skip_interval (n:=5) (w:=0x4748081208) (by decide +kernel)
private theorem b127453_0_1 : SumOk 7846029 127453 2801 1 2801 1 := SparseBlock1095.p24
private theorem s127453 : Sparse 127453 127454 := certified_single (of_row_sum (s:=2801) (by decide) (by decide) b127453_0_1)
private theorem gap127453 : Sparse 127454 127481 := skip_interval (n:=27) (w:=0x200602038103202018402602148103602028200e02018118a02058800602) (by decide +kernel)
private theorem b127481_0_1 : SumOk 7844306 127481 2800 1 2800 1 := SparseBlock1095.p25
private theorem s127481 : Sparse 127481 127482 := certified_single (of_row_sum (s:=2800) (by decide) (by decide) b127481_0_1)
private theorem gap127481 : Sparse 127482 127487 := skip_interval (n:=5) (w:=0x2048102202) (by decide +kernel)
private theorem b127487_0_1 : SumOk 7843937 127487 2800 1 384 6036 := SparseBlock1095.p26
private theorem b127487_1_2 : SumOk 7843937 127487 2800 385 2416 (-6035) := SparseBlock1096.p0
private theorem b127487_0_2 : SumOk 7843937 127487 2800 1 2800 1 := join (v:=7843937) (i:=127487) (s:=2800) (a:=1) (n:=384) (m:=2416) (z:=6036) (w:=(-6035)) b127487_0_1 b127487_1_2
private theorem s127487 : Sparse 127487 127488 := certified_single (of_row_sum (s:=2800) (by decide) (by decide) b127487_0_2)
private theorem gap127487 : Sparse 127488 127493 := skip_interval (n:=5) (w:=0x401809e2f9) (by decide +kernel)
private theorem b127493_0_1 : SumOk 7843567 127493 2800 1 2800 1 := SparseBlock1096.p1
private theorem s127493 : Sparse 127493 127494 := certified_single (of_row_sum (s:=2800) (by decide) (by decide) b127493_0_1)
private theorem gap127493 : Sparse 127494 127507 := skip_interval (n:=13) (w:=0x2028401202058107602018200a02) (by decide +kernel)
private theorem b127507_0_1 : SumOk 7842706 127507 2800 1 2800 1 := SparseBlock1096.p2
private theorem s127507 : Sparse 127507 127508 := certified_single (of_row_sum (s:=2800) (by decide) (by decide) b127507_0_1)
private theorem gap127507 : Sparse 127508 127529 := skip_interval (n:=21) (w:=0x8018083204058083620038081a04018083a08178080604) (by decide +kernel)
private theorem b127529_0_1 : SumOk 7841353 127529 2800 1 2800 1 := SparseBlock1096.p3
private theorem s127529 : Sparse 127529 127530 := certified_single (of_row_sum (s:=2800) (by decide) (by decide) b127529_0_1)
private theorem gap127529 : Sparse 127530 127541 := skip_interval (n:=11) (w:=0x1012022c8400a02018109202) (by decide +kernel)
private theorem b127541_0_1 : SumOk 7840615 127541 2800 1 2800 1 := SparseBlock1096.p4
private theorem s127541 : Sparse 127541 127542 := certified_single (of_row_sum (s:=2800) (by decide) (by decide) b127541_0_1)
private theorem gap127541 : Sparse 127542 127549 := skip_interval (n:=7) (w:=0x106202018201a02) (by decide +kernel)
private theorem b127549_0_1 : SumOk 7840124 127549 2800 1 2800 1 := SparseBlock1096.p5
private theorem s127549 : Sparse 127549 127550 := certified_single (of_row_sum (s:=2800) (by decide) (by decide) b127549_0_1)
private theorem gap127549 : Sparse 127550 127579 := skip_interval (n:=29) (w:=0x2388215e02608103a02018401602028100602038218e02048100a02729000602) (by decide +kernel)
private theorem b127579_0_1 : SumOk 7838280 127579 2799 1 2799 1 := SparseBlock1096.p6
private theorem s127579 : Sparse 127579 127580 := certified_single (of_row_sum (s:=2799) (by decide) (by decide) b127579_0_1)
private theorem gap127579 : Sparse 127580 127583 := skip_interval (n:=3) (w:=0x80604) (by decide +kernel)
private theorem b127583_0_1 : SumOk 7838034 127583 2799 1 2799 1 := SparseBlock1096.p7
private theorem s127583 : Sparse 127583 127584 := certified_single (of_row_sum (s:=2799) (by decide) (by decide) b127583_0_1)
private theorem gap127583 : Sparse 127584 127591 := skip_interval (n:=7) (w:=0x80e04018080a20) (by decide +kernel)
private theorem b127591_0_1 : SumOk 7837543 127591 2799 1 2799 1 := SparseBlock1096.p8
private theorem s127591 : Sparse 127591 127592 := certified_single (of_row_sum (s:=2799) (by decide) (by decide) b127591_0_1)
private theorem gap127591 : Sparse 127592 127597 := skip_interval (n:=5) (w:=0x4028081208) (by decide +kernel)
private theorem b127597_0_1 : SumOk 7837174 127597 2799 1 2799 1 := SparseBlock1096.p9
private theorem s127597 : Sparse 127597 127598 := certified_single (of_row_sum (s:=2799) (by decide) (by decide) b127597_0_1)
private theorem gap127597 : Sparse 127598 127601 := skip_interval (n:=3) (w:=0x400602) (by decide +kernel)
private theorem b127601_0_1 : SumOk 7836929 127601 2799 1 2799 1 := SparseBlock1096.p10
private theorem s127601 : Sparse 127601 127602 := certified_single (of_row_sum (s:=2799) (by decide) (by decide) b127601_0_1)
private theorem gap127601 : Sparse 127602 127607 := skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel)
private theorem b127607_0_1 : SumOk 7836560 127607 2799 1 2799 1 := SparseBlock1096.p11
private theorem s127607 : Sparse 127607 127608 := certified_single (of_row_sum (s:=2799) (by decide) (by decide) b127607_0_1)
private theorem gap127607 : Sparse 127608 127609 := skip_interval (n:=1) (w:=0x8) (by decide +kernel)
private theorem b127609_0_1 : SumOk 7836437 127609 2799 1 2799 1 := SparseBlock1096.p12
private theorem s127609 : Sparse 127609 127610 := certified_single (of_row_sum (s:=2799) (by decide) (by decide) b127609_0_1)
private theorem gap127609 : Sparse 127610 127637 := skip_interval (n:=27) (w:=0x100602058400e020d8102e023e820060206810220201a000a02128101202) (by decide +kernel)
private theorem b127637_0_1 : SumOk 7834718 127637 2799 1 2799 1 := SparseBlock1096.p13
private theorem s127637 : Sparse 127637 127638 := certified_single (of_row_sum (s:=2799) (by decide) (by decide) b127637_0_1)
private theorem gap127637 : Sparse 127638 127643 := skip_interval (n:=5) (w:=0x201820da02) (by decide +kernel)
private theorem b127643_0_1 : SumOk 7834350 127643 2798 1 2798 1 := SparseBlock1096.p14
private theorem s127643 : Sparse 127643 127644 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127643_0_1)
private theorem gap127643 : Sparse 127644 127649 := skip_interval (n:=5) (w:=0x20048080a04) (by decide +kernel)
private theorem b127649_0_1 : SumOk 7833982 127649 2798 1 2798 1 := SparseBlock1096.p15
private theorem s127649 : Sparse 127649 127650 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127649_0_1)
private theorem gap127649 : Sparse 127650 127657 := skip_interval (n:=7) (w:=0x200a0201810d602) (by decide +kernel)
private theorem b127657_0_1 : SumOk 7833491 127657 2798 1 2798 1 := SparseBlock1096.p16
private theorem s127657 : Sparse 127657 127658 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127657_0_1)
private theorem gap127657 : Sparse 127658 127663 := skip_interval (n:=5) (w:=0x2098100602) (by decide +kernel)
private theorem b127663_0_1 : SumOk 7833123 127663 2798 1 2798 1 := SparseBlock1096.p17
private theorem s127663 : Sparse 127663 127664 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127663_0_1)
private theorem gap127663 : Sparse 127664 127669 := skip_interval (n:=5) (w:=0x4158081210) (by decide +kernel)
private theorem b127669_0_1 : SumOk 7832755 127669 2798 1 2798 1 := SparseBlock1096.p18
private theorem s127669 : Sparse 127669 127670 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127669_0_1)
private theorem gap127669 : Sparse 127670 127679 := skip_interval (n:=9) (w:=0x2018103202038200602) (by decide +kernel)
private theorem b127679_0_1 : SumOk 7832141 127679 2798 1 2798 1 := SparseBlock1096.p19
private theorem s127679 : Sparse 127679 127680 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127679_0_1)
private theorem gap127679 : Sparse 127680 127681 := skip_interval (n:=1) (w:=0x40) (by decide +kernel)
private theorem b127681_0_1 : SumOk 7832018 127681 2798 1 2798 1 := SparseBlock1096.p20
private theorem s127681 : Sparse 127681 127682 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127681_0_1)
private theorem gap127681 : Sparse 127682 127691 := skip_interval (n:=9) (w:=0x2018200e02028103602) (by decide +kernel)
private theorem b127691_0_1 : SumOk 7831405 127691 2798 1 2798 1 := SparseBlock1096.p21
private theorem s127691 : Sparse 127691 127692 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127691_0_1)
private theorem gap127691 : Sparse 127692 127703 := skip_interval (n:=11) (w:=0x812040580a2a10018092a04) (by decide +kernel)
private theorem b127703_0_1 : SumOk 7830669 127703 2798 1 2798 1 := SparseBlock1096.p22
private theorem s127703 : Sparse 127703 127704 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127703_0_1)
private theorem gap127703 : Sparse 127704 127709 := skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel)
private theorem b127709_0_1 : SumOk 7830301 127709 2798 1 2798 1 := SparseBlock1096.p23
private theorem s127709 : Sparse 127709 127710 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127709_0_1)
private theorem gap127709 : Sparse 127710 127711 := skip_interval (n:=1) (w:=0x2) (by decide +kernel)
private theorem b127711_0_1 : SumOk 7830179 127711 2798 1 2798 1 := SparseBlock1096.p24
private theorem s127711 : Sparse 127711 127712 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127711_0_1)
private theorem gap127711 : Sparse 127712 127717 := skip_interval (n:=5) (w:=0x4028080620) (by decide +kernel)
private theorem b127717_0_1 : SumOk 7829811 127717 2798 1 2112 2014 := SparseBlock1096.p25
private theorem b127717_1_2 : SumOk 7829811 127717 2798 2113 686 (-2013) := SparseBlock1097.p0
private theorem b127717_0_2 : SumOk 7829811 127717 2798 1 2798 1 := join (v:=7829811) (i:=127717) (s:=2798) (a:=1) (n:=2112) (m:=686) (z:=2014) (w:=(-2013)) b127717_0_1 b127717_1_2
private theorem s127717 : Sparse 127717 127718 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127717_0_2)
private theorem gap127717 : Sparse 127718 127727 := skip_interval (n:=9) (w:=0x201812a202058201202) (by decide +kernel)
private theorem b127727_0_1 : SumOk 7829198 127727 2798 1 2798 1 := SparseBlock1097.p1
private theorem s127727 : Sparse 127727 127728 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127727_0_1)
private theorem gap127727 : Sparse 127728 127733 := skip_interval (n:=5) (w:=0x4018080e10) (by decide +kernel)
private theorem b127733_0_1 : SumOk 7828830 127733 2798 1 2798 1 := SparseBlock1097.p2
private theorem s127733 : Sparse 127733 127734 := certified_single (of_row_sum (s:=2798) (by decide) (by decide) b127733_0_1)
private theorem gap127733 : Sparse 127734 127739 := skip_interval (n:=5) (w:=0x2288200a02) (by decide +kernel)
private theorem b127739_0_1 : SumOk 7828462 127739 2797 1 2797 1 := SparseBlock1097.p3
private theorem s127739 : Sparse 127739 127740 := certified_single (of_row_sum (s:=2797) (by decide) (by decide) b127739_0_1)
private theorem gap127739 : Sparse 127740 127747 := skip_interval (n:=7) (w:=0x80b00018091604) (by decide +kernel)
private theorem b127747_0_1 : SumOk 7827972 127747 2797 1 2797 1 := SparseBlock1097.p4
private theorem s127747 : Sparse 127747 127748 := certified_single (of_row_sum (s:=2797) (by decide) (by decide) b127747_0_1)
private theorem gap127747 : Sparse 127748 127763 := skip_interval (n:=15) (w:=0x806107d8080e04048085608068080604) (by decide +kernel)
private theorem b127763_0_1 : SumOk 7826992 127763 2797 1 2797 1 := SparseBlock1097.p5
private theorem s127763 : Sparse 127763 127764 := certified_single (of_row_sum (s:=2797) (by decide) (by decide) b127763_0_1)
private theorem gap127763 : Sparse 127764 127781 := skip_interval (n:=17) (w:=0x4018081a200c8081204038088608018080a04) (by decide +kernel)
private theorem b127781_0_1 : SumOk 7825889 127781 2797 1 2797 1 := SparseBlock1097.p6
private theorem s127781 : Sparse 127781 127782 := certified_single (of_row_sum (s:=2797) (by decide) (by decide) b127781_0_1)
private theorem gap127781 : Sparse 127782 127807 := skip_interval (n:=25) (w:=0x2028100602718200e02018100a02178403602088101602018206a02) (by decide +kernel)
private theorem b127807_0_1 : SumOk 7824297 127807 2797 1 2797 1 := SparseBlock1097.p7
private theorem s127807 : Sparse 127807 127808 := certified_single (of_row_sum (s:=2797) (by decide) (by decide) b127807_0_1)
private theorem gap127807 : Sparse 127808 127817 := skip_interval (n:=9) (w:=0x8018080e040b8081240) (by decide +kernel)
private theorem b127817_0_1 : SumOk 7823685 127817 2797 1 2797 1 := SparseBlock1097.p8
private theorem s127817 : Sparse 127817 127818 := certified_single (of_row_sum (s:=2797) (by decide) (by decide) b127817_0_1)
private theorem gap127817 : Sparse 127818 127819 := skip_interval (n:=1) (w:=0x2) (by decide +kernel)
private theorem b127819_0_1 : SumOk 7823563 127819 2797 1 2797 1 := SparseBlock1097.p9
private theorem s127819 : Sparse 127819 127820 := certified_single (of_row_sum (s:=2797) (by decide) (by decide) b127819_0_1)
private theorem gap127819 : Sparse 127820 127837 := skip_interval (n:=17) (w:=0x4028080608058081a04048083210088080604) (by decide +kernel)
private theorem b127837_0_1 : SumOk 7822461 127837 2796 1 2796 1 := SparseBlock1097.p10
private theorem s127837 : Sparse 127837 127838 := certified_single (of_row_sum (s:=2796) (by decide) (by decide) b127837_0_1)
private theorem gap127837 : Sparse 127838 127843 := skip_interval (n:=5) (w:=0x2188800602) (by decide +kernel)
private theorem b127843_0_1 : SumOk 7822094 127843 2796 1 2796 1 := SparseBlock1097.p11
private theorem s127843 : Sparse 127843 127844 := certified_single (of_row_sum (s:=2796) (by decide) (by decide) b127843_0_1)
private theorem gap127843 : Sparse 127844 127849 := skip_interval (n:=5) (w:=0x8568083604) (by decide +kernel)
private theorem b127849_0_1 : SumOk 7821727 127849 2796 1 2796 1 := SparseBlock1097.p12
private theorem s127849 : Sparse 127849 127850 := certified_single (of_row_sum (s:=2796) (by decide) (by decide) b127849_0_1)
private theorem gap127849 : Sparse 127850 127859 := skip_interval (n:=9) (w:=0x2018400a02058100602) (by decide +kernel)
private theorem b127859_0_1 : SumOk 7821115 127859 2796 1 2796 1 := SparseBlock1097.p13
private theorem s127859 : Sparse 127859 127860 := certified_single (of_row_sum (s:=2796) (by decide) (by decide) b127859_0_1)
private theorem gap127859 : Sparse 127860 127867 := skip_interval (n:=7) (w:=0x80a08048083a04) (by decide +kernel)
private theorem b127867_0_1 : SumOk 7820626 127867 2796 1 2796 1 := SparseBlock1097.p14
private theorem s127867 : Sparse 127867 127868 := certified_single (of_row_sum (s:=2796) (by decide) (by decide) b127867_0_1)
private theorem gap127867 : Sparse 127868 127873 := skip_interval (n:=5) (w:=0x80238080604) (by decide +kernel)
private theorem b127873_0_1 : SumOk 7820259 127873 2796 1 2796 1 := SparseBlock1097.p15
private theorem s127873 : Sparse 127873 127874 := certified_single (of_row_sum (s:=2796) (by decide) (by decide) b127873_0_1)
private theorem gap127873 : Sparse 127874 127877 := skip_interval (n:=3) (w:=0x100602) (by decide +kernel)
private theorem b127877_0_1 : SumOk 7820014 127877 2796 1 2796 1 := SparseBlock1097.p16
private theorem s127877 : Sparse 127877 127878 := certified_single (of_row_sum (s:=2796) (by decide) (by decide) b127877_0_1)
private theorem gap127877 : Sparse 127878 127913 := skip_interval (n:=35) (w:=0x200602128101a02018802e0227810a202038200a02018102202098400602028100e02048205202) (by decide +kernel)
private theorem h0_1 : Sparse 127399 127400 := s127399
private theorem h1_2 : Sparse 127400 127403 := gap127399
private theorem h2_3 : Sparse 127403 127404 := s127403
private theorem h1_3 : Sparse 127400 127404 := sparse_join (b:=127403) h1_2 h2_3
private theorem h0_3 : Sparse 127399 127404 := sparse_join (b:=127400) h0_1 h1_3
private theorem h3_4 : Sparse 127404 127423 := gap127403
private theorem h4_5 : Sparse 127423 127424 := s127423
private theorem h5_6 : Sparse 127424 127447 := gap127423
private theorem h4_6 : Sparse 127423 127447 := sparse_join (b:=127424) h4_5 h5_6
private theorem h3_6 : Sparse 127404 127447 := sparse_join (b:=127423) h3_4 h4_6
private theorem h0_6 : Sparse 127399 127447 := sparse_join (b:=127404) h0_3 h3_6
private theorem h6_7 : Sparse 127447 127448 := s127447
private theorem h7_8 : Sparse 127448 127453 := gap127447
private theorem h8_9 : Sparse 127453 127454 := s127453
private theorem h7_9 : Sparse 127448 127454 := sparse_join (b:=127453) h7_8 h8_9
private theorem h6_9 : Sparse 127447 127454 := sparse_join (b:=127448) h6_7 h7_9
private theorem h9_10 : Sparse 127454 127481 := gap127453
private theorem h10_11 : Sparse 127481 127482 := s127481
private theorem h11_12 : Sparse 127482 127487 := gap127481
private theorem h10_12 : Sparse 127481 127487 := sparse_join (b:=127482) h10_11 h11_12
private theorem h9_12 : Sparse 127454 127487 := sparse_join (b:=127481) h9_10 h10_12
private theorem h6_12 : Sparse 127447 127487 := sparse_join (b:=127454) h6_9 h9_12
private theorem h0_12 : Sparse 127399 127487 := sparse_join (b:=127447) h0_6 h6_12
private theorem h12_13 : Sparse 127487 127488 := s127487
private theorem h13_14 : Sparse 127488 127493 := gap127487
private theorem h14_15 : Sparse 127493 127494 := s127493
private theorem h13_15 : Sparse 127488 127494 := sparse_join (b:=127493) h13_14 h14_15
private theorem h12_15 : Sparse 127487 127494 := sparse_join (b:=127488) h12_13 h13_15
private theorem h15_16 : Sparse 127494 127507 := gap127493
private theorem h16_17 : Sparse 127507 127508 := s127507
private theorem h17_18 : Sparse 127508 127529 := gap127507
private theorem h16_18 : Sparse 127507 127529 := sparse_join (b:=127508) h16_17 h17_18
private theorem h15_18 : Sparse 127494 127529 := sparse_join (b:=127507) h15_16 h16_18
private theorem h12_18 : Sparse 127487 127529 := sparse_join (b:=127494) h12_15 h15_18
private theorem h18_19 : Sparse 127529 127530 := s127529
private theorem h19_20 : Sparse 127530 127541 := gap127529
private theorem h20_21 : Sparse 127541 127542 := s127541
private theorem h19_21 : Sparse 127530 127542 := sparse_join (b:=127541) h19_20 h20_21
private theorem h18_21 : Sparse 127529 127542 := sparse_join (b:=127530) h18_19 h19_21
private theorem h21_22 : Sparse 127542 127549 := gap127541
private theorem h22_23 : Sparse 127549 127550 := s127549
private theorem h23_24 : Sparse 127550 127579 := gap127549
private theorem h22_24 : Sparse 127549 127579 := sparse_join (b:=127550) h22_23 h23_24
private theorem h21_24 : Sparse 127542 127579 := sparse_join (b:=127549) h21_22 h22_24
private theorem h18_24 : Sparse 127529 127579 := sparse_join (b:=127542) h18_21 h21_24
private theorem h12_24 : Sparse 127487 127579 := sparse_join (b:=127529) h12_18 h18_24
private theorem h0_24 : Sparse 127399 127579 := sparse_join (b:=127487) h0_12 h12_24
private theorem h24_25 : Sparse 127579 127580 := s127579
private theorem h25_26 : Sparse 127580 127583 := gap127579
private theorem h26_27 : Sparse 127583 127584 := s127583
private theorem h25_27 : Sparse 127580 127584 := sparse_join (b:=127583) h25_26 h26_27
private theorem h24_27 : Sparse 127579 127584 := sparse_join (b:=127580) h24_25 h25_27
private theorem h27_28 : Sparse 127584 127591 := gap127583
private theorem h28_29 : Sparse 127591 127592 := s127591
private theorem h29_30 : Sparse 127592 127597 := gap127591
private theorem h28_30 : Sparse 127591 127597 := sparse_join (b:=127592) h28_29 h29_30
private theorem h27_30 : Sparse 127584 127597 := sparse_join (b:=127591) h27_28 h28_30
private theorem h24_30 : Sparse 127579 127597 := sparse_join (b:=127584) h24_27 h27_30
private theorem h30_31 : Sparse 127597 127598 := s127597
private theorem h31_32 : Sparse 127598 127601 := gap127597
private theorem h32_33 : Sparse 127601 127602 := s127601
private theorem h31_33 : Sparse 127598 127602 := sparse_join (b:=127601) h31_32 h32_33
private theorem h30_33 : Sparse 127597 127602 := sparse_join (b:=127598) h30_31 h31_33
private theorem h33_34 : Sparse 127602 127607 := gap127601
private theorem h34_35 : Sparse 127607 127608 := s127607
private theorem h35_36 : Sparse 127608 127609 := gap127607
private theorem h34_36 : Sparse 127607 127609 := sparse_join (b:=127608) h34_35 h35_36
private theorem h33_36 : Sparse 127602 127609 := sparse_join (b:=127607) h33_34 h34_36
private theorem h30_36 : Sparse 127597 127609 := sparse_join (b:=127602) h30_33 h33_36
private theorem h24_36 : Sparse 127579 127609 := sparse_join (b:=127597) h24_30 h30_36
private theorem h36_37 : Sparse 127609 127610 := s127609
private theorem h37_38 : Sparse 127610 127637 := gap127609
private theorem h38_39 : Sparse 127637 127638 := s127637
private theorem h37_39 : Sparse 127610 127638 := sparse_join (b:=127637) h37_38 h38_39
private theorem h36_39 : Sparse 127609 127638 := sparse_join (b:=127610) h36_37 h37_39
private theorem h39_40 : Sparse 127638 127643 := gap127637
private theorem h40_41 : Sparse 127643 127644 := s127643
private theorem h41_42 : Sparse 127644 127649 := gap127643
private theorem h40_42 : Sparse 127643 127649 := sparse_join (b:=127644) h40_41 h41_42
private theorem h39_42 : Sparse 127638 127649 := sparse_join (b:=127643) h39_40 h40_42
private theorem h36_42 : Sparse 127609 127649 := sparse_join (b:=127638) h36_39 h39_42
private theorem h42_43 : Sparse 127649 127650 := s127649
private theorem h43_44 : Sparse 127650 127657 := gap127649
private theorem h44_45 : Sparse 127657 127658 := s127657
private theorem h43_45 : Sparse 127650 127658 := sparse_join (b:=127657) h43_44 h44_45
private theorem h42_45 : Sparse 127649 127658 := sparse_join (b:=127650) h42_43 h43_45
private theorem h45_46 : Sparse 127658 127663 := gap127657
private theorem h46_47 : Sparse 127663 127664 := s127663
private theorem h47_48 : Sparse 127664 127669 := gap127663
private theorem h46_48 : Sparse 127663 127669 := sparse_join (b:=127664) h46_47 h47_48
private theorem h45_48 : Sparse 127658 127669 := sparse_join (b:=127663) h45_46 h46_48
private theorem h42_48 : Sparse 127649 127669 := sparse_join (b:=127658) h42_45 h45_48
private theorem h36_48 : Sparse 127609 127669 := sparse_join (b:=127649) h36_42 h42_48
private theorem h24_48 : Sparse 127579 127669 := sparse_join (b:=127609) h24_36 h36_48
private theorem h0_48 : Sparse 127399 127669 := sparse_join (b:=127579) h0_24 h24_48
private theorem h48_49 : Sparse 127669 127670 := s127669
private theorem h49_50 : Sparse 127670 127679 := gap127669
private theorem h50_51 : Sparse 127679 127680 := s127679
private theorem h49_51 : Sparse 127670 127680 := sparse_join (b:=127679) h49_50 h50_51
private theorem h48_51 : Sparse 127669 127680 := sparse_join (b:=127670) h48_49 h49_51
private theorem h51_52 : Sparse 127680 127681 := gap127679
private theorem h52_53 : Sparse 127681 127682 := s127681
private theorem h53_54 : Sparse 127682 127691 := gap127681
private theorem h52_54 : Sparse 127681 127691 := sparse_join (b:=127682) h52_53 h53_54
private theorem h51_54 : Sparse 127680 127691 := sparse_join (b:=127681) h51_52 h52_54
private theorem h48_54 : Sparse 127669 127691 := sparse_join (b:=127680) h48_51 h51_54
private theorem h54_55 : Sparse 127691 127692 := s127691
private theorem h55_56 : Sparse 127692 127703 := gap127691
private theorem h56_57 : Sparse 127703 127704 := s127703
private theorem h55_57 : Sparse 127692 127704 := sparse_join (b:=127703) h55_56 h56_57
private theorem h54_57 : Sparse 127691 127704 := sparse_join (b:=127692) h54_55 h55_57
private theorem h57_58 : Sparse 127704 127709 := gap127703
private theorem h58_59 : Sparse 127709 127710 := s127709
private theorem h59_60 : Sparse 127710 127711 := gap127709
private theorem h58_60 : Sparse 127709 127711 := sparse_join (b:=127710) h58_59 h59_60
private theorem h57_60 : Sparse 127704 127711 := sparse_join (b:=127709) h57_58 h58_60
private theorem h54_60 : Sparse 127691 127711 := sparse_join (b:=127704) h54_57 h57_60
private theorem h48_60 : Sparse 127669 127711 := sparse_join (b:=127691) h48_54 h54_60
private theorem h60_61 : Sparse 127711 127712 := s127711
private theorem h61_62 : Sparse 127712 127717 := gap127711
private theorem h62_63 : Sparse 127717 127718 := s127717
private theorem h61_63 : Sparse 127712 127718 := sparse_join (b:=127717) h61_62 h62_63
private theorem h60_63 : Sparse 127711 127718 := sparse_join (b:=127712) h60_61 h61_63
private theorem h63_64 : Sparse 127718 127727 := gap127717
private theorem h64_65 : Sparse 127727 127728 := s127727
private theorem h65_66 : Sparse 127728 127733 := gap127727
private theorem h64_66 : Sparse 127727 127733 := sparse_join (b:=127728) h64_65 h65_66
private theorem h63_66 : Sparse 127718 127733 := sparse_join (b:=127727) h63_64 h64_66
private theorem h60_66 : Sparse 127711 127733 := sparse_join (b:=127718) h60_63 h63_66
private theorem h66_67 : Sparse 127733 127734 := s127733
private theorem h67_68 : Sparse 127734 127739 := gap127733
private theorem h68_69 : Sparse 127739 127740 := s127739
private theorem h67_69 : Sparse 127734 127740 := sparse_join (b:=127739) h67_68 h68_69
private theorem h66_69 : Sparse 127733 127740 := sparse_join (b:=127734) h66_67 h67_69
private theorem h69_70 : Sparse 127740 127747 := gap127739
private theorem h70_71 : Sparse 127747 127748 := s127747
private theorem h71_72 : Sparse 127748 127763 := gap127747
private theorem h70_72 : Sparse 127747 127763 := sparse_join (b:=127748) h70_71 h71_72
private theorem h69_72 : Sparse 127740 127763 := sparse_join (b:=127747) h69_70 h70_72
private theorem h66_72 : Sparse 127733 127763 := sparse_join (b:=127740) h66_69 h69_72
private theorem h60_72 : Sparse 127711 127763 := sparse_join (b:=127733) h60_66 h66_72
private theorem h48_72 : Sparse 127669 127763 := sparse_join (b:=127711) h48_60 h60_72
private theorem h72_73 : Sparse 127763 127764 := s127763
private theorem h73_74 : Sparse 127764 127781 := gap127763
private theorem h74_75 : Sparse 127781 127782 := s127781
private theorem h73_75 : Sparse 127764 127782 := sparse_join (b:=127781) h73_74 h74_75
private theorem h72_75 : Sparse 127763 127782 := sparse_join (b:=127764) h72_73 h73_75
private theorem h75_76 : Sparse 127782 127807 := gap127781
private theorem h76_77 : Sparse 127807 127808 := s127807
private theorem h77_78 : Sparse 127808 127817 := gap127807
private theorem h76_78 : Sparse 127807 127817 := sparse_join (b:=127808) h76_77 h77_78
private theorem h75_78 : Sparse 127782 127817 := sparse_join (b:=127807) h75_76 h76_78
private theorem h72_78 : Sparse 127763 127817 := sparse_join (b:=127782) h72_75 h75_78
private theorem h78_79 : Sparse 127817 127818 := s127817
private theorem h79_80 : Sparse 127818 127819 := gap127817
private theorem h80_81 : Sparse 127819 127820 := s127819
private theorem h79_81 : Sparse 127818 127820 := sparse_join (b:=127819) h79_80 h80_81
private theorem h78_81 : Sparse 127817 127820 := sparse_join (b:=127818) h78_79 h79_81
private theorem h81_82 : Sparse 127820 127837 := gap127819
private theorem h82_83 : Sparse 127837 127838 := s127837
private theorem h83_84 : Sparse 127838 127843 := gap127837
private theorem h82_84 : Sparse 127837 127843 := sparse_join (b:=127838) h82_83 h83_84
private theorem h81_84 : Sparse 127820 127843 := sparse_join (b:=127837) h81_82 h82_84
private theorem h78_84 : Sparse 127817 127843 := sparse_join (b:=127820) h78_81 h81_84
private theorem h72_84 : Sparse 127763 127843 := sparse_join (b:=127817) h72_78 h78_84
private theorem h84_85 : Sparse 127843 127844 := s127843
private theorem h85_86 : Sparse 127844 127849 := gap127843
private theorem h86_87 : Sparse 127849 127850 := s127849
private theorem h85_87 : Sparse 127844 127850 := sparse_join (b:=127849) h85_86 h86_87
private theorem h84_87 : Sparse 127843 127850 := sparse_join (b:=127844) h84_85 h85_87
private theorem h87_88 : Sparse 127850 127859 := gap127849
private theorem h88_89 : Sparse 127859 127860 := s127859
private theorem h89_90 : Sparse 127860 127867 := gap127859
private theorem h88_90 : Sparse 127859 127867 := sparse_join (b:=127860) h88_89 h89_90
private theorem h87_90 : Sparse 127850 127867 := sparse_join (b:=127859) h87_88 h88_90
private theorem h84_90 : Sparse 127843 127867 := sparse_join (b:=127850) h84_87 h87_90
private theorem h90_91 : Sparse 127867 127868 := s127867
private theorem h91_92 : Sparse 127868 127873 := gap127867
private theorem h92_93 : Sparse 127873 127874 := s127873
private theorem h91_93 : Sparse 127868 127874 := sparse_join (b:=127873) h91_92 h92_93
private theorem h90_93 : Sparse 127867 127874 := sparse_join (b:=127868) h90_91 h91_93
private theorem h93_94 : Sparse 127874 127877 := gap127873
private theorem h94_95 : Sparse 127877 127878 := s127877
private theorem h95_96 : Sparse 127878 127913 := gap127877
private theorem h94_96 : Sparse 127877 127913 := sparse_join (b:=127878) h94_95 h95_96
private theorem h93_96 : Sparse 127874 127913 := sparse_join (b:=127877) h93_94 h94_96
private theorem h90_96 : Sparse 127867 127913 := sparse_join (b:=127874) h90_93 h93_96
private theorem h84_96 : Sparse 127843 127913 := sparse_join (b:=127867) h84_90 h90_96
private theorem h72_96 : Sparse 127763 127913 := sparse_join (b:=127843) h72_84 h84_96
private theorem h48_96 : Sparse 127669 127913 := sparse_join (b:=127763) h48_72 h72_96
private theorem h0_96 : Sparse 127399 127913 := sparse_join (b:=127669) h0_48 h48_96
public theorem rows : Sparse 127399 127913 := h0_96
end ButheNumeric.SparseGroup251
