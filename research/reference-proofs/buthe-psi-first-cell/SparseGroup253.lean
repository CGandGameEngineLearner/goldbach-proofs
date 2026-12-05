module
public import SparseRows
import SparseBlock1099
import SparseBlock1100
import SparseBlock1101
namespace ButheNumeric.SparseGroup253
private theorem b128473_0_1 : SumOk 7783736 128473 2789 1 2789 1 := SparseBlock1099.p14
private theorem s128473 : Sparse 128473 128474 := certified_single (of_row_sum (s:=2789) (by decide) (by decide) b128473_0_1)
private theorem gap128473 : Sparse 128474 128477 := skip_interval (n:=3) (w:=0x101202) (by decide +kernel)
private theorem b128477_0_1 : SumOk 7783494 128477 2789 1 2789 1 := SparseBlock1099.p15
private theorem s128477 : Sparse 128477 128478 := certified_single (of_row_sum (s:=2789) (by decide) (by decide) b128477_0_1)
private theorem gap128477 : Sparse 128478 128483 := skip_interval (n:=5) (w:=0x2018801a02) (by decide +kernel)
private theorem b128483_0_1 : SumOk 7783130 128483 2789 1 2789 1 := SparseBlock1099.p16
private theorem s128483 : Sparse 128483 128484 := certified_single (of_row_sum (s:=2789) (by decide) (by decide) b128483_0_1)
private theorem gap128483 : Sparse 128484 128489 := skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel)
private theorem b128489_0_1 : SumOk 7782767 128489 2789 1 2789 1 := SparseBlock1099.p17
private theorem s128489 : Sparse 128489 128490 := certified_single (of_row_sum (s:=2789) (by decide) (by decide) b128489_0_1)
private theorem gap128489 : Sparse 128490 128509 := skip_interval (n:=19) (w:=0x10d6020182022020b8100602098400a020d8101602) (by decide +kernel)
private theorem b128509_0_1 : SumOk 7781556 128509 2789 1 2789 1 := SparseBlock1099.p18
private theorem s128509 : Sparse 128509 128510 := certified_single (of_row_sum (s:=2789) (by decide) (by decide) b128509_0_1)
private theorem gap128509 : Sparse 128510 128519 := skip_interval (n:=9) (w:=0x2018100a0203bec1202) (by decide +kernel)
private theorem b128519_0_1 : SumOk 7780950 128519 2789 1 2789 1 := SparseBlock1099.p19
private theorem s128519 : Sparse 128519 128520 := certified_single (of_row_sum (s:=2789) (by decide) (by decide) b128519_0_1)
private theorem gap128519 : Sparse 128520 128521 := skip_interval (n:=1) (w:=0x8) (by decide +kernel)
private theorem b128521_0_1 : SumOk 7780829 128521 2789 1 2789 1 := SparseBlock1099.p20
private theorem s128521 : Sparse 128521 128522 := certified_single (of_row_sum (s:=2789) (by decide) (by decide) b128521_0_1)
private theorem gap128521 : Sparse 128522 128549 := skip_interval (n:=27) (w:=0x11e602028817e02018115a02088200602278101a020484062020c8100602) (by decide +kernel)
private theorem b128549_0_1 : SumOk 7779134 128549 2789 1 2789 1 := SparseBlock1099.p21
private theorem s128549 : Sparse 128549 128550 := certified_single (of_row_sum (s:=2789) (by decide) (by decide) b128549_0_1)
private theorem gap128549 : Sparse 128550 128551 := skip_interval (n:=1) (w:=0x2) (by decide +kernel)
private theorem b128551_0_1 : SumOk 7779013 128551 2789 1 2789 1 := SparseBlock1099.p22
private theorem s128551 : Sparse 128551 128552 := certified_single (of_row_sum (s:=2789) (by decide) (by decide) b128551_0_1)
private theorem gap128551 : Sparse 128552 128563 := skip_interval (n:=11) (w:=0x87610018081604028080608) (by decide +kernel)
private theorem b128563_0_1 : SumOk 7778287 128563 2788 1 2788 1 := SparseBlock1099.p23
private theorem s128563 : Sparse 128563 128564 := certified_single (of_row_sum (s:=2788) (by decide) (by decide) b128563_0_1)
private theorem gap128563 : Sparse 128564 128591 := skip_interval (n:=27) (w:=0x806044a8080a08048088e040580806400c8082604018080e08298081204) (by decide +kernel)
private theorem b128591_0_1 : SumOk 7776594 128591 2788 1 2788 1 := SparseBlock1099.p24
private theorem s128591 : Sparse 128591 128592 := certified_single (of_row_sum (s:=2788) (by decide) (by decide) b128591_0_1)
private theorem gap128591 : Sparse 128592 128599 := skip_interval (n:=7) (w:=0x80e04018082e10) (by decide +kernel)
private theorem b128599_0_1 : SumOk 7776110 128599 2788 1 2788 1 := SparseBlock1099.p25
private theorem s128599 : Sparse 128599 128600 := certified_single (of_row_sum (s:=2788) (by decide) (by decide) b128599_0_1)
private theorem gap128599 : Sparse 128600 128603 := skip_interval (n:=3) (w:=0x83608) (by decide +kernel)
private theorem b128603_0_1 : SumOk 7775868 128603 2788 1 1536 7903 := SparseBlock1099.p26
private theorem b128603_1_2 : SumOk 7775868 128603 2788 1537 1252 (-7902) := SparseBlock1100.p0
private theorem b128603_0_2 : SumOk 7775868 128603 2788 1 2788 1 := join (v:=7775868) (i:=128603) (s:=2788) (a:=1) (n:=1536) (m:=1252) (z:=7903) (w:=(-7902)) b128603_0_1 b128603_1_2
private theorem s128603 : Sparse 128603 128604 := certified_single (of_row_sum (s:=2788) (by decide) (by decide) b128603_0_2)
private theorem gap128603 : Sparse 128604 128621 := skip_interval (n:=17) (w:=0x4048085208028080604038095220018080a04) (by decide +kernel)
private theorem b128621_0_1 : SumOk 7774780 128621 2788 1 2788 1 := SparseBlock1100.p1
private theorem s128621 : Sparse 128621 128622 := certified_single (of_row_sum (s:=2788) (by decide) (by decide) b128621_0_1)
private theorem gap128621 : Sparse 128622 128629 := skip_interval (n:=7) (w:=0x124a0201840f202) (by decide +kernel)
private theorem b128629_0_1 : SumOk 7774296 128629 2788 1 2788 1 := SparseBlock1100.p2
private theorem s128629 : Sparse 128629 128630 := certified_single (of_row_sum (s:=2788) (by decide) (by decide) b128629_0_1)
private theorem gap128629 : Sparse 128630 128657 := skip_interval (n:=27) (w:=0x40360203810fe0201820ce0202810060262a000e02048100a02998200602) (by decide +kernel)
private theorem b128657_0_1 : SumOk 7772604 128657 2787 1 2787 1 := SparseBlock1100.p3
private theorem s128657 : Sparse 128657 128658 := certified_single (of_row_sum (s:=2787) (by decide) (by decide) b128657_0_1)
private theorem gap128657 : Sparse 128658 128659 := skip_interval (n:=1) (w:=0x2) (by decide +kernel)
private theorem b128659_0_1 : SumOk 7772483 128659 2787 1 2787 1 := SparseBlock1100.p4
private theorem s128659 : Sparse 128659 128660 := certified_single (of_row_sum (s:=2787) (by decide) (by decide) b128659_0_1)
private theorem gap128659 : Sparse 128660 128663 := skip_interval (n:=3) (w:=0x80604) (by decide +kernel)
private theorem b128663_0_1 : SumOk 7772242 128663 2787 1 2787 1 := SparseBlock1100.p5
private theorem s128663 : Sparse 128663 128664 := certified_single (of_row_sum (s:=2787) (by decide) (by decide) b128663_0_1)
private theorem gap128663 : Sparse 128664 128669 := skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel)
private theorem b128669_0_1 : SumOk 7771879 128669 2787 1 2787 1 := SparseBlock1100.p6
private theorem s128669 : Sparse 128669 128670 := certified_single (of_row_sum (s:=2787) (by decide) (by decide) b128669_0_1)
private theorem gap128669 : Sparse 128670 128677 := skip_interval (n:=7) (w:=0x10320204881be02) (by decide +kernel)
private theorem b128677_0_1 : SumOk 7771396 128677 2787 1 2787 1 := SparseBlock1100.p7
private theorem s128677 : Sparse 128677 128678 := certified_single (of_row_sum (s:=2787) (by decide) (by decide) b128677_0_1)
private theorem gap128677 : Sparse 128678 128683 := skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel)
private theorem b128683_0_1 : SumOk 7771034 128683 2787 1 2787 1 := SparseBlock1100.p8
private theorem s128683 : Sparse 128683 128684 := certified_single (of_row_sum (s:=2787) (by decide) (by decide) b128683_0_1)
private theorem gap128683 : Sparse 128684 128693 := skip_interval (n:=9) (w:=0x4048081610068080604) (by decide +kernel)
private theorem b128693_0_1 : SumOk 7770430 128693 2787 1 2787 1 := SparseBlock1100.p9
private theorem s128693 : Sparse 128693 128694 := certified_single (of_row_sum (s:=2787) (by decide) (by decide) b128693_0_1)
private theorem gap128693 : Sparse 128694 128717 := skip_interval (n:=23) (w:=0x100602068201602288102202029000602598105202018200a02) (by decide +kernel)
private theorem b128717_0_1 : SumOk 7768981 128717 2787 1 2787 1 := SparseBlock1100.p10
private theorem s128717 : Sparse 128717 128718 := certified_single (of_row_sum (s:=2787) (by decide) (by decide) b128717_0_1)
private theorem gap128717 : Sparse 128718 128747 := skip_interval (n:=29) (w:=0x2048203e02088100602038800a02018102e023682012020c810620201840c202) (by decide +kernel)
private theorem b128747_0_1 : SumOk 7767171 128747 2786 1 2786 1 := SparseBlock1100.p11
private theorem s128747 : Sparse 128747 128748 := certified_single (of_row_sum (s:=2786) (by decide) (by decide) b128747_0_1)
private theorem gap128747 : Sparse 128748 128749 := skip_interval (n:=1) (w:=0x4) (by decide +kernel)
private theorem b128749_0_1 : SumOk 7767050 128749 2786 1 2786 1 := SparseBlock1100.p12
private theorem s128749 : Sparse 128749 128750 := certified_single (of_row_sum (s:=2786) (by decide) (by decide) b128749_0_1)
private theorem gap128749 : Sparse 128750 128761 := skip_interval (n:=11) (w:=0x229602018100a02638400602) (by decide +kernel)
private theorem b128761_0_1 : SumOk 7766326 128761 2786 1 2786 1 := SparseBlock1100.p13
private theorem s128761 : Sparse 128761 128762 := certified_single (of_row_sum (s:=2786) (by decide) (by decide) b128761_0_1)
private theorem gap128761 : Sparse 128762 128767 := skip_interval (n:=5) (w:=0x2028103602) (by decide +kernel)
private theorem b128767_0_1 : SumOk 7765964 128767 2786 1 2786 1 := SparseBlock1100.p14
private theorem s128767 : Sparse 128767 128768 := certified_single (of_row_sum (s:=2786) (by decide) (by decide) b128767_0_1)
private theorem gap128767 : Sparse 128768 128813 := skip_interval (n:=45) (w:=0x40180822080380806044b8082620048084a04028080608068083a04018080a102c80812040380816080180906041e8080700) (by decide +kernel)
private theorem b128813_0_1 : SumOk 7763191 128813 2786 1 2786 1 := SparseBlock1100.p15
private theorem s128813 : Sparse 128813 128814 := certified_single (of_row_sum (s:=2786) (by decide) (by decide) b128813_0_1)
private theorem gap128813 : Sparse 128814 128819 := skip_interval (n:=5) (w:=0x20d8400a02) (by decide +kernel)
private theorem b128819_0_1 : SumOk 7762830 128819 2786 1 2786 1 := SparseBlock1100.p16
private theorem s128819 : Sparse 128819 128820 := certified_single (of_row_sum (s:=2786) (by decide) (by decide) b128819_0_1)
private theorem gap128819 : Sparse 128820 128831 := skip_interval (n:=11) (w:=0x80604178083208018086204) (by decide +kernel)
private theorem b128831_0_1 : SumOk 7762106 128831 2786 1 2786 1 := SparseBlock1100.p17
private theorem s128831 : Sparse 128831 128832 := certified_single (of_row_sum (s:=2786) (by decide) (by decide) b128831_0_1)
private theorem gap128831 : Sparse 128832 128833 := skip_interval (n:=1) (w:=0x40) (by decide +kernel)
private theorem b128833_0_1 : SumOk 7761986 128833 2786 1 2786 1 := SparseBlock1100.p18
private theorem s128833 : Sparse 128833 128834 := certified_single (of_row_sum (s:=2786) (by decide) (by decide) b128833_0_1)
private theorem gap128833 : Sparse 128834 128837 := skip_interval (n:=3) (w:=0x101202) (by decide +kernel)
private theorem b128837_0_1 : SumOk 7761745 128837 2785 1 2785 1 := SparseBlock1100.p19
private theorem s128837 : Sparse 128837 128838 := certified_single (of_row_sum (s:=2785) (by decide) (by decide) b128837_0_1)
private theorem gap128837 : Sparse 128838 128857 := skip_interval (n:=19) (w:=0x200a02048121a02038400602028101602018202602) (by decide +kernel)
private theorem b128857_0_1 : SumOk 7760540 128857 2785 1 2785 1 := SparseBlock1100.p20
private theorem s128857 : Sparse 128857 128858 := certified_single (of_row_sum (s:=2785) (by decide) (by decide) b128857_0_1)
private theorem gap128857 : Sparse 128858 128861 := skip_interval (n:=3) (w:=0x100602) (by decide +kernel)
private theorem b128861_0_1 : SumOk 7760299 128861 2785 1 2785 1 := SparseBlock1100.p21
private theorem s128861 : Sparse 128861 128862 := certified_single (of_row_sum (s:=2785) (by decide) (by decide) b128861_0_1)
private theorem gap128861 : Sparse 128862 128873 := skip_interval (n:=11) (w:=0x20a202068103e02018800e02) (by decide +kernel)
private theorem b128873_0_1 : SumOk 7759577 128873 2785 1 2785 1 := SparseBlock1100.p22
private theorem s128873 : Sparse 128873 128874 := certified_single (of_row_sum (s:=2785) (by decide) (by decide) b128873_0_1)
private theorem gap128873 : Sparse 128874 128879 := skip_interval (n:=5) (w:=0x201810fa02) (by decide +kernel)
private theorem b128879_0_1 : SumOk 7759216 128879 2785 1 2785 1 := SparseBlock1100.p23
private theorem s128879 : Sparse 128879 128880 := certified_single (of_row_sum (s:=2785) (by decide) (by decide) b128879_0_1)
private theorem gap128879 : Sparse 128880 128881 := skip_interval (n:=1) (w:=0x10) (by decide +kernel)
private theorem b128881_0_1 : SumOk 7759095 128881 2785 1 2785 1 := SparseBlock1100.p24
private theorem s128881 : Sparse 128881 128882 := certified_single (of_row_sum (s:=2785) (by decide) (by decide) b128881_0_1)
private theorem gap128881 : Sparse 128882 128903 := skip_interval (n:=21) (w:=0x201810a6024ea0006021e8100e02048201602028100602) (by decide +kernel)
private theorem b128903_0_1 : SumOk 7757771 128903 2785 1 2785 1 := SparseBlock1100.p25
private theorem s128903 : Sparse 128903 128904 := certified_single (of_row_sum (s:=2785) (by decide) (by decide) b128903_0_1)
private theorem gap128903 : Sparse 128904 128923 := skip_interval (n:=19) (w:=0x81a08018091204028080610088081604048080a08) (by decide +kernel)
private theorem b128923_0_1 : SumOk 7756567 128923 2785 1 384 6080 := SparseBlock1100.p26
private theorem b128923_1_2 : SumOk 7756567 128923 2785 385 2401 (-6079) := SparseBlock1101.p0
private theorem b128923_0_2 : SumOk 7756567 128923 2785 1 2785 1 := join (v:=7756567) (i:=128923) (s:=2785) (a:=1) (n:=384) (m:=2401) (z:=6080) (w:=(-6079)) b128923_0_1 b128923_1_2
private theorem s128923 : Sparse 128923 128924 := certified_single (of_row_sum (s:=2785) (by decide) (by decide) b128923_0_2)
private theorem gap128923 : Sparse 128924 128939 := skip_interval (n:=15) (w:=0x80608028080e04018083e20728083604) (by decide +kernel)
private theorem b128939_0_1 : SumOk 7755605 128939 2784 1 2784 1 := SparseBlock1101.p1
private theorem s128939 : Sparse 128939 128940 := certified_single (of_row_sum (s:=2784) (by decide) (by decide) b128939_0_1)
private theorem gap128939 : Sparse 128940 128941 := skip_interval (n:=1) (w:=0x4) (by decide +kernel)
private theorem b128941_0_1 : SumOk 7755485 128941 2784 1 2784 1 := SparseBlock1101.p2
private theorem s128941 : Sparse 128941 128942 := certified_single (of_row_sum (s:=2784) (by decide) (by decide) b128941_0_1)
private theorem gap128941 : Sparse 128942 128951 := skip_interval (n:=9) (w:=0x2018100e02028401202) (by decide +kernel)
private theorem b128951_0_1 : SumOk 7754883 128951 2784 1 2784 1 := SparseBlock1101.p3
private theorem s128951 : Sparse 128951 128952 := certified_single (of_row_sum (s:=2784) (by decide) (by decide) b128951_0_1)
private theorem gap128951 : Sparse 128952 128959 := skip_interval (n:=7) (w:=0x85604018081608) (by decide +kernel)
private theorem b128959_0_1 : SumOk 7754402 128959 2784 1 2784 1 := SparseBlock1101.p4
private theorem s128959 : Sparse 128959 128960 := certified_single (of_row_sum (s:=2784) (by decide) (by decide) b128959_0_1)
private theorem gap128959 : Sparse 128960 128969 := skip_interval (n:=9) (w:=0x8018080a040e8081240) (by decide +kernel)
private theorem b128969_0_1 : SumOk 7753801 128969 2784 1 2784 1 := SparseBlock1101.p5
private theorem s128969 : Sparse 128969 128970 := certified_single (of_row_sum (s:=2784) (by decide) (by decide) b128969_0_1)
private theorem gap128969 : Sparse 128970 128971 := skip_interval (n:=1) (w:=0x2) (by decide +kernel)
private theorem b128971_0_1 : SumOk 7753681 128971 2784 1 2784 1 := SparseBlock1101.p6
private theorem s128971 : Sparse 128971 128972 := certified_single (of_row_sum (s:=2784) (by decide) (by decide) b128971_0_1)
private theorem gap128971 : Sparse 128972 128981 := skip_interval (n:=9) (w:=0x40d808ca100c8080604) (by decide +kernel)
private theorem b128981_0_1 : SumOk 7753079 128981 2784 1 2784 1 := SparseBlock1101.p7
private theorem s128981 : Sparse 128981 128982 := certified_single (of_row_sum (s:=2784) (by decide) (by decide) b128981_0_1)
private theorem gap128981 : Sparse 128982 128983 := skip_interval (n:=1) (w:=0x2) (by decide +kernel)
private theorem b128983_0_1 : SumOk 7752959 128983 2784 1 2784 1 := SparseBlock1101.p8
private theorem s128983 : Sparse 128983 128984 := certified_single (of_row_sum (s:=2784) (by decide) (by decide) b128983_0_1)
private theorem gap128983 : Sparse 128984 128987 := skip_interval (n:=3) (w:=0x80608) (by decide +kernel)
private theorem b128987_0_1 : SumOk 7752719 128987 2784 1 2784 1 := SparseBlock1101.p9
private theorem s128987 : Sparse 128987 128988 := certified_single (of_row_sum (s:=2784) (by decide) (by decide) b128987_0_1)
private theorem gap128987 : Sparse 128988 128993 := skip_interval (n:=5) (w:=0x20018080e04) (by decide +kernel)
private theorem h0_1 : Sparse 128473 128474 := s128473
private theorem h1_2 : Sparse 128474 128477 := gap128473
private theorem h2_3 : Sparse 128477 128478 := s128477
private theorem h1_3 : Sparse 128474 128478 := sparse_join (b:=128477) h1_2 h2_3
private theorem h0_3 : Sparse 128473 128478 := sparse_join (b:=128474) h0_1 h1_3
private theorem h3_4 : Sparse 128478 128483 := gap128477
private theorem h4_5 : Sparse 128483 128484 := s128483
private theorem h5_6 : Sparse 128484 128489 := gap128483
private theorem h4_6 : Sparse 128483 128489 := sparse_join (b:=128484) h4_5 h5_6
private theorem h3_6 : Sparse 128478 128489 := sparse_join (b:=128483) h3_4 h4_6
private theorem h0_6 : Sparse 128473 128489 := sparse_join (b:=128478) h0_3 h3_6
private theorem h6_7 : Sparse 128489 128490 := s128489
private theorem h7_8 : Sparse 128490 128509 := gap128489
private theorem h8_9 : Sparse 128509 128510 := s128509
private theorem h7_9 : Sparse 128490 128510 := sparse_join (b:=128509) h7_8 h8_9
private theorem h6_9 : Sparse 128489 128510 := sparse_join (b:=128490) h6_7 h7_9
private theorem h9_10 : Sparse 128510 128519 := gap128509
private theorem h10_11 : Sparse 128519 128520 := s128519
private theorem h11_12 : Sparse 128520 128521 := gap128519
private theorem h10_12 : Sparse 128519 128521 := sparse_join (b:=128520) h10_11 h11_12
private theorem h9_12 : Sparse 128510 128521 := sparse_join (b:=128519) h9_10 h10_12
private theorem h6_12 : Sparse 128489 128521 := sparse_join (b:=128510) h6_9 h9_12
private theorem h0_12 : Sparse 128473 128521 := sparse_join (b:=128489) h0_6 h6_12
private theorem h12_13 : Sparse 128521 128522 := s128521
private theorem h13_14 : Sparse 128522 128549 := gap128521
private theorem h14_15 : Sparse 128549 128550 := s128549
private theorem h13_15 : Sparse 128522 128550 := sparse_join (b:=128549) h13_14 h14_15
private theorem h12_15 : Sparse 128521 128550 := sparse_join (b:=128522) h12_13 h13_15
private theorem h15_16 : Sparse 128550 128551 := gap128549
private theorem h16_17 : Sparse 128551 128552 := s128551
private theorem h17_18 : Sparse 128552 128563 := gap128551
private theorem h16_18 : Sparse 128551 128563 := sparse_join (b:=128552) h16_17 h17_18
private theorem h15_18 : Sparse 128550 128563 := sparse_join (b:=128551) h15_16 h16_18
private theorem h12_18 : Sparse 128521 128563 := sparse_join (b:=128550) h12_15 h15_18
private theorem h18_19 : Sparse 128563 128564 := s128563
private theorem h19_20 : Sparse 128564 128591 := gap128563
private theorem h20_21 : Sparse 128591 128592 := s128591
private theorem h19_21 : Sparse 128564 128592 := sparse_join (b:=128591) h19_20 h20_21
private theorem h18_21 : Sparse 128563 128592 := sparse_join (b:=128564) h18_19 h19_21
private theorem h21_22 : Sparse 128592 128599 := gap128591
private theorem h22_23 : Sparse 128599 128600 := s128599
private theorem h23_24 : Sparse 128600 128603 := gap128599
private theorem h22_24 : Sparse 128599 128603 := sparse_join (b:=128600) h22_23 h23_24
private theorem h21_24 : Sparse 128592 128603 := sparse_join (b:=128599) h21_22 h22_24
private theorem h18_24 : Sparse 128563 128603 := sparse_join (b:=128592) h18_21 h21_24
private theorem h12_24 : Sparse 128521 128603 := sparse_join (b:=128563) h12_18 h18_24
private theorem h0_24 : Sparse 128473 128603 := sparse_join (b:=128521) h0_12 h12_24
private theorem h24_25 : Sparse 128603 128604 := s128603
private theorem h25_26 : Sparse 128604 128621 := gap128603
private theorem h26_27 : Sparse 128621 128622 := s128621
private theorem h25_27 : Sparse 128604 128622 := sparse_join (b:=128621) h25_26 h26_27
private theorem h24_27 : Sparse 128603 128622 := sparse_join (b:=128604) h24_25 h25_27
private theorem h27_28 : Sparse 128622 128629 := gap128621
private theorem h28_29 : Sparse 128629 128630 := s128629
private theorem h29_30 : Sparse 128630 128657 := gap128629
private theorem h28_30 : Sparse 128629 128657 := sparse_join (b:=128630) h28_29 h29_30
private theorem h27_30 : Sparse 128622 128657 := sparse_join (b:=128629) h27_28 h28_30
private theorem h24_30 : Sparse 128603 128657 := sparse_join (b:=128622) h24_27 h27_30
private theorem h30_31 : Sparse 128657 128658 := s128657
private theorem h31_32 : Sparse 128658 128659 := gap128657
private theorem h32_33 : Sparse 128659 128660 := s128659
private theorem h31_33 : Sparse 128658 128660 := sparse_join (b:=128659) h31_32 h32_33
private theorem h30_33 : Sparse 128657 128660 := sparse_join (b:=128658) h30_31 h31_33
private theorem h33_34 : Sparse 128660 128663 := gap128659
private theorem h34_35 : Sparse 128663 128664 := s128663
private theorem h35_36 : Sparse 128664 128669 := gap128663
private theorem h34_36 : Sparse 128663 128669 := sparse_join (b:=128664) h34_35 h35_36
private theorem h33_36 : Sparse 128660 128669 := sparse_join (b:=128663) h33_34 h34_36
private theorem h30_36 : Sparse 128657 128669 := sparse_join (b:=128660) h30_33 h33_36
private theorem h24_36 : Sparse 128603 128669 := sparse_join (b:=128657) h24_30 h30_36
private theorem h36_37 : Sparse 128669 128670 := s128669
private theorem h37_38 : Sparse 128670 128677 := gap128669
private theorem h38_39 : Sparse 128677 128678 := s128677
private theorem h37_39 : Sparse 128670 128678 := sparse_join (b:=128677) h37_38 h38_39
private theorem h36_39 : Sparse 128669 128678 := sparse_join (b:=128670) h36_37 h37_39
private theorem h39_40 : Sparse 128678 128683 := gap128677
private theorem h40_41 : Sparse 128683 128684 := s128683
private theorem h41_42 : Sparse 128684 128693 := gap128683
private theorem h40_42 : Sparse 128683 128693 := sparse_join (b:=128684) h40_41 h41_42
private theorem h39_42 : Sparse 128678 128693 := sparse_join (b:=128683) h39_40 h40_42
private theorem h36_42 : Sparse 128669 128693 := sparse_join (b:=128678) h36_39 h39_42
private theorem h42_43 : Sparse 128693 128694 := s128693
private theorem h43_44 : Sparse 128694 128717 := gap128693
private theorem h44_45 : Sparse 128717 128718 := s128717
private theorem h43_45 : Sparse 128694 128718 := sparse_join (b:=128717) h43_44 h44_45
private theorem h42_45 : Sparse 128693 128718 := sparse_join (b:=128694) h42_43 h43_45
private theorem h45_46 : Sparse 128718 128747 := gap128717
private theorem h46_47 : Sparse 128747 128748 := s128747
private theorem h47_48 : Sparse 128748 128749 := gap128747
private theorem h46_48 : Sparse 128747 128749 := sparse_join (b:=128748) h46_47 h47_48
private theorem h45_48 : Sparse 128718 128749 := sparse_join (b:=128747) h45_46 h46_48
private theorem h42_48 : Sparse 128693 128749 := sparse_join (b:=128718) h42_45 h45_48
private theorem h36_48 : Sparse 128669 128749 := sparse_join (b:=128693) h36_42 h42_48
private theorem h24_48 : Sparse 128603 128749 := sparse_join (b:=128669) h24_36 h36_48
private theorem h0_48 : Sparse 128473 128749 := sparse_join (b:=128603) h0_24 h24_48
private theorem h48_49 : Sparse 128749 128750 := s128749
private theorem h49_50 : Sparse 128750 128761 := gap128749
private theorem h50_51 : Sparse 128761 128762 := s128761
private theorem h49_51 : Sparse 128750 128762 := sparse_join (b:=128761) h49_50 h50_51
private theorem h48_51 : Sparse 128749 128762 := sparse_join (b:=128750) h48_49 h49_51
private theorem h51_52 : Sparse 128762 128767 := gap128761
private theorem h52_53 : Sparse 128767 128768 := s128767
private theorem h53_54 : Sparse 128768 128813 := gap128767
private theorem h52_54 : Sparse 128767 128813 := sparse_join (b:=128768) h52_53 h53_54
private theorem h51_54 : Sparse 128762 128813 := sparse_join (b:=128767) h51_52 h52_54
private theorem h48_54 : Sparse 128749 128813 := sparse_join (b:=128762) h48_51 h51_54
private theorem h54_55 : Sparse 128813 128814 := s128813
private theorem h55_56 : Sparse 128814 128819 := gap128813
private theorem h56_57 : Sparse 128819 128820 := s128819
private theorem h55_57 : Sparse 128814 128820 := sparse_join (b:=128819) h55_56 h56_57
private theorem h54_57 : Sparse 128813 128820 := sparse_join (b:=128814) h54_55 h55_57
private theorem h57_58 : Sparse 128820 128831 := gap128819
private theorem h58_59 : Sparse 128831 128832 := s128831
private theorem h59_60 : Sparse 128832 128833 := gap128831
private theorem h58_60 : Sparse 128831 128833 := sparse_join (b:=128832) h58_59 h59_60
private theorem h57_60 : Sparse 128820 128833 := sparse_join (b:=128831) h57_58 h58_60
private theorem h54_60 : Sparse 128813 128833 := sparse_join (b:=128820) h54_57 h57_60
private theorem h48_60 : Sparse 128749 128833 := sparse_join (b:=128813) h48_54 h54_60
private theorem h60_61 : Sparse 128833 128834 := s128833
private theorem h61_62 : Sparse 128834 128837 := gap128833
private theorem h62_63 : Sparse 128837 128838 := s128837
private theorem h61_63 : Sparse 128834 128838 := sparse_join (b:=128837) h61_62 h62_63
private theorem h60_63 : Sparse 128833 128838 := sparse_join (b:=128834) h60_61 h61_63
private theorem h63_64 : Sparse 128838 128857 := gap128837
private theorem h64_65 : Sparse 128857 128858 := s128857
private theorem h65_66 : Sparse 128858 128861 := gap128857
private theorem h64_66 : Sparse 128857 128861 := sparse_join (b:=128858) h64_65 h65_66
private theorem h63_66 : Sparse 128838 128861 := sparse_join (b:=128857) h63_64 h64_66
private theorem h60_66 : Sparse 128833 128861 := sparse_join (b:=128838) h60_63 h63_66
private theorem h66_67 : Sparse 128861 128862 := s128861
private theorem h67_68 : Sparse 128862 128873 := gap128861
private theorem h68_69 : Sparse 128873 128874 := s128873
private theorem h67_69 : Sparse 128862 128874 := sparse_join (b:=128873) h67_68 h68_69
private theorem h66_69 : Sparse 128861 128874 := sparse_join (b:=128862) h66_67 h67_69
private theorem h69_70 : Sparse 128874 128879 := gap128873
private theorem h70_71 : Sparse 128879 128880 := s128879
private theorem h71_72 : Sparse 128880 128881 := gap128879
private theorem h70_72 : Sparse 128879 128881 := sparse_join (b:=128880) h70_71 h71_72
private theorem h69_72 : Sparse 128874 128881 := sparse_join (b:=128879) h69_70 h70_72
private theorem h66_72 : Sparse 128861 128881 := sparse_join (b:=128874) h66_69 h69_72
private theorem h60_72 : Sparse 128833 128881 := sparse_join (b:=128861) h60_66 h66_72
private theorem h48_72 : Sparse 128749 128881 := sparse_join (b:=128833) h48_60 h60_72
private theorem h72_73 : Sparse 128881 128882 := s128881
private theorem h73_74 : Sparse 128882 128903 := gap128881
private theorem h74_75 : Sparse 128903 128904 := s128903
private theorem h73_75 : Sparse 128882 128904 := sparse_join (b:=128903) h73_74 h74_75
private theorem h72_75 : Sparse 128881 128904 := sparse_join (b:=128882) h72_73 h73_75
private theorem h75_76 : Sparse 128904 128923 := gap128903
private theorem h76_77 : Sparse 128923 128924 := s128923
private theorem h77_78 : Sparse 128924 128939 := gap128923
private theorem h76_78 : Sparse 128923 128939 := sparse_join (b:=128924) h76_77 h77_78
private theorem h75_78 : Sparse 128904 128939 := sparse_join (b:=128923) h75_76 h76_78
private theorem h72_78 : Sparse 128881 128939 := sparse_join (b:=128904) h72_75 h75_78
private theorem h78_79 : Sparse 128939 128940 := s128939
private theorem h79_80 : Sparse 128940 128941 := gap128939
private theorem h80_81 : Sparse 128941 128942 := s128941
private theorem h79_81 : Sparse 128940 128942 := sparse_join (b:=128941) h79_80 h80_81
private theorem h78_81 : Sparse 128939 128942 := sparse_join (b:=128940) h78_79 h79_81
private theorem h81_82 : Sparse 128942 128951 := gap128941
private theorem h82_83 : Sparse 128951 128952 := s128951
private theorem h83_84 : Sparse 128952 128959 := gap128951
private theorem h82_84 : Sparse 128951 128959 := sparse_join (b:=128952) h82_83 h83_84
private theorem h81_84 : Sparse 128942 128959 := sparse_join (b:=128951) h81_82 h82_84
private theorem h78_84 : Sparse 128939 128959 := sparse_join (b:=128942) h78_81 h81_84
private theorem h72_84 : Sparse 128881 128959 := sparse_join (b:=128939) h72_78 h78_84
private theorem h84_85 : Sparse 128959 128960 := s128959
private theorem h85_86 : Sparse 128960 128969 := gap128959
private theorem h86_87 : Sparse 128969 128970 := s128969
private theorem h85_87 : Sparse 128960 128970 := sparse_join (b:=128969) h85_86 h86_87
private theorem h84_87 : Sparse 128959 128970 := sparse_join (b:=128960) h84_85 h85_87
private theorem h87_88 : Sparse 128970 128971 := gap128969
private theorem h88_89 : Sparse 128971 128972 := s128971
private theorem h89_90 : Sparse 128972 128981 := gap128971
private theorem h88_90 : Sparse 128971 128981 := sparse_join (b:=128972) h88_89 h89_90
private theorem h87_90 : Sparse 128970 128981 := sparse_join (b:=128971) h87_88 h88_90
private theorem h84_90 : Sparse 128959 128981 := sparse_join (b:=128970) h84_87 h87_90
private theorem h90_91 : Sparse 128981 128982 := s128981
private theorem h91_92 : Sparse 128982 128983 := gap128981
private theorem h92_93 : Sparse 128983 128984 := s128983
private theorem h91_93 : Sparse 128982 128984 := sparse_join (b:=128983) h91_92 h92_93
private theorem h90_93 : Sparse 128981 128984 := sparse_join (b:=128982) h90_91 h91_93
private theorem h93_94 : Sparse 128984 128987 := gap128983
private theorem h94_95 : Sparse 128987 128988 := s128987
private theorem h95_96 : Sparse 128988 128993 := gap128987
private theorem h94_96 : Sparse 128987 128993 := sparse_join (b:=128988) h94_95 h95_96
private theorem h93_96 : Sparse 128984 128993 := sparse_join (b:=128987) h93_94 h94_96
private theorem h90_96 : Sparse 128981 128993 := sparse_join (b:=128984) h90_93 h93_96
private theorem h84_96 : Sparse 128959 128993 := sparse_join (b:=128981) h84_90 h90_96
private theorem h72_96 : Sparse 128881 128993 := sparse_join (b:=128959) h72_84 h84_96
private theorem h48_96 : Sparse 128749 128993 := sparse_join (b:=128881) h48_72 h72_96
private theorem h0_96 : Sparse 128473 128993 := sparse_join (b:=128749) h0_48 h48_96
public theorem rows : Sparse 128473 128993 := h0_96
end ButheNumeric.SparseGroup253
