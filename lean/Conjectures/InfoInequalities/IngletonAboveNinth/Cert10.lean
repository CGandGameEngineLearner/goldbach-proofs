import Conjectures.InfoInequalities.IngletonAboveNinth.Cert09
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Data.ZMod.Basic

namespace Advance
open Finset
def r44 (i : F) : Up := (if i.val < 22 then (if i.val < 16 then (if i.val < 13 then (if i.val < 12 then nilUp else c859) else (if i.val < 14 then c860 else (if i.val < 15 then c861 else c862))) else (if i.val < 19 then (if i.val < 17 then c863 else (if i.val < 18 then c864 else c865)) else (if i.val < 20 then c866 else (if i.val < 21 then c867 else c868)))) else (if i.val < 28 then (if i.val < 25 then (if i.val < 23 then c869 else (if i.val < 24 then c868 else c867)) else (if i.val < 26 then c866 else (if i.val < 27 then c865 else c864))) else (if i.val < 31 then (if i.val < 29 then c863 else (if i.val < 30 then c862 else c861)) else (if i.val < 32 then c860 else (if i.val < 33 then c859 else nilUp)))))
def r45 (i : F) : Up := (if i.val < 22 then (if i.val < 17 then (if i.val < 14 then (if i.val < 13 then nilUp else c870) else (if i.val < 15 then c871 else (if i.val < 16 then c872 else c873))) else (if i.val < 19 then (if i.val < 18 then c874 else c875) else (if i.val < 20 then c876 else (if i.val < 21 then c877 else c878)))) else (if i.val < 28 then (if i.val < 25 then (if i.val < 24 then c879 else c878) else (if i.val < 26 then c877 else (if i.val < 27 then c876 else c875))) else (if i.val < 31 then (if i.val < 29 then c874 else (if i.val < 30 then c873 else c872)) else (if i.val < 32 then c871 else (if i.val < 33 then c870 else nilUp)))))
def r46 (i : F) : Up := (if i.val < 23 then (if i.val < 18 then (if i.val < 15 then (if i.val < 14 then nilUp else c880) else (if i.val < 16 then c881 else (if i.val < 17 then c882 else c883))) else (if i.val < 20 then (if i.val < 19 then c884 else c885) else (if i.val < 21 then c886 else (if i.val < 22 then c887 else c888)))) else (if i.val < 28 then (if i.val < 25 then (if i.val < 24 then c889 else c888) else (if i.val < 26 then c887 else (if i.val < 27 then c886 else c885))) else (if i.val < 31 then (if i.val < 29 then c884 else (if i.val < 30 then c883 else c882)) else (if i.val < 32 then c881 else (if i.val < 33 then c880 else nilUp)))))
def r47 (i : F) : Up := (if i.val < 23 then (if i.val < 18 then (if i.val < 16 then (if i.val < 15 then nilUp else c890) else (if i.val < 17 then c891 else c892)) else (if i.val < 20 then (if i.val < 19 then c893 else c894) else (if i.val < 21 then c895 else (if i.val < 22 then c896 else c897)))) else (if i.val < 29 then (if i.val < 26 then (if i.val < 25 then c898 else c897) else (if i.val < 27 then c896 else (if i.val < 28 then c895 else c894))) else (if i.val < 31 then (if i.val < 30 then c893 else c892) else (if i.val < 32 then c891 else (if i.val < 33 then c890 else nilUp)))))
def r48 (i : F) : Up := (if i.val < 24 then (if i.val < 19 then (if i.val < 17 then (if i.val < 16 then nilUp else c899) else (if i.val < 18 then c900 else c901)) else (if i.val < 21 then (if i.val < 20 then c902 else c903) else (if i.val < 22 then c904 else (if i.val < 23 then c905 else c906)))) else (if i.val < 29 then (if i.val < 26 then (if i.val < 25 then c907 else c906) else (if i.val < 27 then c905 else (if i.val < 28 then c904 else c903))) else (if i.val < 31 then (if i.val < 30 then c902 else c901) else (if i.val < 32 then c900 else (if i.val < 33 then c899 else nilUp)))))
def r49 (i : F) : Up := (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then nilUp else c908) else (if i.val < 19 then c909 else c910)) else (if i.val < 22 then (if i.val < 21 then c911 else c912) else (if i.val < 23 then c913 else c914))) else (if i.val < 29 then (if i.val < 27 then (if i.val < 26 then c915 else c914) else (if i.val < 28 then c913 else c912)) else (if i.val < 31 then (if i.val < 30 then c911 else c910) else (if i.val < 32 then c909 else (if i.val < 33 then c908 else nilUp)))))
def r50 (i : F) : Up := (if i.val < 25 then (if i.val < 21 then (if i.val < 19 then (if i.val < 18 then nilUp else c916) else (if i.val < 20 then c917 else c918)) else (if i.val < 23 then (if i.val < 22 then c919 else c920) else (if i.val < 24 then c921 else c922))) else (if i.val < 29 then (if i.val < 27 then (if i.val < 26 then c923 else c922) else (if i.val < 28 then c921 else c920)) else (if i.val < 31 then (if i.val < 30 then c919 else c918) else (if i.val < 32 then c917 else (if i.val < 33 then c916 else nilUp)))))
def r51 (i : F) : Up := (if i.val < 76 then (if i.val < 72 then (if i.val < 70 then (if i.val < 69 then nilUp else c916) else (if i.val < 71 then c917 else c918)) else (if i.val < 74 then (if i.val < 73 then c919 else c920) else (if i.val < 75 then c921 else c922))) else (if i.val < 80 then (if i.val < 78 then (if i.val < 77 then c923 else c922) else (if i.val < 79 then c921 else c920)) else (if i.val < 82 then (if i.val < 81 then c919 else c918) else (if i.val < 83 then c917 else (if i.val < 84 then c916 else nilUp)))))
def r52 (i : F) : Up := (if i.val < 76 then (if i.val < 72 then (if i.val < 70 then (if i.val < 69 then nilUp else c908) else (if i.val < 71 then c909 else c910)) else (if i.val < 74 then (if i.val < 73 then c911 else c912) else (if i.val < 75 then c913 else c914))) else (if i.val < 81 then (if i.val < 79 then (if i.val < 78 then c915 else c914) else (if i.val < 80 then c913 else c912)) else (if i.val < 83 then (if i.val < 82 then c911 else c910) else (if i.val < 84 then c909 else (if i.val < 85 then c908 else nilUp)))))
def r53 (i : F) : Up := (if i.val < 77 then (if i.val < 72 then (if i.val < 70 then (if i.val < 69 then nilUp else c899) else (if i.val < 71 then c900 else c901)) else (if i.val < 74 then (if i.val < 73 then c902 else c903) else (if i.val < 75 then c904 else (if i.val < 76 then c905 else c906)))) else (if i.val < 82 then (if i.val < 79 then (if i.val < 78 then c907 else c906) else (if i.val < 80 then c905 else (if i.val < 81 then c904 else c903))) else (if i.val < 84 then (if i.val < 83 then c902 else c901) else (if i.val < 85 then c900 else (if i.val < 86 then c899 else nilUp)))))
def r54 (i : F) : Up := (if i.val < 77 then (if i.val < 72 then (if i.val < 70 then (if i.val < 69 then nilUp else c890) else (if i.val < 71 then c891 else c892)) else (if i.val < 74 then (if i.val < 73 then c893 else c894) else (if i.val < 75 then c895 else (if i.val < 76 then c896 else c897)))) else (if i.val < 83 then (if i.val < 80 then (if i.val < 79 then c898 else c897) else (if i.val < 81 then c896 else (if i.val < 82 then c895 else c894))) else (if i.val < 85 then (if i.val < 84 then c893 else c892) else (if i.val < 86 then c891 else (if i.val < 87 then c890 else nilUp)))))
def r55 (i : F) : Up := (if i.val < 78 then (if i.val < 73 then (if i.val < 70 then (if i.val < 69 then nilUp else c880) else (if i.val < 71 then c881 else (if i.val < 72 then c882 else c883))) else (if i.val < 75 then (if i.val < 74 then c884 else c885) else (if i.val < 76 then c886 else (if i.val < 77 then c887 else c888)))) else (if i.val < 83 then (if i.val < 80 then (if i.val < 79 then c889 else c888) else (if i.val < 81 then c887 else (if i.val < 82 then c886 else c885))) else (if i.val < 86 then (if i.val < 84 then c884 else (if i.val < 85 then c883 else c882)) else (if i.val < 87 then c881 else (if i.val < 88 then c880 else nilUp)))))
def r56 (i : F) : Up := (if i.val < 78 then (if i.val < 73 then (if i.val < 70 then (if i.val < 69 then nilUp else c870) else (if i.val < 71 then c871 else (if i.val < 72 then c872 else c873))) else (if i.val < 75 then (if i.val < 74 then c874 else c875) else (if i.val < 76 then c876 else (if i.val < 77 then c877 else c878)))) else (if i.val < 84 then (if i.val < 81 then (if i.val < 80 then c879 else c878) else (if i.val < 82 then c877 else (if i.val < 83 then c876 else c875))) else (if i.val < 87 then (if i.val < 85 then c874 else (if i.val < 86 then c873 else c872)) else (if i.val < 88 then c871 else (if i.val < 89 then c870 else nilUp)))))
def r57 (i : F) : Up := (if i.val < 79 then (if i.val < 73 then (if i.val < 70 then (if i.val < 69 then nilUp else c859) else (if i.val < 71 then c860 else (if i.val < 72 then c861 else c862))) else (if i.val < 76 then (if i.val < 74 then c863 else (if i.val < 75 then c864 else c865)) else (if i.val < 77 then c866 else (if i.val < 78 then c867 else c868)))) else (if i.val < 85 then (if i.val < 82 then (if i.val < 80 then c869 else (if i.val < 81 then c868 else c867)) else (if i.val < 83 then c866 else (if i.val < 84 then c865 else c864))) else (if i.val < 88 then (if i.val < 86 then c863 else (if i.val < 87 then c862 else c861)) else (if i.val < 89 then c860 else (if i.val < 90 then c859 else nilUp)))))
def r58 (i : F) : Up := (if i.val < 79 then (if i.val < 73 then (if i.val < 70 then (if i.val < 69 then nilUp else c848) else (if i.val < 71 then c849 else (if i.val < 72 then c850 else c851))) else (if i.val < 76 then (if i.val < 74 then c852 else (if i.val < 75 then c853 else c854)) else (if i.val < 77 then c855 else (if i.val < 78 then c856 else c857)))) else (if i.val < 86 then (if i.val < 83 then (if i.val < 81 then c858 else (if i.val < 82 then c857 else c856)) else (if i.val < 84 then c855 else (if i.val < 85 then c854 else c853))) else (if i.val < 89 then (if i.val < 87 then c852 else (if i.val < 88 then c851 else c850)) else (if i.val < 90 then c849 else (if i.val < 91 then c848 else nilUp)))))
def r59 (i : F) : Up := (if i.val < 80 then (if i.val < 74 then (if i.val < 71 then (if i.val < 69 then nilUp else (if i.val < 70 then c836 else c837)) else (if i.val < 72 then c838 else (if i.val < 73 then c839 else c840))) else (if i.val < 77 then (if i.val < 75 then c841 else (if i.val < 76 then c842 else c843)) else (if i.val < 78 then c844 else (if i.val < 79 then c845 else c846)))) else (if i.val < 86 then (if i.val < 83 then (if i.val < 81 then c847 else (if i.val < 82 then c846 else c845)) else (if i.val < 84 then c844 else (if i.val < 85 then c843 else c842))) else (if i.val < 89 then (if i.val < 87 then c841 else (if i.val < 88 then c840 else c839)) else (if i.val < 91 then (if i.val < 90 then c838 else c837) else (if i.val < 92 then c836 else nilUp)))))
def r60 (i : F) : Up := (if i.val < 80 then (if i.val < 74 then (if i.val < 71 then (if i.val < 69 then nilUp else (if i.val < 70 then c824 else c825)) else (if i.val < 72 then c826 else (if i.val < 73 then c827 else c828))) else (if i.val < 77 then (if i.val < 75 then c829 else (if i.val < 76 then c830 else c831)) else (if i.val < 78 then c832 else (if i.val < 79 then c833 else c834)))) else (if i.val < 87 then (if i.val < 84 then (if i.val < 82 then c835 else (if i.val < 83 then c834 else c833)) else (if i.val < 85 then c832 else (if i.val < 86 then c831 else c830))) else (if i.val < 90 then (if i.val < 88 then c829 else (if i.val < 89 then c828 else c827)) else (if i.val < 92 then (if i.val < 91 then c826 else c825) else (if i.val < 93 then c824 else nilUp)))))
def r61 (i : F) : Up := (if i.val < 81 then (if i.val < 74 then (if i.val < 71 then (if i.val < 69 then nilUp else (if i.val < 70 then c811 else c812)) else (if i.val < 72 then c813 else (if i.val < 73 then c814 else c815))) else (if i.val < 77 then (if i.val < 75 then c816 else (if i.val < 76 then c817 else c818)) else (if i.val < 79 then (if i.val < 78 then c819 else c820) else (if i.val < 80 then c821 else c822)))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then c823 else (if i.val < 83 then c822 else c821)) else (if i.val < 86 then (if i.val < 85 then c820 else c819) else (if i.val < 87 then c818 else c817))) else (if i.val < 91 then (if i.val < 89 then c816 else (if i.val < 90 then c815 else c814)) else (if i.val < 93 then (if i.val < 92 then c813 else c812) else (if i.val < 94 then c811 else nilUp)))))
def r62 (i : F) : Up := (if i.val < 81 then (if i.val < 74 then (if i.val < 71 then (if i.val < 69 then nilUp else (if i.val < 70 then c798 else c799)) else (if i.val < 72 then c800 else (if i.val < 73 then c801 else c802))) else (if i.val < 77 then (if i.val < 75 then c803 else (if i.val < 76 then c804 else c805)) else (if i.val < 79 then (if i.val < 78 then c806 else c807) else (if i.val < 80 then c808 else c809)))) else (if i.val < 89 then (if i.val < 85 then (if i.val < 83 then c810 else (if i.val < 84 then c809 else c808)) else (if i.val < 87 then (if i.val < 86 then c807 else c806) else (if i.val < 88 then c805 else c804))) else (if i.val < 92 then (if i.val < 90 then c803 else (if i.val < 91 then c802 else c801)) else (if i.val < 94 then (if i.val < 93 then c800 else c799) else (if i.val < 95 then c798 else nilUp)))))
def r63 (i : F) : Up := (if i.val < 82 then (if i.val < 75 then (if i.val < 71 then (if i.val < 69 then nilUp else (if i.val < 70 then c784 else c785)) else (if i.val < 73 then (if i.val < 72 then c786 else c787) else (if i.val < 74 then c788 else c789))) else (if i.val < 78 then (if i.val < 76 then c790 else (if i.val < 77 then c791 else c792)) else (if i.val < 80 then (if i.val < 79 then c793 else c794) else (if i.val < 81 then c795 else c796)))) else (if i.val < 89 then (if i.val < 85 then (if i.val < 83 then c797 else (if i.val < 84 then c796 else c795)) else (if i.val < 87 then (if i.val < 86 then c794 else c793) else (if i.val < 88 then c792 else c791))) else (if i.val < 93 then (if i.val < 91 then (if i.val < 90 then c790 else c789) else (if i.val < 92 then c788 else c787)) else (if i.val < 95 then (if i.val < 94 then c786 else c785) else (if i.val < 96 then c784 else nilUp)))))
def r64 (i : F) : Up := (if i.val < 82 then (if i.val < 75 then (if i.val < 72 then (if i.val < 70 then nilUp else (if i.val < 71 then c771 else c772)) else (if i.val < 73 then c773 else (if i.val < 74 then c774 else c775))) else (if i.val < 78 then (if i.val < 76 then c776 else (if i.val < 77 then c777 else c778)) else (if i.val < 80 then (if i.val < 79 then c779 else c780) else (if i.val < 81 then c781 else c782)))) else (if i.val < 90 then (if i.val < 86 then (if i.val < 84 then c783 else (if i.val < 85 then c782 else c781)) else (if i.val < 88 then (if i.val < 87 then c780 else c779) else (if i.val < 89 then c778 else c777))) else (if i.val < 93 then (if i.val < 91 then c776 else (if i.val < 92 then c775 else c774)) else (if i.val < 95 then (if i.val < 94 then c773 else c772) else (if i.val < 96 then c771 else nilUp)))))
def r65 (i : F) : Up := (if i.val < 83 then (if i.val < 76 then (if i.val < 72 then (if i.val < 70 then nilUp else (if i.val < 71 then c757 else c758)) else (if i.val < 74 then (if i.val < 73 then c759 else c760) else (if i.val < 75 then c761 else c762))) else (if i.val < 79 then (if i.val < 77 then c763 else (if i.val < 78 then c764 else c765)) else (if i.val < 81 then (if i.val < 80 then c766 else c767) else (if i.val < 82 then c768 else c769)))) else (if i.val < 90 then (if i.val < 86 then (if i.val < 84 then c770 else (if i.val < 85 then c769 else c768)) else (if i.val < 88 then (if i.val < 87 then c767 else c766) else (if i.val < 89 then c765 else c764))) else (if i.val < 94 then (if i.val < 92 then (if i.val < 91 then c763 else c762) else (if i.val < 93 then c761 else c760)) else (if i.val < 96 then (if i.val < 95 then c759 else c758) else (if i.val < 97 then c757 else nilUp)))))
def r66 (i : F) : Up := (if i.val < 83 then (if i.val < 76 then (if i.val < 72 then (if i.val < 70 then nilUp else (if i.val < 71 then c743 else c744)) else (if i.val < 74 then (if i.val < 73 then c745 else c746) else (if i.val < 75 then c747 else c748))) else (if i.val < 79 then (if i.val < 77 then c749 else (if i.val < 78 then c750 else c751)) else (if i.val < 81 then (if i.val < 80 then c752 else c753) else (if i.val < 82 then c754 else c755)))) else (if i.val < 91 then (if i.val < 87 then (if i.val < 85 then c756 else (if i.val < 86 then c755 else c754)) else (if i.val < 89 then (if i.val < 88 then c753 else c752) else (if i.val < 90 then c751 else c750))) else (if i.val < 95 then (if i.val < 93 then (if i.val < 92 then c749 else c748) else (if i.val < 94 then c747 else c746)) else (if i.val < 97 then (if i.val < 96 then c745 else c744) else (if i.val < 98 then c743 else nilUp)))))
def r67 (i : F) : Up := (if i.val < 84 then (if i.val < 76 then (if i.val < 72 then (if i.val < 70 then nilUp else (if i.val < 71 then c728 else c729)) else (if i.val < 74 then (if i.val < 73 then c730 else c731) else (if i.val < 75 then c732 else c733))) else (if i.val < 80 then (if i.val < 78 then (if i.val < 77 then c734 else c735) else (if i.val < 79 then c736 else c737)) else (if i.val < 82 then (if i.val < 81 then c738 else c739) else (if i.val < 83 then c740 else c741)))) else (if i.val < 92 then (if i.val < 88 then (if i.val < 86 then (if i.val < 85 then c742 else c741) else (if i.val < 87 then c740 else c739)) else (if i.val < 90 then (if i.val < 89 then c738 else c737) else (if i.val < 91 then c736 else c735))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then c734 else c733) else (if i.val < 95 then c732 else c731)) else (if i.val < 98 then (if i.val < 97 then c730 else c729) else (if i.val < 99 then c728 else nilUp)))))
def r68 (i : F) : Up := (if i.val < 84 then (if i.val < 77 then (if i.val < 73 then (if i.val < 71 then nilUp else (if i.val < 72 then c714 else c715)) else (if i.val < 75 then (if i.val < 74 then c716 else c717) else (if i.val < 76 then c718 else c719))) else (if i.val < 80 then (if i.val < 78 then c720 else (if i.val < 79 then c721 else c722)) else (if i.val < 82 then (if i.val < 81 then c723 else c724) else (if i.val < 83 then c725 else c726)))) else (if i.val < 92 then (if i.val < 88 then (if i.val < 86 then c727 else (if i.val < 87 then c726 else c725)) else (if i.val < 90 then (if i.val < 89 then c724 else c723) else (if i.val < 91 then c722 else c721))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then c720 else c719) else (if i.val < 95 then c718 else c717)) else (if i.val < 98 then (if i.val < 97 then c716 else c715) else (if i.val < 99 then c714 else nilUp)))))
def r69 (i : F) : Up := (if i.val < 85 then (if i.val < 77 then (if i.val < 73 then (if i.val < 71 then nilUp else (if i.val < 72 then c699 else c700)) else (if i.val < 75 then (if i.val < 74 then c701 else c702) else (if i.val < 76 then c703 else c704))) else (if i.val < 81 then (if i.val < 79 then (if i.val < 78 then c705 else c706) else (if i.val < 80 then c707 else c708)) else (if i.val < 83 then (if i.val < 82 then c709 else c710) else (if i.val < 84 then c711 else c712)))) else (if i.val < 93 then (if i.val < 89 then (if i.val < 87 then (if i.val < 86 then c713 else c712) else (if i.val < 88 then c711 else c710)) else (if i.val < 91 then (if i.val < 90 then c709 else c708) else (if i.val < 92 then c707 else c706))) else (if i.val < 97 then (if i.val < 95 then (if i.val < 94 then c705 else c704) else (if i.val < 96 then c703 else c702)) else (if i.val < 99 then (if i.val < 98 then c701 else c700) else (if i.val < 100 then c699 else nilUp)))))
def r70 (i : F) : Up := (if i.val < 85 then (if i.val < 77 then (if i.val < 73 then (if i.val < 71 then nilUp else (if i.val < 72 then c684 else c685)) else (if i.val < 75 then (if i.val < 74 then c686 else c687) else (if i.val < 76 then c688 else c689))) else (if i.val < 81 then (if i.val < 79 then (if i.val < 78 then c690 else c691) else (if i.val < 80 then c692 else c693)) else (if i.val < 83 then (if i.val < 82 then c694 else c695) else (if i.val < 84 then c696 else c697)))) else (if i.val < 93 then (if i.val < 89 then (if i.val < 87 then c698 else (if i.val < 88 then c697 else c696)) else (if i.val < 91 then (if i.val < 90 then c695 else c694) else (if i.val < 92 then c693 else c692))) else (if i.val < 97 then (if i.val < 95 then (if i.val < 94 then c691 else c690) else (if i.val < 96 then c689 else c688)) else (if i.val < 99 then (if i.val < 98 then c687 else c686) else (if i.val < 100 then c685 else c684)))))
def r71 (i : F) : Up := (if i.val < 85 then (if i.val < 77 then (if i.val < 73 then (if i.val < 71 then (if i.val < 1 then c668 else nilUp) else (if i.val < 72 then c668 else c669)) else (if i.val < 75 then (if i.val < 74 then c670 else c671) else (if i.val < 76 then c672 else c673))) else (if i.val < 81 then (if i.val < 79 then (if i.val < 78 then c674 else c675) else (if i.val < 80 then c676 else c677)) else (if i.val < 83 then (if i.val < 82 then c678 else c679) else (if i.val < 84 then c680 else c681)))) else (if i.val < 93 then (if i.val < 89 then (if i.val < 87 then (if i.val < 86 then c682 else c683) else (if i.val < 88 then c682 else c681)) else (if i.val < 91 then (if i.val < 90 then c680 else c679) else (if i.val < 92 then c678 else c677))) else (if i.val < 97 then (if i.val < 95 then (if i.val < 94 then c676 else c675) else (if i.val < 96 then c674 else c673)) else (if i.val < 99 then (if i.val < 98 then c672 else c671) else (if i.val < 100 then c670 else c669)))))
def r72 (i : F) : Up := (if i.val < 85 then (if i.val < 77 then (if i.val < 73 then (if i.val < 1 then c653 else (if i.val < 72 then nilUp else c653)) else (if i.val < 75 then (if i.val < 74 then c654 else c655) else (if i.val < 76 then c656 else c657))) else (if i.val < 81 then (if i.val < 79 then (if i.val < 78 then c658 else c659) else (if i.val < 80 then c660 else c661)) else (if i.val < 83 then (if i.val < 82 then c662 else c663) else (if i.val < 84 then c664 else c665)))) else (if i.val < 93 then (if i.val < 89 then (if i.val < 86 then c666 else (if i.val < 88 then c667 else c666)) else (if i.val < 91 then (if i.val < 90 then c665 else c664) else (if i.val < 92 then c663 else c662))) else (if i.val < 97 then (if i.val < 95 then (if i.val < 94 then c661 else c660) else (if i.val < 96 then c659 else c658)) else (if i.val < 99 then (if i.val < 98 then c657 else c656) else (if i.val < 100 then c655 else c654)))))
def r73 (i : F) : Up := (if i.val < 85 then (if i.val < 77 then (if i.val < 73 then (if i.val < 2 then (if i.val < 1 then c637 else c652) else (if i.val < 72 then nilUp else c652)) else (if i.val < 75 then (if i.val < 74 then c637 else c638) else (if i.val < 76 then c639 else c640))) else (if i.val < 81 then (if i.val < 79 then (if i.val < 78 then c641 else c642) else (if i.val < 80 then c643 else c644)) else (if i.val < 83 then (if i.val < 82 then c645 else c646) else (if i.val < 84 then c647 else c648)))) else (if i.val < 93 then (if i.val < 89 then (if i.val < 87 then (if i.val < 86 then c649 else c650) else (if i.val < 88 then c651 else c650)) else (if i.val < 91 then (if i.val < 90 then c649 else c648) else (if i.val < 92 then c647 else c646))) else (if i.val < 97 then (if i.val < 95 then (if i.val < 94 then c645 else c644) else (if i.val < 96 then c643 else c642)) else (if i.val < 99 then (if i.val < 98 then c641 else c640) else (if i.val < 100 then c639 else c638)))))
def r74 (i : F) : Up := (if i.val < 84 then (if i.val < 76 then (if i.val < 72 then (if i.val < 2 then (if i.val < 1 then c621 else c635) else (if i.val < 3 then c636 else nilUp)) else (if i.val < 74 then (if i.val < 73 then c636 else c635) else (if i.val < 75 then c621 else c622))) else (if i.val < 80 then (if i.val < 78 then (if i.val < 77 then c623 else c624) else (if i.val < 79 then c625 else c626)) else (if i.val < 82 then (if i.val < 81 then c627 else c628) else (if i.val < 83 then c629 else c630)))) else (if i.val < 93 then (if i.val < 89 then (if i.val < 86 then (if i.val < 85 then c631 else c632) else (if i.val < 87 then c633 else c634)) else (if i.val < 91 then (if i.val < 90 then c633 else c632) else (if i.val < 92 then c631 else c630))) else (if i.val < 97 then (if i.val < 95 then (if i.val < 94 then c629 else c628) else (if i.val < 96 then c627 else c626)) else (if i.val < 99 then (if i.val < 98 then c625 else c624) else (if i.val < 100 then c623 else c622)))))
def r75 (i : F) : Up := (if i.val < 85 then (if i.val < 77 then (if i.val < 73 then (if i.val < 2 then (if i.val < 1 then c605 else c619) else (if i.val < 3 then c620 else nilUp)) else (if i.val < 75 then (if i.val < 74 then c620 else c619) else (if i.val < 76 then c605 else c606))) else (if i.val < 81 then (if i.val < 79 then (if i.val < 78 then c607 else c608) else (if i.val < 80 then c609 else c610)) else (if i.val < 83 then (if i.val < 82 then c611 else c612) else (if i.val < 84 then c613 else c614)))) else (if i.val < 93 then (if i.val < 89 then (if i.val < 87 then (if i.val < 86 then c615 else c616) else (if i.val < 88 then c617 else c618)) else (if i.val < 91 then (if i.val < 90 then c617 else c616) else (if i.val < 92 then c615 else c614))) else (if i.val < 97 then (if i.val < 95 then (if i.val < 94 then c613 else c612) else (if i.val < 96 then c611 else c610)) else (if i.val < 99 then (if i.val < 98 then c609 else c608) else (if i.val < 100 then c607 else c606)))))
def r76 (i : F) : Up := (if i.val < 84 then (if i.val < 76 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c589 else c602) else (if i.val < 3 then c603 else c604)) else (if i.val < 74 then (if i.val < 73 then nilUp else c604) else (if i.val < 75 then c603 else c602))) else (if i.val < 80 then (if i.val < 78 then (if i.val < 77 then c589 else c590) else (if i.val < 79 then c591 else c592)) else (if i.val < 82 then (if i.val < 81 then c593 else c594) else (if i.val < 83 then c595 else c596)))) else (if i.val < 93 then (if i.val < 88 then (if i.val < 86 then (if i.val < 85 then c597 else c598) else (if i.val < 87 then c599 else c600)) else (if i.val < 91 then (if i.val < 90 then c601 else c600) else (if i.val < 92 then c599 else c598))) else (if i.val < 97 then (if i.val < 95 then (if i.val < 94 then c597 else c596) else (if i.val < 96 then c595 else c594)) else (if i.val < 99 then (if i.val < 98 then c593 else c592) else (if i.val < 100 then c591 else c590)))))
def r77 (i : F) : Up := (if i.val < 84 then (if i.val < 75 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c572 else c585) else (if i.val < 3 then c586 else c587)) else (if i.val < 73 then (if i.val < 5 then c588 else nilUp) else (if i.val < 74 then c588 else c587))) else (if i.val < 79 then (if i.val < 77 then (if i.val < 76 then c586 else c585) else (if i.val < 78 then c572 else c573)) else (if i.val < 81 then (if i.val < 80 then c574 else c575) else (if i.val < 82 then c576 else (if i.val < 83 then c577 else c578))))) else (if i.val < 92 then (if i.val < 88 then (if i.val < 86 then (if i.val < 85 then c579 else c580) else (if i.val < 87 then c581 else c582)) else (if i.val < 90 then (if i.val < 89 then c583 else c584) else (if i.val < 91 then c583 else c582))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then c581 else c580) else (if i.val < 95 then c579 else c578)) else (if i.val < 98 then (if i.val < 97 then c577 else c576) else (if i.val < 99 then c575 else (if i.val < 100 then c574 else c573))))))
def r78 (i : F) : Up := (if i.val < 84 then (if i.val < 76 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c556 else c568) else (if i.val < 3 then c569 else c570)) else (if i.val < 74 then (if i.val < 5 then c571 else nilUp) else (if i.val < 75 then c571 else c570))) else (if i.val < 80 then (if i.val < 78 then (if i.val < 77 then c569 else c568) else (if i.val < 79 then c556 else c557)) else (if i.val < 82 then (if i.val < 81 then c558 else c559) else (if i.val < 83 then c560 else c561)))) else (if i.val < 93 then (if i.val < 88 then (if i.val < 86 then (if i.val < 85 then c562 else c563) else (if i.val < 87 then c564 else c565)) else (if i.val < 91 then (if i.val < 89 then c566 else c567) else (if i.val < 92 then c566 else c565))) else (if i.val < 97 then (if i.val < 95 then (if i.val < 94 then c564 else c563) else (if i.val < 96 then c562 else c561)) else (if i.val < 99 then (if i.val < 98 then c560 else c559) else (if i.val < 100 then c558 else c557)))))
def r79 (i : F) : Up := (if i.val < 84 then (if i.val < 75 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c539 else c551) else (if i.val < 3 then c552 else c553)) else (if i.val < 6 then (if i.val < 5 then c554 else c555) else (if i.val < 74 then nilUp else c555))) else (if i.val < 79 then (if i.val < 77 then (if i.val < 76 then c554 else c553) else (if i.val < 78 then c552 else c551)) else (if i.val < 81 then (if i.val < 80 then c539 else c540) else (if i.val < 82 then c541 else (if i.val < 83 then c542 else c543))))) else (if i.val < 92 then (if i.val < 88 then (if i.val < 86 then (if i.val < 85 then c544 else c545) else (if i.val < 87 then c546 else c547)) else (if i.val < 90 then (if i.val < 89 then c548 else c549) else (if i.val < 91 then c550 else c549))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then c548 else c547) else (if i.val < 95 then c546 else c545)) else (if i.val < 98 then (if i.val < 97 then c544 else c543) else (if i.val < 99 then c542 else (if i.val < 100 then c541 else c540))))))
def r80 (i : F) : Up := (if i.val < 83 then (if i.val < 74 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c522 else c533) else (if i.val < 3 then c534 else c535)) else (if i.val < 6 then (if i.val < 5 then c536 else c537) else (if i.val < 7 then c538 else nilUp))) else (if i.val < 78 then (if i.val < 76 then (if i.val < 75 then c538 else c537) else (if i.val < 77 then c536 else c535)) else (if i.val < 80 then (if i.val < 79 then c534 else c533) else (if i.val < 81 then c522 else (if i.val < 82 then c523 else c524))))) else (if i.val < 92 then (if i.val < 87 then (if i.val < 85 then (if i.val < 84 then c525 else c526) else (if i.val < 86 then c527 else c528)) else (if i.val < 89 then (if i.val < 88 then c529 else c530) else (if i.val < 90 then c531 else c532))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then c531 else c530) else (if i.val < 95 then c529 else c528)) else (if i.val < 98 then (if i.val < 97 then c527 else c526) else (if i.val < 99 then c525 else (if i.val < 100 then c524 else c523))))))
def r81 (i : F) : Up := (if i.val < 84 then (if i.val < 75 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c505 else c516) else (if i.val < 3 then c517 else c518)) else (if i.val < 6 then (if i.val < 5 then c519 else c520) else (if i.val < 7 then c521 else nilUp))) else (if i.val < 79 then (if i.val < 77 then (if i.val < 76 then c521 else c520) else (if i.val < 78 then c519 else c518)) else (if i.val < 81 then (if i.val < 80 then c517 else c516) else (if i.val < 82 then c505 else (if i.val < 83 then c506 else c507))))) else (if i.val < 92 then (if i.val < 88 then (if i.val < 86 then (if i.val < 85 then c508 else c509) else (if i.val < 87 then c510 else c511)) else (if i.val < 90 then (if i.val < 89 then c512 else c513) else (if i.val < 91 then c514 else c515))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then c514 else c513) else (if i.val < 95 then c512 else c511)) else (if i.val < 98 then (if i.val < 97 then c510 else c509) else (if i.val < 99 then c508 else (if i.val < 100 then c507 else c506))))))
def r82 (i : F) : Up := (if i.val < 83 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c488 else c498) else (if i.val < 3 then c499 else c500)) else (if i.val < 6 then (if i.val < 5 then c501 else c502) else (if i.val < 7 then c503 else c504))) else (if i.val < 78 then (if i.val < 76 then (if i.val < 75 then nilUp else c504) else (if i.val < 77 then c503 else c502)) else (if i.val < 80 then (if i.val < 79 then c501 else c500) else (if i.val < 81 then c499 else (if i.val < 82 then c498 else c488))))) else (if i.val < 91 then (if i.val < 87 then (if i.val < 85 then (if i.val < 84 then c489 else c490) else (if i.val < 86 then c491 else c492)) else (if i.val < 89 then (if i.val < 88 then c493 else c494) else (if i.val < 90 then c495 else c496))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then c497 else c496) else (if i.val < 95 then c495 else c494)) else (if i.val < 98 then (if i.val < 97 then c493 else c492) else (if i.val < 99 then c491 else (if i.val < 100 then c490 else c489))))))
def r83 (i : F) : Up := (if i.val < 83 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c470 else c480) else (if i.val < 3 then c481 else c482)) else (if i.val < 6 then (if i.val < 5 then c483 else c484) else (if i.val < 7 then c485 else (if i.val < 8 then c486 else c487)))) else (if i.val < 78 then (if i.val < 76 then (if i.val < 75 then nilUp else c487) else (if i.val < 77 then c486 else c485)) else (if i.val < 80 then (if i.val < 79 then c484 else c483) else (if i.val < 81 then c482 else (if i.val < 82 then c481 else c480))))) else (if i.val < 92 then (if i.val < 87 then (if i.val < 85 then (if i.val < 84 then c470 else c471) else (if i.val < 86 then c472 else c473)) else (if i.val < 89 then (if i.val < 88 then c474 else c475) else (if i.val < 90 then c476 else (if i.val < 91 then c477 else c478)))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then c479 else c478) else (if i.val < 95 then c477 else c476)) else (if i.val < 98 then (if i.val < 97 then c475 else c474) else (if i.val < 99 then c473 else (if i.val < 100 then c472 else c471))))))
def r84 (i : F) : Up := (if i.val < 83 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c453 else c462) else (if i.val < 3 then c463 else c464)) else (if i.val < 6 then (if i.val < 5 then c465 else c466) else (if i.val < 7 then c467 else c468))) else (if i.val < 78 then (if i.val < 76 then (if i.val < 9 then c469 else nilUp) else (if i.val < 77 then c469 else c468)) else (if i.val < 80 then (if i.val < 79 then c467 else c466) else (if i.val < 81 then c465 else (if i.val < 82 then c464 else c463))))) else (if i.val < 91 then (if i.val < 87 then (if i.val < 85 then (if i.val < 84 then c462 else c453) else (if i.val < 86 then c454 else c455)) else (if i.val < 89 then (if i.val < 88 then c456 else c457) else (if i.val < 90 then c458 else c459))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 92 then c460 else c461) else (if i.val < 95 then c460 else c459)) else (if i.val < 98 then (if i.val < 97 then c458 else c457) else (if i.val < 99 then c456 else (if i.val < 100 then c455 else c454))))))
def r85 (i : F) : Up := (if i.val < 83 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c435 else c444) else (if i.val < 3 then c445 else c446)) else (if i.val < 6 then (if i.val < 5 then c447 else c448) else (if i.val < 7 then c449 else (if i.val < 8 then c450 else c451)))) else (if i.val < 78 then (if i.val < 76 then (if i.val < 10 then c452 else nilUp) else (if i.val < 77 then c452 else c451)) else (if i.val < 80 then (if i.val < 79 then c450 else c449) else (if i.val < 81 then c448 else (if i.val < 82 then c447 else c446))))) else (if i.val < 92 then (if i.val < 87 then (if i.val < 85 then (if i.val < 84 then c445 else c444) else (if i.val < 86 then c435 else c436)) else (if i.val < 89 then (if i.val < 88 then c437 else c438) else (if i.val < 90 then c439 else (if i.val < 91 then c440 else c441)))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then c442 else c443) else (if i.val < 95 then c442 else c441)) else (if i.val < 98 then (if i.val < 97 then c440 else c439) else (if i.val < 99 then c438 else (if i.val < 100 then c437 else c436))))))
def r86 (i : F) : Up := (if i.val < 83 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c418 else c426) else (if i.val < 3 then c427 else c428)) else (if i.val < 6 then (if i.val < 5 then c429 else c430) else (if i.val < 7 then c431 else c432))) else (if i.val < 78 then (if i.val < 10 then (if i.val < 9 then c433 else c434) else (if i.val < 77 then nilUp else c434)) else (if i.val < 80 then (if i.val < 79 then c433 else c432) else (if i.val < 81 then c431 else (if i.val < 82 then c430 else c429))))) else (if i.val < 91 then (if i.val < 87 then (if i.val < 85 then (if i.val < 84 then c428 else c427) else (if i.val < 86 then c426 else c418)) else (if i.val < 89 then (if i.val < 88 then c419 else c420) else (if i.val < 90 then c421 else c422))) else (if i.val < 96 then (if i.val < 93 then (if i.val < 92 then c423 else c424) else (if i.val < 95 then c425 else c424)) else (if i.val < 98 then (if i.val < 97 then c423 else c422) else (if i.val < 99 then c421 else (if i.val < 100 then c420 else c419))))))
def r87 (i : F) : Up := (if i.val < 83 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c400 else c408) else (if i.val < 3 then c409 else c410)) else (if i.val < 6 then (if i.val < 5 then c411 else c412) else (if i.val < 7 then c413 else (if i.val < 8 then c414 else c415)))) else (if i.val < 78 then (if i.val < 11 then (if i.val < 10 then c416 else c417) else (if i.val < 77 then nilUp else c417)) else (if i.val < 80 then (if i.val < 79 then c416 else c415) else (if i.val < 81 then c414 else (if i.val < 82 then c413 else c412))))) else (if i.val < 92 then (if i.val < 87 then (if i.val < 85 then (if i.val < 84 then c411 else c410) else (if i.val < 86 then c409 else c408)) else (if i.val < 89 then (if i.val < 88 then c400 else c401) else (if i.val < 90 then c402 else (if i.val < 91 then c403 else c404)))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then c405 else c406) else (if i.val < 95 then c407 else c406)) else (if i.val < 98 then (if i.val < 97 then c405 else c404) else (if i.val < 99 then c403 else (if i.val < 100 then c402 else c401))))))
def r88 (i : F) : Up := (if i.val < 82 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c382 else c389) else (if i.val < 3 then c390 else c391)) else (if i.val < 6 then (if i.val < 5 then c392 else c393) else (if i.val < 7 then c394 else (if i.val < 8 then c395 else c396)))) else (if i.val < 77 then (if i.val < 11 then (if i.val < 10 then c397 else c398) else (if i.val < 12 then c399 else nilUp)) else (if i.val < 79 then (if i.val < 78 then c399 else c398) else (if i.val < 80 then c397 else (if i.val < 81 then c396 else c395))))) else (if i.val < 91 then (if i.val < 86 then (if i.val < 84 then (if i.val < 83 then c394 else c393) else (if i.val < 85 then c392 else c391)) else (if i.val < 88 then (if i.val < 87 then c390 else c389) else (if i.val < 89 then c382 else (if i.val < 90 then c383 else c384)))) else (if i.val < 96 then (if i.val < 93 then (if i.val < 92 then c385 else c386) else (if i.val < 94 then c387 else c388)) else (if i.val < 98 then (if i.val < 97 then c387 else c386) else (if i.val < 99 then c385 else (if i.val < 100 then c384 else c383))))))
def r89 (i : F) : Up := (if i.val < 83 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c364 else c371) else (if i.val < 3 then c372 else c373)) else (if i.val < 6 then (if i.val < 5 then c374 else c375) else (if i.val < 7 then c376 else (if i.val < 8 then c377 else c378)))) else (if i.val < 78 then (if i.val < 11 then (if i.val < 10 then c379 else c380) else (if i.val < 12 then c381 else nilUp)) else (if i.val < 80 then (if i.val < 79 then c381 else c380) else (if i.val < 81 then c379 else (if i.val < 82 then c378 else c377))))) else (if i.val < 92 then (if i.val < 87 then (if i.val < 85 then (if i.val < 84 then c376 else c375) else (if i.val < 86 then c374 else c373)) else (if i.val < 89 then (if i.val < 88 then c372 else c371) else (if i.val < 90 then c364 else (if i.val < 91 then c365 else c366)))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then c367 else c368) else (if i.val < 95 then c369 else c370)) else (if i.val < 98 then (if i.val < 97 then c369 else c368) else (if i.val < 99 then c367 else (if i.val < 100 then c366 else c365))))))
def r90 (i : F) : Up := (if i.val < 82 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c346 else c352) else (if i.val < 3 then c353 else c354)) else (if i.val < 6 then (if i.val < 5 then c355 else c356) else (if i.val < 7 then c357 else (if i.val < 8 then c358 else c359)))) else (if i.val < 13 then (if i.val < 11 then (if i.val < 10 then c360 else c361) else (if i.val < 12 then c362 else c363)) else (if i.val < 79 then (if i.val < 78 then nilUp else c363) else (if i.val < 80 then c362 else (if i.val < 81 then c361 else c360))))) else (if i.val < 91 then (if i.val < 86 then (if i.val < 84 then (if i.val < 83 then c359 else c358) else (if i.val < 85 then c357 else c356)) else (if i.val < 88 then (if i.val < 87 then c355 else c354) else (if i.val < 89 then c353 else (if i.val < 90 then c352 else c346)))) else (if i.val < 95 then (if i.val < 93 then (if i.val < 92 then c347 else c348) else (if i.val < 94 then c349 else c350)) else (if i.val < 98 then (if i.val < 97 then c351 else c350) else (if i.val < 99 then c349 else (if i.val < 100 then c348 else c347))))))
def r91 (i : F) : Up := (if i.val < 83 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c328 else c334) else (if i.val < 3 then c335 else c336)) else (if i.val < 6 then (if i.val < 5 then c337 else c338) else (if i.val < 7 then c339 else (if i.val < 8 then c340 else c341)))) else (if i.val < 13 then (if i.val < 11 then (if i.val < 10 then c342 else c343) else (if i.val < 12 then c344 else c345)) else (if i.val < 80 then (if i.val < 79 then nilUp else c345) else (if i.val < 81 then c344 else (if i.val < 82 then c343 else c342))))) else (if i.val < 92 then (if i.val < 87 then (if i.val < 85 then (if i.val < 84 then c341 else c340) else (if i.val < 86 then c339 else c338)) else (if i.val < 89 then (if i.val < 88 then c337 else c336) else (if i.val < 90 then c335 else (if i.val < 91 then c334 else c328)))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then c329 else c330) else (if i.val < 95 then c331 else c332)) else (if i.val < 98 then (if i.val < 97 then c333 else c332) else (if i.val < 99 then c331 else (if i.val < 100 then c330 else c329))))))
def r92 (i : F) : Up := (if i.val < 82 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c310 else c315) else (if i.val < 3 then c316 else c317)) else (if i.val < 6 then (if i.val < 5 then c318 else c319) else (if i.val < 7 then c320 else (if i.val < 8 then c321 else c322)))) else (if i.val < 13 then (if i.val < 11 then (if i.val < 10 then c323 else c324) else (if i.val < 12 then c325 else c326)) else (if i.val < 79 then (if i.val < 14 then c327 else nilUp) else (if i.val < 80 then c327 else (if i.val < 81 then c326 else c325))))) else (if i.val < 91 then (if i.val < 86 then (if i.val < 84 then (if i.val < 83 then c324 else c323) else (if i.val < 85 then c322 else c321)) else (if i.val < 88 then (if i.val < 87 then c320 else c319) else (if i.val < 89 then c318 else (if i.val < 90 then c317 else c316)))) else (if i.val < 95 then (if i.val < 93 then (if i.val < 92 then c315 else c310) else (if i.val < 94 then c311 else c312)) else (if i.val < 98 then (if i.val < 96 then c313 else c314) else (if i.val < 99 then c313 else (if i.val < 100 then c312 else c311))))))
def r93 (i : F) : Up := (if i.val < 83 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c292 else c297) else (if i.val < 3 then c298 else c299)) else (if i.val < 6 then (if i.val < 5 then c300 else c301) else (if i.val < 7 then c302 else (if i.val < 8 then c303 else c304)))) else (if i.val < 13 then (if i.val < 11 then (if i.val < 10 then c305 else c306) else (if i.val < 12 then c307 else c308)) else (if i.val < 80 then (if i.val < 14 then c309 else nilUp) else (if i.val < 81 then c309 else (if i.val < 82 then c308 else c307))))) else (if i.val < 92 then (if i.val < 87 then (if i.val < 85 then (if i.val < 84 then c306 else c305) else (if i.val < 86 then c304 else c303)) else (if i.val < 89 then (if i.val < 88 then c302 else c301) else (if i.val < 90 then c300 else (if i.val < 91 then c299 else c298)))) else (if i.val < 96 then (if i.val < 94 then (if i.val < 93 then c297 else c292) else (if i.val < 95 then c293 else c294)) else (if i.val < 98 then (if i.val < 97 then c295 else c296) else (if i.val < 99 then c295 else (if i.val < 100 then c294 else c293))))))
def r94 (i : F) : Up := (if i.val < 82 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c274 else c278) else (if i.val < 3 then c279 else c280)) else (if i.val < 6 then (if i.val < 5 then c281 else c282) else (if i.val < 7 then c283 else (if i.val < 8 then c284 else c285)))) else (if i.val < 13 then (if i.val < 11 then (if i.val < 10 then c286 else c287) else (if i.val < 12 then c288 else c289)) else (if i.val < 15 then (if i.val < 14 then c290 else c291) else (if i.val < 80 then nilUp else (if i.val < 81 then c291 else c290))))) else (if i.val < 91 then (if i.val < 86 then (if i.val < 84 then (if i.val < 83 then c289 else c288) else (if i.val < 85 then c287 else c286)) else (if i.val < 88 then (if i.val < 87 then c285 else c284) else (if i.val < 89 then c283 else (if i.val < 90 then c282 else c281)))) else (if i.val < 95 then (if i.val < 93 then (if i.val < 92 then c280 else c279) else (if i.val < 94 then c278 else c274)) else (if i.val < 97 then (if i.val < 96 then c275 else c276) else (if i.val < 99 then c277 else (if i.val < 100 then c276 else c275))))))
def r95 (i : F) : Up := (if i.val < 82 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c255 else c259) else (if i.val < 3 then c260 else c261)) else (if i.val < 6 then (if i.val < 5 then c262 else c263) else (if i.val < 7 then c264 else (if i.val < 8 then c265 else c266)))) else (if i.val < 14 then (if i.val < 11 then (if i.val < 10 then c267 else c268) else (if i.val < 12 then c269 else (if i.val < 13 then c270 else c271))) else (if i.val < 16 then (if i.val < 15 then c272 else c273) else (if i.val < 80 then nilUp else (if i.val < 81 then c273 else c272))))) else (if i.val < 91 then (if i.val < 86 then (if i.val < 84 then (if i.val < 83 then c271 else c270) else (if i.val < 85 then c269 else c268)) else (if i.val < 88 then (if i.val < 87 then c267 else c266) else (if i.val < 89 then c265 else (if i.val < 90 then c264 else c263)))) else (if i.val < 96 then (if i.val < 93 then (if i.val < 92 then c262 else c261) else (if i.val < 94 then c260 else (if i.val < 95 then c259 else c255))) else (if i.val < 98 then (if i.val < 97 then c256 else c257) else (if i.val < 99 then c258 else (if i.val < 100 then c257 else c256))))))
def r96 (i : F) : Up := (if i.val < 82 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c237 else c240) else (if i.val < 3 then c241 else c242)) else (if i.val < 6 then (if i.val < 5 then c243 else c244) else (if i.val < 7 then c245 else (if i.val < 8 then c246 else c247)))) else (if i.val < 13 then (if i.val < 11 then (if i.val < 10 then c248 else c249) else (if i.val < 12 then c250 else c251)) else (if i.val < 15 then (if i.val < 14 then c252 else c253) else (if i.val < 16 then c254 else (if i.val < 81 then nilUp else c254))))) else (if i.val < 91 then (if i.val < 86 then (if i.val < 84 then (if i.val < 83 then c253 else c252) else (if i.val < 85 then c251 else c250)) else (if i.val < 88 then (if i.val < 87 then c249 else c248) else (if i.val < 89 then c247 else (if i.val < 90 then c246 else c245)))) else (if i.val < 95 then (if i.val < 93 then (if i.val < 92 then c244 else c243) else (if i.val < 94 then c242 else c241)) else (if i.val < 97 then (if i.val < 96 then c240 else c237) else (if i.val < 98 then c238 else (if i.val < 100 then c239 else c238))))))
def r97 (i : F) : Up := (if i.val < 82 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c218 else c221) else (if i.val < 3 then c222 else c223)) else (if i.val < 6 then (if i.val < 5 then c224 else c225) else (if i.val < 7 then c226 else (if i.val < 8 then c227 else c228)))) else (if i.val < 14 then (if i.val < 11 then (if i.val < 10 then c229 else c230) else (if i.val < 12 then c231 else (if i.val < 13 then c232 else c233))) else (if i.val < 16 then (if i.val < 15 then c234 else c235) else (if i.val < 17 then c236 else (if i.val < 81 then nilUp else c236))))) else (if i.val < 91 then (if i.val < 86 then (if i.val < 84 then (if i.val < 83 then c235 else c234) else (if i.val < 85 then c233 else c232)) else (if i.val < 88 then (if i.val < 87 then c231 else c230) else (if i.val < 89 then c229 else (if i.val < 90 then c228 else c227)))) else (if i.val < 96 then (if i.val < 93 then (if i.val < 92 then c226 else c225) else (if i.val < 94 then c224 else (if i.val < 95 then c223 else c222))) else (if i.val < 98 then (if i.val < 97 then c221 else c218) else (if i.val < 99 then c219 else (if i.val < 100 then c220 else c219))))))
def r98 (i : F) : Up := (if i.val < 82 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c200 else c202) else (if i.val < 3 then c203 else c204)) else (if i.val < 6 then (if i.val < 5 then c205 else c206) else (if i.val < 7 then c207 else (if i.val < 8 then c208 else c209)))) else (if i.val < 13 then (if i.val < 11 then (if i.val < 10 then c210 else c211) else (if i.val < 12 then c212 else c213)) else (if i.val < 15 then (if i.val < 14 then c214 else c215) else (if i.val < 16 then c216 else (if i.val < 17 then c217 else nilUp))))) else (if i.val < 91 then (if i.val < 86 then (if i.val < 84 then (if i.val < 83 then c217 else c216) else (if i.val < 85 then c215 else c214)) else (if i.val < 88 then (if i.val < 87 then c213 else c212) else (if i.val < 89 then c211 else (if i.val < 90 then c210 else c209)))) else (if i.val < 95 then (if i.val < 93 then (if i.val < 92 then c208 else c207) else (if i.val < 94 then c206 else c205)) else (if i.val < 97 then (if i.val < 96 then c204 else c203) else (if i.val < 98 then c202 else (if i.val < 99 then c200 else c201))))))
def r99 (i : F) : Up := (if i.val < 82 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c181 else c183) else (if i.val < 3 then c184 else c185)) else (if i.val < 6 then (if i.val < 5 then c186 else c187) else (if i.val < 7 then c188 else (if i.val < 8 then c189 else c190)))) else (if i.val < 14 then (if i.val < 11 then (if i.val < 10 then c191 else c192) else (if i.val < 12 then c193 else (if i.val < 13 then c194 else c195))) else (if i.val < 16 then (if i.val < 15 then c196 else c197) else (if i.val < 17 then c198 else (if i.val < 18 then c199 else nilUp))))) else (if i.val < 91 then (if i.val < 86 then (if i.val < 84 then (if i.val < 83 then c199 else c198) else (if i.val < 85 then c197 else c196)) else (if i.val < 88 then (if i.val < 87 then c195 else c194) else (if i.val < 89 then c193 else (if i.val < 90 then c192 else c191)))) else (if i.val < 96 then (if i.val < 93 then (if i.val < 92 then c190 else c189) else (if i.val < 94 then c188 else (if i.val < 95 then c187 else c186))) else (if i.val < 98 then (if i.val < 97 then c185 else c184) else (if i.val < 99 then c183 else (if i.val < 100 then c181 else c182))))))
def r100 (i : F) : Up := (if i.val < 18 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then c163 else c164) else (if i.val < 3 then c165 else c166)) else (if i.val < 6 then (if i.val < 5 then c167 else c168) else (if i.val < 7 then c169 else (if i.val < 8 then c170 else c171)))) else (if i.val < 13 then (if i.val < 11 then (if i.val < 10 then c172 else c173) else (if i.val < 12 then c174 else c175)) else (if i.val < 15 then (if i.val < 14 then c176 else c177) else (if i.val < 16 then c178 else (if i.val < 17 then c179 else c180))))) else (if i.val < 91 then (if i.val < 86 then (if i.val < 84 then (if i.val < 83 then nilUp else c180) else (if i.val < 85 then c179 else c178)) else (if i.val < 88 then (if i.val < 87 then c177 else c176) else (if i.val < 89 then c175 else (if i.val < 90 then c174 else c173)))) else (if i.val < 96 then (if i.val < 93 then (if i.val < 92 then c172 else c171) else (if i.val < 94 then c170 else (if i.val < 95 then c169 else c168))) else (if i.val < 98 then (if i.val < 97 then c167 else c166) else (if i.val < 99 then c165 else (if i.val < 100 then c164 else c163))))))
def ww (d i : F) : Up := (if d.val < 50 then (if d.val < 25 then (if d.val < 12 then (if d.val < 6 then (if d.val < 3 then (if d.val < 1 then r0 i else (if d.val < 2 then r1 i else r2 i)) else (if d.val < 4 then r3 i else (if d.val < 5 then r4 i else r5 i))) else (if d.val < 9 then (if d.val < 7 then r6 i else (if d.val < 8 then r7 i else r8 i)) else (if d.val < 10 then r9 i else (if d.val < 11 then r10 i else r11 i)))) else (if d.val < 18 then (if d.val < 15 then (if d.val < 13 then r12 i else (if d.val < 14 then r13 i else r14 i)) else (if d.val < 16 then r15 i else (if d.val < 17 then r16 i else r17 i))) else (if d.val < 21 then (if d.val < 19 then r18 i else (if d.val < 20 then r19 i else r20 i)) else (if d.val < 23 then (if d.val < 22 then r21 i else r22 i) else (if d.val < 24 then r23 i else r24 i))))) else (if d.val < 37 then (if d.val < 31 then (if d.val < 28 then (if d.val < 26 then r25 i else (if d.val < 27 then r26 i else r27 i)) else (if d.val < 29 then r28 i else (if d.val < 30 then r29 i else r30 i))) else (if d.val < 34 then (if d.val < 32 then r31 i else (if d.val < 33 then r32 i else r33 i)) else (if d.val < 35 then r34 i else (if d.val < 36 then r35 i else r36 i)))) else (if d.val < 43 then (if d.val < 40 then (if d.val < 38 then r37 i else (if d.val < 39 then r38 i else r39 i)) else (if d.val < 41 then r40 i else (if d.val < 42 then r41 i else r42 i))) else (if d.val < 46 then (if d.val < 44 then r43 i else (if d.val < 45 then r44 i else r45 i)) else (if d.val < 48 then (if d.val < 47 then r46 i else r47 i) else (if d.val < 49 then r48 i else r49 i)))))) else (if d.val < 75 then (if d.val < 62 then (if d.val < 56 then (if d.val < 53 then (if d.val < 51 then r50 i else (if d.val < 52 then r51 i else r52 i)) else (if d.val < 54 then r53 i else (if d.val < 55 then r54 i else r55 i))) else (if d.val < 59 then (if d.val < 57 then r56 i else (if d.val < 58 then r57 i else r58 i)) else (if d.val < 60 then r59 i else (if d.val < 61 then r60 i else r61 i)))) else (if d.val < 68 then (if d.val < 65 then (if d.val < 63 then r62 i else (if d.val < 64 then r63 i else r64 i)) else (if d.val < 66 then r65 i else (if d.val < 67 then r66 i else r67 i))) else (if d.val < 71 then (if d.val < 69 then r68 i else (if d.val < 70 then r69 i else r70 i)) else (if d.val < 73 then (if d.val < 72 then r71 i else r72 i) else (if d.val < 74 then r73 i else r74 i))))) else (if d.val < 88 then (if d.val < 81 then (if d.val < 78 then (if d.val < 76 then r75 i else (if d.val < 77 then r76 i else r77 i)) else (if d.val < 79 then r78 i else (if d.val < 80 then r79 i else r80 i))) else (if d.val < 84 then (if d.val < 82 then r81 i else (if d.val < 83 then r82 i else r83 i)) else (if d.val < 86 then (if d.val < 85 then r84 i else r85 i) else (if d.val < 87 then r86 i else r87 i)))) else (if d.val < 94 then (if d.val < 91 then (if d.val < 89 then r88 i else (if d.val < 90 then r89 i else r90 i)) else (if d.val < 92 then r91 i else (if d.val < 93 then r92 i else r93 i))) else (if d.val < 97 then (if d.val < 95 then r94 i else (if d.val < 96 then r95 i else r96 i)) else (if d.val < 99 then (if d.val < 98 then r97 i else r98 i) else (if d.val < 100 then r99 i else r100 i)))))))
def total := c0
def cap := c1
end Advance

/-! ### Rows -/
namespace Advance
open Finset
def rowCert (d : F) := (∑ i, (ww d i).x) = (md d).x ∧
  ∀ i, test (ww d i) (md d) (qx i) (qx (i-d)) (rx (i+(i-d))) total cap = true
instance (d : F) : Decidable (rowCert d) := by unfold rowCert; infer_instance
theorem sums : 0 < total.x ∧ 0 < cap.x ∧ (∑ d, (md d).x) = total.x ∧
    (∑ i, (qx i).x) ≤ cap.x ∧ (∑ i, (rx i).x) ≤ cap.x := by decide +kernel

theorem row0 : rowCert 0 := by decide +kernel
theorem row1 : rowCert 1 := by decide +kernel
theorem row2 : rowCert 2 := by decide +kernel
theorem row3 : rowCert 3 := by decide +kernel
theorem row4 : rowCert 4 := by decide +kernel
theorem row5 : rowCert 5 := by decide +kernel
theorem row6 : rowCert 6 := by decide +kernel
theorem row7 : rowCert 7 := by decide +kernel
theorem row8 : rowCert 8 := by decide +kernel
theorem row9 : rowCert 9 := by decide +kernel
theorem row10 : rowCert 10 := by decide +kernel
theorem row11 : rowCert 11 := by decide +kernel
theorem row12 : rowCert 12 := by decide +kernel
theorem row13 : rowCert 13 := by decide +kernel
theorem row14 : rowCert 14 := by decide +kernel
theorem row15 : rowCert 15 := by decide +kernel
theorem row16 : rowCert 16 := by decide +kernel
theorem row17 : rowCert 17 := by decide +kernel
theorem row18 : rowCert 18 := by decide +kernel
theorem row19 : rowCert 19 := by decide +kernel
theorem row20 : rowCert 20 := by decide +kernel
theorem row21 : rowCert 21 := by decide +kernel
theorem row22 : rowCert 22 := by decide +kernel
theorem row23 : rowCert 23 := by decide +kernel
theorem row24 : rowCert 24 := by decide +kernel
theorem row25 : rowCert 25 := by decide +kernel
theorem row26 : rowCert 26 := by decide +kernel
theorem row27 : rowCert 27 := by decide +kernel
theorem row28 : rowCert 28 := by decide +kernel
theorem row29 : rowCert 29 := by decide +kernel
theorem row30 : rowCert 30 := by decide +kernel
theorem row31 : rowCert 31 := by decide +kernel
theorem row32 : rowCert 32 := by decide +kernel
theorem row33 : rowCert 33 := by decide +kernel
theorem row34 : rowCert 34 := by decide +kernel
theorem row35 : rowCert 35 := by decide +kernel
theorem row36 : rowCert 36 := by decide +kernel
theorem row37 : rowCert 37 := by decide +kernel
theorem row38 : rowCert 38 := by decide +kernel
theorem row39 : rowCert 39 := by decide +kernel
theorem row40 : rowCert 40 := by decide +kernel
theorem row41 : rowCert 41 := by decide +kernel
theorem row42 : rowCert 42 := by decide +kernel
theorem row43 : rowCert 43 := by decide +kernel
theorem row44 : rowCert 44 := by decide +kernel
theorem row45 : rowCert 45 := by decide +kernel
theorem row46 : rowCert 46 := by decide +kernel
theorem row47 : rowCert 47 := by decide +kernel
theorem row48 : rowCert 48 := by decide +kernel
theorem row49 : rowCert 49 := by decide +kernel
theorem row50 : rowCert 50 := by decide +kernel
theorem row51 : rowCert 51 := by decide +kernel
theorem row52 : rowCert 52 := by decide +kernel
theorem row53 : rowCert 53 := by decide +kernel
theorem row54 : rowCert 54 := by decide +kernel
theorem row55 : rowCert 55 := by decide +kernel
theorem row56 : rowCert 56 := by decide +kernel
theorem row57 : rowCert 57 := by decide +kernel
theorem row58 : rowCert 58 := by decide +kernel
theorem row59 : rowCert 59 := by decide +kernel
theorem row60 : rowCert 60 := by decide +kernel
theorem row61 : rowCert 61 := by decide +kernel
theorem row62 : rowCert 62 := by decide +kernel
theorem row63 : rowCert 63 := by decide +kernel
theorem row64 : rowCert 64 := by decide +kernel
theorem row65 : rowCert 65 := by decide +kernel
theorem row66 : rowCert 66 := by decide +kernel
theorem row67 : rowCert 67 := by decide +kernel
theorem row68 : rowCert 68 := by decide +kernel
theorem row69 : rowCert 69 := by decide +kernel
theorem row70 : rowCert 70 := by decide +kernel
theorem row71 : rowCert 71 := by decide +kernel
theorem row72 : rowCert 72 := by decide +kernel
theorem row73 : rowCert 73 := by decide +kernel
theorem row74 : rowCert 74 := by decide +kernel
theorem row75 : rowCert 75 := by decide +kernel
theorem row76 : rowCert 76 := by decide +kernel
theorem row77 : rowCert 77 := by decide +kernel
theorem row78 : rowCert 78 := by decide +kernel
theorem row79 : rowCert 79 := by decide +kernel
theorem row80 : rowCert 80 := by decide +kernel
theorem row81 : rowCert 81 := by decide +kernel
theorem row82 : rowCert 82 := by decide +kernel
theorem row83 : rowCert 83 := by decide +kernel
theorem row84 : rowCert 84 := by decide +kernel
theorem row85 : rowCert 85 := by decide +kernel
theorem row86 : rowCert 86 := by decide +kernel
theorem row87 : rowCert 87 := by decide +kernel
theorem row88 : rowCert 88 := by decide +kernel
theorem row89 : rowCert 89 := by decide +kernel
theorem row90 : rowCert 90 := by decide +kernel
theorem row91 : rowCert 91 := by decide +kernel
theorem row92 : rowCert 92 := by decide +kernel
theorem row93 : rowCert 93 := by decide +kernel
theorem row94 : rowCert 94 := by decide +kernel
theorem row95 : rowCert 95 := by decide +kernel
theorem row96 : rowCert 96 := by decide +kernel
theorem row97 : rowCert 97 := by decide +kernel
theorem row98 : rowCert 98 := by decide +kernel
theorem row99 : rowCert 99 := by decide +kernel
theorem row100 : rowCert 100 := by decide +kernel
theorem rows (d : F) : rowCert d := by
  have hh (k : ℕ) (hk : k < 101) : rowCert (k : F) := by
    by_cases h50 : k < 50
    ·
      by_cases h25 : k < 25
      ·
        by_cases h12 : k < 12
        ·
          by_cases h6 : k < 6
          ·
            by_cases h3 : k < 3
            ·
              by_cases h1 : k < 1
              ·
                have h : k = 0 := by omega
                subst k
                exact row0
              ·
                by_cases h2 : k < 2
                ·
                  have h : k = 1 := by omega
                  subst k
                  exact row1
                ·
                  have h : k = 2 := by omega
                  subst k
                  exact row2
            ·
              by_cases h4 : k < 4
              ·
                have h : k = 3 := by omega
                subst k
                exact row3
              ·
                by_cases h5 : k < 5
                ·
                  have h : k = 4 := by omega
                  subst k
                  exact row4
                ·
                  have h : k = 5 := by omega
                  subst k
                  exact row5
          ·
            by_cases h9 : k < 9
            ·
              by_cases h7 : k < 7
              ·
                have h : k = 6 := by omega
                subst k
                exact row6
              ·
                by_cases h8 : k < 8
                ·
                  have h : k = 7 := by omega
                  subst k
                  exact row7
                ·
                  have h : k = 8 := by omega
                  subst k
                  exact row8
            ·
              by_cases h10 : k < 10
              ·
                have h : k = 9 := by omega
                subst k
                exact row9
              ·
                by_cases h11 : k < 11
                ·
                  have h : k = 10 := by omega
                  subst k
                  exact row10
                ·
                  have h : k = 11 := by omega
                  subst k
                  exact row11
        ·
          by_cases h18 : k < 18
          ·
            by_cases h15 : k < 15
            ·
              by_cases h13 : k < 13
              ·
                have h : k = 12 := by omega
                subst k
                exact row12
              ·
                by_cases h14 : k < 14
                ·
                  have h : k = 13 := by omega
                  subst k
                  exact row13
                ·
                  have h : k = 14 := by omega
                  subst k
                  exact row14
            ·
              by_cases h16 : k < 16
              ·
                have h : k = 15 := by omega
                subst k
                exact row15
              ·
                by_cases h17 : k < 17
                ·
                  have h : k = 16 := by omega
                  subst k
                  exact row16
                ·
                  have h : k = 17 := by omega
                  subst k
                  exact row17
          ·
            by_cases h21 : k < 21
            ·
              by_cases h19 : k < 19
              ·
                have h : k = 18 := by omega
                subst k
                exact row18
              ·
                by_cases h20 : k < 20
                ·
                  have h : k = 19 := by omega
                  subst k
                  exact row19
                ·
                  have h : k = 20 := by omega
                  subst k
                  exact row20
            ·
              by_cases h23 : k < 23
              ·
                by_cases h22 : k < 22
                ·
                  have h : k = 21 := by omega
                  subst k
                  exact row21
                ·
                  have h : k = 22 := by omega
                  subst k
                  exact row22
              ·
                by_cases h24 : k < 24
                ·
                  have h : k = 23 := by omega
                  subst k
                  exact row23
                ·
                  have h : k = 24 := by omega
                  subst k
                  exact row24
      ·
        by_cases h37 : k < 37
        ·
          by_cases h31 : k < 31
          ·
            by_cases h28 : k < 28
            ·
              by_cases h26 : k < 26
              ·
                have h : k = 25 := by omega
                subst k
                exact row25
              ·
                by_cases h27 : k < 27
                ·
                  have h : k = 26 := by omega
                  subst k
                  exact row26
                ·
                  have h : k = 27 := by omega
                  subst k
                  exact row27
            ·
              by_cases h29 : k < 29
              ·
                have h : k = 28 := by omega
                subst k
                exact row28
              ·
                by_cases h30 : k < 30
                ·
                  have h : k = 29 := by omega
                  subst k
                  exact row29
                ·
                  have h : k = 30 := by omega
                  subst k
                  exact row30
          ·
            by_cases h34 : k < 34
            ·
              by_cases h32 : k < 32
              ·
                have h : k = 31 := by omega
                subst k
                exact row31
              ·
                by_cases h33 : k < 33
                ·
                  have h : k = 32 := by omega
                  subst k
                  exact row32
                ·
                  have h : k = 33 := by omega
                  subst k
                  exact row33
            ·
              by_cases h35 : k < 35
              ·
                have h : k = 34 := by omega
                subst k
                exact row34
              ·
                by_cases h36 : k < 36
                ·
                  have h : k = 35 := by omega
                  subst k
                  exact row35
                ·
                  have h : k = 36 := by omega
                  subst k
                  exact row36
        ·
          by_cases h43 : k < 43
          ·
            by_cases h40 : k < 40
            ·
              by_cases h38 : k < 38
              ·
                have h : k = 37 := by omega
                subst k
                exact row37
              ·
                by_cases h39 : k < 39
                ·
                  have h : k = 38 := by omega
                  subst k
                  exact row38
                ·
                  have h : k = 39 := by omega
                  subst k
                  exact row39
            ·
              by_cases h41 : k < 41
              ·
                have h : k = 40 := by omega
                subst k
                exact row40
              ·
                by_cases h42 : k < 42
                ·
                  have h : k = 41 := by omega
                  subst k
                  exact row41
                ·
                  have h : k = 42 := by omega
                  subst k
                  exact row42
          ·
            by_cases h46 : k < 46
            ·
              by_cases h44 : k < 44
              ·
                have h : k = 43 := by omega
                subst k
                exact row43
              ·
                by_cases h45 : k < 45
                ·
                  have h : k = 44 := by omega
                  subst k
                  exact row44
                ·
                  have h : k = 45 := by omega
                  subst k
                  exact row45
            ·
              by_cases h48 : k < 48
              ·
                by_cases h47 : k < 47
                ·
                  have h : k = 46 := by omega
                  subst k
                  exact row46
                ·
                  have h : k = 47 := by omega
                  subst k
                  exact row47
              ·
                by_cases h49 : k < 49
                ·
                  have h : k = 48 := by omega
                  subst k
                  exact row48
                ·
                  have h : k = 49 := by omega
                  subst k
                  exact row49
    ·
      by_cases h75 : k < 75
      ·
        by_cases h62 : k < 62
        ·
          by_cases h56 : k < 56
          ·
            by_cases h53 : k < 53
            ·
              by_cases h51 : k < 51
              ·
                have h : k = 50 := by omega
                subst k
                exact row50
              ·
                by_cases h52 : k < 52
                ·
                  have h : k = 51 := by omega
                  subst k
                  exact row51
                ·
                  have h : k = 52 := by omega
                  subst k
                  exact row52
            ·
              by_cases h54 : k < 54
              ·
                have h : k = 53 := by omega
                subst k
                exact row53
              ·
                by_cases h55 : k < 55
                ·
                  have h : k = 54 := by omega
                  subst k
                  exact row54
                ·
                  have h : k = 55 := by omega
                  subst k
                  exact row55
          ·
            by_cases h59 : k < 59
            ·
              by_cases h57 : k < 57
              ·
                have h : k = 56 := by omega
                subst k
                exact row56
              ·
                by_cases h58 : k < 58
                ·
                  have h : k = 57 := by omega
                  subst k
                  exact row57
                ·
                  have h : k = 58 := by omega
                  subst k
                  exact row58
            ·
              by_cases h60 : k < 60
              ·
                have h : k = 59 := by omega
                subst k
                exact row59
              ·
                by_cases h61 : k < 61
                ·
                  have h : k = 60 := by omega
                  subst k
                  exact row60
                ·
                  have h : k = 61 := by omega
                  subst k
                  exact row61
        ·
          by_cases h68 : k < 68
          ·
            by_cases h65 : k < 65
            ·
              by_cases h63 : k < 63
              ·
                have h : k = 62 := by omega
                subst k
                exact row62
              ·
                by_cases h64 : k < 64
                ·
                  have h : k = 63 := by omega
                  subst k
                  exact row63
                ·
                  have h : k = 64 := by omega
                  subst k
                  exact row64
            ·
              by_cases h66 : k < 66
              ·
                have h : k = 65 := by omega
                subst k
                exact row65
              ·
                by_cases h67 : k < 67
                ·
                  have h : k = 66 := by omega
                  subst k
                  exact row66
                ·
                  have h : k = 67 := by omega
                  subst k
                  exact row67
          ·
            by_cases h71 : k < 71
            ·
              by_cases h69 : k < 69
              ·
                have h : k = 68 := by omega
                subst k
                exact row68
              ·
                by_cases h70 : k < 70
                ·
                  have h : k = 69 := by omega
                  subst k
                  exact row69
                ·
                  have h : k = 70 := by omega
                  subst k
                  exact row70
            ·
              by_cases h73 : k < 73
              ·
                by_cases h72 : k < 72
                ·
                  have h : k = 71 := by omega
                  subst k
                  exact row71
                ·
                  have h : k = 72 := by omega
                  subst k
                  exact row72
              ·
                by_cases h74 : k < 74
                ·
                  have h : k = 73 := by omega
                  subst k
                  exact row73
                ·
                  have h : k = 74 := by omega
                  subst k
                  exact row74
      ·
        by_cases h88 : k < 88
        ·
          by_cases h81 : k < 81
          ·
            by_cases h78 : k < 78
            ·
              by_cases h76 : k < 76
              ·
                have h : k = 75 := by omega
                subst k
                exact row75
              ·
                by_cases h77 : k < 77
                ·
                  have h : k = 76 := by omega
                  subst k
                  exact row76
                ·
                  have h : k = 77 := by omega
                  subst k
                  exact row77
            ·
              by_cases h79 : k < 79
              ·
                have h : k = 78 := by omega
                subst k
                exact row78
              ·
                by_cases h80 : k < 80
                ·
                  have h : k = 79 := by omega
                  subst k
                  exact row79
                ·
                  have h : k = 80 := by omega
                  subst k
                  exact row80
          ·
            by_cases h84 : k < 84
            ·
              by_cases h82 : k < 82
              ·
                have h : k = 81 := by omega
                subst k
                exact row81
              ·
                by_cases h83 : k < 83
                ·
                  have h : k = 82 := by omega
                  subst k
                  exact row82
                ·
                  have h : k = 83 := by omega
                  subst k
                  exact row83
            ·
              by_cases h86 : k < 86
              ·
                by_cases h85 : k < 85
                ·
                  have h : k = 84 := by omega
                  subst k
                  exact row84
                ·
                  have h : k = 85 := by omega
                  subst k
                  exact row85
              ·
                by_cases h87 : k < 87
                ·
                  have h : k = 86 := by omega
                  subst k
                  exact row86
                ·
                  have h : k = 87 := by omega
                  subst k
                  exact row87
        ·
          by_cases h94 : k < 94
          ·
            by_cases h91 : k < 91
            ·
              by_cases h89 : k < 89
              ·
                have h : k = 88 := by omega
                subst k
                exact row88
              ·
                by_cases h90 : k < 90
                ·
                  have h : k = 89 := by omega
                  subst k
                  exact row89
                ·
                  have h : k = 90 := by omega
                  subst k
                  exact row90
            ·
              by_cases h92 : k < 92
              ·
                have h : k = 91 := by omega
                subst k
                exact row91
              ·
                by_cases h93 : k < 93
                ·
                  have h : k = 92 := by omega
                  subst k
                  exact row92
                ·
                  have h : k = 93 := by omega
                  subst k
                  exact row93
          ·
            by_cases h97 : k < 97
            ·
              by_cases h95 : k < 95
              ·
                have h : k = 94 := by omega
                subst k
                exact row94
              ·
                by_cases h96 : k < 96
                ·
                  have h : k = 95 := by omega
                  subst k
                  exact row95
                ·
                  have h : k = 96 := by omega
                  subst k
                  exact row96
            ·
              by_cases h99 : k < 99
              ·
                by_cases h98 : k < 98
                ·
                  have h : k = 97 := by omega
                  subst k
                  exact row97
                ·
                  have h : k = 98 := by omega
                  subst k
                  exact row98
              ·
                by_cases h100 : k < 100
                ·
                  have h : k = 99 := by omega
                  subst k
                  exact row99
                ·
                  have h : k = 100 := by omega
                  subst k
                  exact row100
  simpa only [ZMod.natCast_zmod_val] using hh d.val (ZMod.val_lt d)
end Advance

/-! ### FullStrong -/
namespace Advance
open Finset
open IngletonScore (mult joint mi cmi)
theorem verified : Achieved target := by
  refine claim (2^110) rfl (fun a => (ww a.1 a.2).x) (fun d => (md d).x)
    (fun i => (qx i).x) (fun i => (rx i).x) total.x cap.x sums.1 ?_ ?_ sums.2.2.2.1 sums.2.2.2.2 ?_
  · rw [Fintype.sum_prod_type]
    exact (sum_congr rfl fun d _ => (rows d).1).trans sums.2.2.1
  · exact fun d => (rows d).1
  · rintro ⟨d,i⟩ h
    exact cert (w := ww d i) (m := md d) (x := qx i) (y := qx (i-d))
      (z := rx (i+(i-d))) (t := total) (s := cap) h sums.1 sums.2.1 ((rows d).2 i)
/-- Finite variables on a uniform square, with exactly uniform marginals,
    a bijective final pair, zero mutual information for that pair,
    the additive relation, and a strictly positive joint entropy. -/
theorem finite_strong :
    ∃ (m : ℕ) (A B C D : W m × W m → W m),
      ((∀ g : W m, mult A g = Fintype.card (W m) ∧ mult B g = Fintype.card (W m) ∧
        mult C g = Fintype.card (W m) ∧ mult D g = Fintype.card (W m)) ∧
       Function.Bijective (fun x => (C x,D x)) ∧ mi C D = 0 ∧
       ∀ x, A x + B x = C x + D x) ∧
      0 < joint A B C D ∧
      11168443207188818871 / 100000000000000000000 <
      (mi A B - cmi A B C - cmi A B D - mi C D) / joint A B C D := verified

theorem at_one_ninth : Achieved (1/9) := by
  obtain ⟨m,A,B,C,D,h,hj,hv⟩ := verified
  exact ⟨m,A,B,C,D,h,hj,lt_trans (by unfold target; norm_num) hv⟩
end Advance
