import Totient
import TotientGrid_L0_0
import TotientGrid_L10_10
import TotientGrid_L10_9
import TotientGrid_L1_0
import TotientGrid_L5_41
import TotientGrid_L6_37
import TotientGrid_L7_25
import TotientGrid_L8_19
import TotientGrid_L8_20
import TotientGrid_L8_21
import TotientGrid_L9_14
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid718x723 : Covered 718 723 := pair grid718x720 grid720x723
theorem grid732x737 : Covered 732 737 := pair grid732x734 grid734x737
theorem grid737x746 : Covered 737 746 := pair grid737x741 grid741x746
theorem grid755x764 : Covered 755 764 := pair grid755x759 grid759x764
theorem cell768 : Covered 768 769 := singleton (i := 768) (by rw [show 2*768 = 1536 by decide, phi1536]; decide +kernel)
theorem grid773x782 : Covered 773 782 := pair grid773x777 grid777x782
theorem grid782x791 : Covered 782 791 := pair grid782x786 grid786x791
theorem grid798x801 : Covered 798 801 := pair cell798 grid799x801
end GoldbachEnergy
