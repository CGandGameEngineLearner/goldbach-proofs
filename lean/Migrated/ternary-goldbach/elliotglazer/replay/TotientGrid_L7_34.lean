import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_68
import TotientGrid_L4_69
import TotientGrid_L5_54
import TotientGrid_L6_45
import TotientGrid_L6_46
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid954x956 : Covered 954 956 := pair cell954 cell955
theorem grid956x960 : Covered 956 960 := pair grid956x958 grid958x960
theorem grid962x965 : Covered 962 965 := pair cell962 grid963x965
theorem grid965x967 : Covered 965 967 := pair cell965 cell966
theorem cell968 : Covered 968 969 := singleton (i := 968) (by rw [show 2*968 = 1936 by decide, phi1936]; decide +kernel)
theorem grid974x976 : Covered 974 976 := pair cell974 cell975
theorem cell976 : Covered 976 977 := singleton (i := 976) (by rw [show 2*976 = 1952 by decide, phi1952]; decide +kernel)
theorem cell980 : Covered 980 981 := singleton (i := 980) (by rw [show 2*980 = 1960 by decide, phi1960]; decide +kernel)
end GoldbachEnergy
