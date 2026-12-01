import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L5_27
import TotientGrid_L5_54
import TotientGrid_L5_55
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell954 : Covered 954 955 := singleton (i := 954) (by rw [show 2*954 = 1908 by decide, phi1908]; decide +kernel)
theorem grid956x958 : Covered 956 958 := pair cell956 cell957
theorem grid963x965 : Covered 963 965 := pair cell963 cell964
theorem cell966 : Covered 966 967 := singleton (i := 966) (by rw [show 2*966 = 1932 by decide, phi1932]; decide +kernel)
theorem phi1936 : Nat.totient 1936 = 880 := step (p := 2) (m := 968) (by decide +kernel) (by decide) phi968 (by decide +kernel)
theorem grid969x971 : Covered 969 971 := pair cell969 cell970
theorem cell975 : Covered 975 976 := singleton (i := 975) (by rw [show 2*975 = 1950 by decide, phi1950]; decide +kernel)
theorem phi1952 : Nat.totient 1952 = 960 := step (p := 2) (m := 976) (by decide +kernel) (by decide) phi976 (by decide +kernel)
end GoldbachEnergy
