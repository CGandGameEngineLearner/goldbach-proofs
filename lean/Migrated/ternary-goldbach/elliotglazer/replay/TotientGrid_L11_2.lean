import Totient
import TotientGrid_L0_0
import TotientGrid_L10_2
import TotientGrid_L10_3
import TotientGrid_L10_4
import TotientGrid_L1_0
import TotientGrid_L5_14
import TotientGrid_L6_14
import TotientGrid_L7_9
import TotientGrid_L8_6
import TotientGrid_L8_7
import TotientGrid_L8_8
import TotientGrid_L9_4
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid255x257 : Covered 255 257 := pair cell255 cell256
theorem grid264x273 : Covered 264 273 := pair grid264x268 grid268x273
theorem grid273x282 : Covered 273 282 := pair grid273x277 grid277x282
theorem grid287x292 : Covered 287 292 := pair grid287x289 grid289x292
theorem grid292x301 : Covered 292 301 := pair grid292x296 grid296x301
theorem grid319x323 : Covered 319 323 := pair grid319x321 grid321x323
theorem grid332x337 : Covered 332 337 := pair grid332x334 grid334x337
theorem grid346x355 : Covered 346 355 := pair grid346x350 grid350x355
end GoldbachEnergy
