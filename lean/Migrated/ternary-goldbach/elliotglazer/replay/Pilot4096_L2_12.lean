module
public import LadderCheck
public import Pilot4096_L1_24
public import Pilot4096_L1_25
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a710 : Covers 99999690978305769477 99999694266515055617 := merge c3088 c3072 (by decide +kernel)
theorem a711 : Covers 99999687801078546437 99999691078634300417 := merge c3120 c3104 (by decide +kernel)
theorem a713 : Covers 99999684611603955717 99999687901407077377 := merge c3152 c3136 (by decide +kernel)
theorem a714 : Covers 99999681423094054917 99999684711932486657 := merge c3184 c3168 (by decide +kernel)
theorem a717 : Covers 99999678238065426437 99999681523422585857 := merge c3216 c3200 (by decide +kernel)
theorem a718 : Covers 99999675049555525637 99999678338393957377 := merge c3248 c3232 (by decide +kernel)
theorem a720 : Covers 99999671862345859077 99999675149884056577 := merge c3280 c3264 (by decide +kernel)
theorem a721 : Covers 99999668669389996037 99999671962674390017 := merge c3312 c3296 (by decide +kernel)
end Pilot4096
