import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase00
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase01
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase02
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase03
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase04
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase05
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase06
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase07
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase08
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase09
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase10
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase11
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase12
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase13
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase14
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase15
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase16
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase17
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase18
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase19
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase20
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase21
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase22
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase23
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase24
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase25
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase26
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase27
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase28
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase29
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase30
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCase31

namespace OA09Rank

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
theorem certified : ∀ k < 736, ¬ Bad (decode (family k)) := by
  intro k hk
  by_cases h16 : k < 368
  · by_cases h8 : k < 184
    · by_cases h4 : k < 92
      · by_cases h2 : k < 46
        · by_cases h1 : k < 23
          · exact batch00 k (by omega) (by omega)
          · exact batch01 k (by omega) (by omega)
        · by_cases h3 : k < 69
          · exact batch02 k (by omega) (by omega)
          · exact batch03 k (by omega) (by omega)
      · by_cases h6 : k < 138
        · by_cases h5 : k < 115
          · exact batch04 k (by omega) (by omega)
          · exact batch05 k (by omega) (by omega)
        · by_cases h7 : k < 161
          · exact batch06 k (by omega) (by omega)
          · exact batch07 k (by omega) (by omega)
    · by_cases h12 : k < 276
      · by_cases h10 : k < 230
        · by_cases h9 : k < 207
          · exact batch08 k (by omega) (by omega)
          · exact batch09 k (by omega) (by omega)
        · by_cases h11 : k < 253
          · exact batch10 k (by omega) (by omega)
          · exact batch11 k (by omega) (by omega)
      · by_cases h14 : k < 322
        · by_cases h13 : k < 299
          · exact batch12 k (by omega) (by omega)
          · exact batch13 k (by omega) (by omega)
        · by_cases h15 : k < 345
          · exact batch14 k (by omega) (by omega)
          · exact batch15 k (by omega) (by omega)
  · by_cases h24 : k < 552
    · by_cases h20 : k < 460
      · by_cases h18 : k < 414
        · by_cases h17 : k < 391
          · exact batch16 k (by omega) (by omega)
          · exact batch17 k (by omega) (by omega)
        · by_cases h19 : k < 437
          · exact batch18 k (by omega) (by omega)
          · exact batch19 k (by omega) (by omega)
      · by_cases h22 : k < 506
        · by_cases h21 : k < 483
          · exact batch20 k (by omega) (by omega)
          · exact batch21 k (by omega) (by omega)
        · by_cases h23 : k < 529
          · exact batch22 k (by omega) (by omega)
          · exact batch23 k (by omega) (by omega)
    · by_cases h28 : k < 644
      · by_cases h26 : k < 598
        · by_cases h25 : k < 575
          · exact batch24 k (by omega) (by omega)
          · exact batch25 k (by omega) (by omega)
        · by_cases h27 : k < 621
          · exact batch26 k (by omega) (by omega)
          · exact batch27 k (by omega) (by omega)
      · by_cases h30 : k < 690
        · by_cases h29 : k < 667
          · exact batch28 k (by omega) (by omega)
          · exact batch29 k (by omega) (by omega)
        · by_cases h31 : k < 713
          · exact batch30 k (by omega) (by omega)
          · exact batch31 k (by omega) (by omega)

end OA09Rank
