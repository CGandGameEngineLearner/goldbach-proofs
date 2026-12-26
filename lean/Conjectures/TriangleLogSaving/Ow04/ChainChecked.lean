import Conjectures.TriangleLogSaving.Ow04.ChainCheck0
import Conjectures.TriangleLogSaving.Ow04.ChainCheck1
import Conjectures.TriangleLogSaving.Ow04.ChainCheck2
import Conjectures.TriangleLogSaving.Ow04.ChainCheck3
import Conjectures.TriangleLogSaving.Ow04.ChainCheck4
import Conjectures.TriangleLogSaving.Ow04.ChainCheck5
import Conjectures.TriangleLogSaving.Ow04.ChainCheck6
import Conjectures.TriangleLogSaving.Ow04.ChainCheck7
import Conjectures.TriangleLogSaving.Ow04.ChainCheck8
import Conjectures.TriangleLogSaving.Ow04.ChainCheck9
import Conjectures.TriangleLogSaving.Ow04.ChainCheck10
import Conjectures.TriangleLogSaving.Ow04.ChainCheck11
import Conjectures.TriangleLogSaving.Ow04.ChainCheck12

namespace OWFixed.Meet

set_option maxHeartbeats 8000000 in
theorem checked (k : ℕ) (hk : k < 1507) : Gale.eval (frame k) = true := by
  by_cases h34 : k < 34
  · exact check_sound pass0 (by omega) h34
  by_cases h67 : k < 67
  · exact check_sound pass34 (by omega) h67
  by_cases h98 : k < 98
  · exact check_sound pass67 (by omega) h98
  by_cases h131 : k < 131
  · exact check_sound pass98 (by omega) h131
  by_cases h169 : k < 169
  · exact check_sound pass131 (by omega) h169
  by_cases h207 : k < 207
  · exact check_sound pass169 (by omega) h207
  by_cases h252 : k < 252
  · exact check_sound pass207 (by omega) h252
  by_cases h278 : k < 278
  · exact check_sound pass252 (by omega) h278
  by_cases h293 : k < 293
  · exact check_sound pass278 (by omega) h293
  by_cases h312 : k < 312
  · exact check_sound pass293 (by omega) h312
  by_cases h324 : k < 324
  · exact check_sound pass312 (by omega) h324
  by_cases h345 : k < 345
  · exact check_sound pass324 (by omega) h345
  by_cases h356 : k < 356
  · exact check_sound pass345 (by omega) h356
  by_cases h366 : k < 366
  · exact check_sound pass356 (by omega) h366
  by_cases h383 : k < 383
  · exact check_sound pass366 (by omega) h383
  by_cases h394 : k < 394
  · exact check_sound pass383 (by omega) h394
  by_cases h409 : k < 409
  · exact check_sound pass394 (by omega) h409
  by_cases h423 : k < 423
  · exact check_sound pass409 (by omega) h423
  by_cases h440 : k < 440
  · exact check_sound pass423 (by omega) h440
  by_cases h469 : k < 469
  · exact check_sound pass440 (by omega) h469
  by_cases h484 : k < 484
  · exact check_sound pass469 (by omega) h484
  by_cases h524 : k < 524
  · exact check_sound pass484 (by omega) h524
  by_cases h560 : k < 560
  · exact check_sound pass524 (by omega) h560
  by_cases h603 : k < 603
  · exact check_sound pass560 (by omega) h603
  by_cases h637 : k < 637
  · exact check_sound pass603 (by omega) h637
  by_cases h670 : k < 670
  · exact check_sound pass637 (by omega) h670
  by_cases h719 : k < 719
  · exact check_sound pass670 (by omega) h719
  by_cases h772 : k < 772
  · exact check_sound pass719 (by omega) h772
  by_cases h814 : k < 814
  · exact check_sound pass772 (by omega) h814
  by_cases h836 : k < 836
  · exact check_sound pass814 (by omega) h836
  by_cases h868 : k < 868
  · exact check_sound pass836 (by omega) h868
  by_cases h906 : k < 906
  · exact check_sound pass868 (by omega) h906
  by_cases h945 : k < 945
  · exact check_sound pass906 (by omega) h945
  by_cases h1008 : k < 1008
  · exact check_sound pass945 (by omega) h1008
  by_cases h1077 : k < 1077
  · exact check_sound pass1008 (by omega) h1077
  by_cases h1130 : k < 1130
  · exact check_sound pass1077 (by omega) h1130
  by_cases h1142 : k < 1142
  · exact check_sound pass1130 (by omega) h1142
  by_cases h1152 : k < 1152
  · exact check_sound pass1142 (by omega) h1152
  by_cases h1173 : k < 1173
  · exact check_sound pass1152 (by omega) h1173
  by_cases h1196 : k < 1196
  · exact check_sound pass1173 (by omega) h1196
  by_cases h1224 : k < 1224
  · exact check_sound pass1196 (by omega) h1224
  by_cases h1280 : k < 1280
  · exact check_sound pass1224 (by omega) h1280
  by_cases h1345 : k < 1345
  · exact check_sound pass1280 (by omega) h1345
  by_cases h1358 : k < 1358
  · exact check_sound pass1345 (by omega) h1358
  by_cases h1383 : k < 1383
  · exact check_sound pass1358 (by omega) h1383
  by_cases h1394 : k < 1394
  · exact check_sound pass1383 (by omega) h1394
  by_cases h1426 : k < 1426
  · exact check_sound pass1394 (by omega) h1426
  by_cases h1463 : k < 1463
  · exact check_sound pass1426 (by omega) h1463
  by_cases h1486 : k < 1486
  · exact check_sound pass1463 (by omega) h1486
  exact check_sound pass1486 (by omega) hk

end OWFixed.Meet
