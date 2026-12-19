import Conjectures.Goldbach.F8Direct.FixedExpKernel
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs09
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs10
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs11
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs12

namespace F8Direct.FixedExpBase
open FixedPoint FixedExp

theorem expBase451 : Contains FixedConstants.scale ⟨262021036574513, 262021036657363⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (451 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243911641489028, 243911641643277⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (451 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log451 (by decide :
    checkBase ⟨1720225125682989, 1720225128441461⟩ ⟨262021036574513, 262021036657363⟩ ⟨243911641489028, 243911641643277⟩ = true)

theorem expBase452 : Contains FixedConstants.scale ⟨262014235858704, 262014235953949⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (452 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243898980274865, 243898980452186⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (452 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log452 (by decide :
    checkBase ⟨1720848547236843, 1720848551121211⟩ ⟨262014235858704, 262014235953949⟩ ⟨243898980274865, 243898980452186⟩ = true)

theorem expBase454 : Contains FixedConstants.scale ⟨262000679993162, 262000680076352⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (454 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243873743659432, 243873743814302⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (454 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log454 (by decide :
    checkBase ⟨1722091264947381, 1722091267705849⟩ ⟨262000679993162, 262000680076352⟩ ⟨243873743659432, 243873743814302⟩ = true)

theorem expBase455 : Contains FixedConstants.scale ⟨261993924690701, 261993924786287⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (455 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243861167969458, 243861168147400⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (455 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log455 (by decide :
    checkBase ⟨1722710571513705, 1722710575398081⟩ ⟨261993924690701, 261993924786287⟩ ⟨243861167969458, 243861168147400⟩ = true)

theorem expBase457 : Contains FixedConstants.scale ⟨261980459056586, 261980459127839⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (457 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243836101274650, 243836101407288⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (457 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log457 (by decide :
    checkBase ⟨1723945113990203, 1723945115622771⟩ ⟨261980459056586, 261980459127839⟩ ⟨243836101274650, 243836101407288⟩ = true)

theorem expBase458 : Contains FixedConstants.scale ⟨261973748568567, 261973748652214⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (458 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243823609974451, 243823610130155⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (458 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log458 (by decide :
    checkBase ⟨1724560359522939, 1724560362281407⟩ ⟨261973748568567, 261973748652214⟩ ⟨243823609974451, 243823610130155⟩ = true)

theorem expBase460 : Contains FixedConstants.scale ⟨261960371948866, 261960372057299⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (460 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243798710896172, 243798711098004⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (460 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log460 (by decide :
    checkBase ⟨1725786830826945, 1725786835837217⟩ ⟨261960371948866, 261960372057299⟩ ⟨243798710896172, 243798711098004⟩ = true)

theorem expBase461 : Contains FixedConstants.scale ⟨261953705712574, 261953705784283⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (461 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243786302919168, 243786303052640⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (461 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log461 (by decide :
    checkBase ⟨1726398070487779, 1726398072120347⟩ ⟨261953705712574, 261953705784283⟩ ⟨243786302919168, 243786303052640⟩ = true)

theorem expBase463 : Contains FixedConstants.scale ⟨261940416981097, 261940417053034⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (463 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243761569323307, 243761569457197⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (463 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log463 (by decide :
    checkBase ⟨1727616578783399, 1727616580415967⟩ ⟨261940416981097, 261940417053034⟩ ⟨243761569323307, 243761569457197⟩ = true)

theorem expBase464 : Contains FixedConstants.scale ⟨261933794353088, 261933794474250⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (464 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243749243453115, 243749243678617⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (464 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log464 (by decide :
    checkBase ⟨1728223858270315, 1728223864406483⟩ ⟨261933794353088, 261933794474250⟩ ⟨243749243453115, 243749243678617⟩ = true)

theorem expBase466 : Contains FixedConstants.scale ⟨261920592375454, 261920592460010⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (466 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243724673191212, 243724673348576⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (466 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log466 (by decide :
    checkBase ⟨1729434506886627, 1729434509645095⟩ ⟨261920592375454, 261920592460010⟩ ⟨243724673191212, 243724673348576⟩ = true)

theorem expBase467 : Contains FixedConstants.scale ⟨261914012864726, 261914012937118⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (467 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243712428495626, 243712428630349⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (467 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log467 (by decide :
    checkBase ⟨1730037883836491, 1730037885469059⟩ ⟨261914012864726, 261914012937118⟩ ⟨243712428495626, 243712428630349⟩ = true)

theorem expBase469 : Contains FixedConstants.scale ⟨261900896479492, 261900896564387⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (469 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243688019369733, 243688019527716⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (469 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log469 (by decide :
    checkBase ⟨1731240769620073, 1731240772378545⟩ ⟨261900896479492, 261900896564387⟩ ⟨243688019369733, 243688019527716⟩ = true)

theorem expBase470 : Contains FixedConstants.scale ⟨261894359489228, 261894359586513⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (470 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243675854720041, 243675854901077⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (470 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log470 (by decide :
    checkBase ⟨1731840290002051, 1731840293886425⟩ ⟨261894359489228, 261894359586513⟩ ⟨243675854720041, 243675854901077⟩ = true)

theorem expBase472 : Contains FixedConstants.scale ⟨261881327623947, 261881327733733⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (472 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243651604698701, 243651604902990⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (472 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log472 (by decide :
    checkBase ⟨1733035514064957, 1733035519075225⟩ ⟨261881327623947, 261881327733733⟩ ⟨243651604698701, 243651604902990⟩ = true)

theorem expBase473 : Contains FixedConstants.scale ⟨261874832640857, 261874832726819⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (473 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243639519122058, 243639519282011⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (473 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log473 (by decide :
    checkBase ⟨1733631229663030, 1733631232477798⟩ ⟨261874832640857, 261874832726819⟩ ⟨243639519122058, 243639519282011⟩ = true)

theorem expBase475 : Contains FixedConstants.scale ⟨261861884220457, 261861884317692⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (475 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243615426169753, 243615426350674⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (475 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log475 (by decide :
    checkBase ⟨1734818889007040, 1734818892835120⟩ ⟨261861884220457, 261861884317692⟩ ⟨243615426169753, 243615426350674⟩ = true)

theorem expBase476 : Contains FixedConstants.scale ⟨261855430676003, 261855430786239⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (476 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243603418590918, 243603418796024⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (476 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log476 (by decide :
    checkBase ⟨1735410844420511, 1735410849430783⟩ ⟨261855430676003, 261855430786239⟩ ⟨243603418590918, 243603418796024⟩ = true)

theorem expBase478 : Contains FixedConstants.scale ⟨261842564661063, 261842564746976⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (478 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243579480739281, 243579480899123⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (478 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log478 (by decide :
    checkBase ⟨1736591035857009, 1736591038615477⟩ ⟨261842564661063, 261842564746976⟩ ⟨243579480739281, 243579480899123⟩ = true)

theorem expBase479 : Contains FixedConstants.scale ⟨261836152062912, 261836152136664⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (479 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243567550225209, 243567550362422⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (479 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log479 (by decide :
    checkBase ⟨1737179281099493, 1737179282732061⟩ ⟨261836152062912, 261836152136664⟩ ⟨243567550225209, 243567550362422⟩ = true)

theorem expBase481 : Contains FixedConstants.scale ⟨261823367381819, 261823367468069⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (481 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243543765446769, 243543765607227⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (481 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log481 (by decide :
    checkBase ⟨1738352094636289, 1738352097394763⟩ ⟨261823367381819, 261823367468069⟩ ⟨243543765446769, 243543765607227⟩ = true)

theorem expBase482 : Contains FixedConstants.scale ⟨261816995198211, 261816995284575⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (482 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243531910991450, 243531911152116⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (482 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log482 (by decide :
    checkBase ⟨1738936674237289, 1738936676995759⟩ ⟨261816995198211, 261816995284575⟩ ⟨243531910991450, 243531911152116⟩ = true)

theorem expBase484 : Contains FixedConstants.scale ⟨261804290846170, 261804290957917⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (484 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243508277383831, 243508277591707⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (484 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log484 (by decide :
    checkBase ⟨1740102202628742, 1740102207695310⟩ ⟨261804290846170, 261804290957917⟩ ⟨243508277383831, 243508277591707⟩ = true)

theorem expBase485 : Contains FixedConstants.scale ⟨261797958592625, 261797958679326⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (485 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243496498069595, 243496498230876⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (485 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log485 (by decide :
    checkBase ⟨1740683163667287, 1740683166425759⟩ ⟨261797958592625, 261797958679326⟩ ⟨243496498069595, 243496498230876⟩ = true)

theorem expBase487 : Contains FixedConstants.scale ⟨261785333597790, 261785333672445⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (487 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243473013792461, 243473013931327⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (487 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log487 (by decide :
    checkBase ⟨1741841499102173, 1741841500734741⟩ ⟨261785333597790, 261785333672445⟩ ⟨243473013792461, 243473013931327⟩ = true)

theorem expBase488 : Contains FixedConstants.scale ⟨261779040736026, 261779040847607⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (488 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243461308601929, 243461308809477⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (488 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log488 (by decide :
    checkBase ⟨1742418882183393, 1742418887193661⟩ ⟨261779040736026, 261779040847607⟩ ⟨243461308601929, 243461308809477⟩ = true)

theorem expBase490 : Contains FixedConstants.scale ⟨261766494094107, 261766494205912⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (490 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243437971755327, 243437971963281⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (490 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log490 (by decide :
    checkBase ⟨1743570110686791, 1743570115697067⟩ ⟨261766494094107, 261766494205912⟩ ⟨243437971755327, 243437971963281⟩ = true)

theorem expBase491 : Contains FixedConstants.scale ⟨261760240207157, 261760240282264⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (491 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243426339897142, 243426340036836⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (491 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log491 (by decide :
    checkBase ⟨1744143965737957, 1744143967370525⟩ ⟨261760240207157, 261760240282264⟩ ⟨243426339897142, 243426340036836⟩ = true)

theorem expBase493 : Contains FixedConstants.scale ⟨261747770956990, 261747771044591⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (493 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243403148662057, 243403148824981⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (493 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log493 (by decide :
    checkBase ⟨1745288173973035, 1745288176731507⟩ ⟨261747770956990, 261747771044591⟩ ⟨243403148662057, 243403148824981⟩ = true)

theorem expBase494 : Contains FixedConstants.scale ⟨261741555507335, 261741555607318⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (494 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243391589120986, 243391589306934⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (494 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log494 (by decide :
    checkBase ⟨1745858538299705, 1745858542184077⟩ ⟨261741555507335, 261741555607318⟩ ⟨243391589120986, 243391589306934⟩ = true)

theorem expBase496 : Contains FixedConstants.scale ⟨261729162705299, 261729162830042⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (496 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243368541711734, 243368541943720⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (496 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log496 (by decide :
    checkBase ⟨1746995811354129, 1746995817490297⟩ ⟨261729162705299, 261729162830042⟩ ⟨243368541711734, 243368541943720⟩ = true)

theorem expBase497 : Contains FixedConstants.scale ⟨261722985274512, 261722985362562⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (497 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243357053694390, 243357053858133⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (497 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log497 (by decide :
    checkBase ⟨1747562731616721, 1747562734375193⟩ ⟨261722985274512, 261722985362562⟩ ⟨243357053694390, 243357053858133⟩ = true)

theorem expBase499 : Contains FixedConstants.scale ⟨261710668018638, 261710668094644⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (499 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243334148403426, 243334148544765⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (499 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log499 (by decide :
    checkBase ⟨1748693155292253, 1748693156924821⟩ ⟨261710668018638, 261710668094644⟩ ⟨243334148403426, 243334148544765⟩ = true)

theorem expBase500 : Contains FixedConstants.scale ⟨261704528080500, 261704528205073⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (500 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243322730916294, 243322731147941⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (500 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log500 (by decide :
    checkBase ⟨1749256666724272, 1749256672804152⟩ ⟨261704528080500, 261704528205073⟩ ⟨243322730916294, 243322731147941⟩ = true)

theorem expBase502 : Contains FixedConstants.scale ⟨261692285454556, 261692285543165⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (502 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243299966010215, 243299966174979⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (502 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log502 (by decide :
    checkBase ⟨1750380322478275, 1750380325236743⟩ ⟨261692285454556, 261692285543165⟩ ⟨243299966010215, 243299966174979⟩ = true)

theorem expBase503 : Contains FixedConstants.scale ⟨261686182631277, 261686182707731⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (503 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243288618336130, 243288618478289⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (503 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log503 (by decide :
    checkBase ⟨1750940472433473, 1750940474066041⟩ ⟨261686182631277, 261686182707731⟩ ⟨243288618336130, 243288618478289⟩ = true)

theorem expBase505 : Contains FixedConstants.scale ⟨261674013705577, 261674013794522⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (505 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243265992057169, 243265992222546⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (505 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log505 (by decide :
    checkBase ⟨1752057437529581, 1752057440288053⟩ ⟨261674013705577, 261674013794522⟩ ⟨243265992057169, 243265992222546⟩ = true)

theorem expBase506 : Contains FixedConstants.scale ⟨261667947511312, 261667947613247⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (506 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243254713278356, 243254713467881⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (506 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log506 (by decide :
    checkBase ⟨1752614262015296, 1752614265955964⟩ ⟨261667947511312, 261667947613247⟩ ⟨243254713278356, 243254713467881⟩ = true)

theorem expBase508 : Contains FixedConstants.scale ⟨261655851439136, 261655851540681⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (508 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243232224023654, 243232224212445⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (508 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log508 (by decide :
    checkBase ⟨1753724618405541, 1753724622289909⟩ ⟨261655851439136, 261655851540681⟩ ⟨243232224023654, 243232224212445⟩ = true)

theorem expBase509 : Contains FixedConstants.scale ⟨261649821470629, 261649821547755⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (509 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243221013376214, 243221013519602⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (509 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log509 (by decide :
    checkBase ⟨1754278159487047, 1754278161119615⟩ ⟨261649821470629, 261649821547755⟩ ⟨243221013376214, 243221013519602⟩ = true)

theorem expBase511 : Contains FixedConstants.scale ⟨261637797376740, 261637797466354⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (511 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243198659490502, 243198659657100⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (511 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log511 (by decide :
    checkBase ⟨1755381983776791, 1755381986535263⟩ ⟨261637797376740, 261637797466354⟩ ⟨243198659490502, 243198659657100⟩ = true)

theorem expBase512 : Contains FixedConstants.scale ⟨261631803132743, 261631803308316⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (512 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243187516028663, 243187516355055⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (512 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log512 (by decide :
    checkBase ⟨1755932273221023, 1755932283860787⟩ ⟨261631803132743, 261631803308316⟩ ⟨243187516028663, 243187516355055⟩ = true)

theorem expBase514 : Contains FixedConstants.scale ⟨261619850225971, 261619850315919⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (514 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243165296013570, 243165296180777⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (514 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log514 (by decide :
    checkBase ⟨1757029646881871, 1757029649640339⟩ ⟨261619850225971, 261619850315919⟩ ⟨243165296013570, 243165296180777⟩ = true)

theorem expBase515 : Contains FixedConstants.scale ⟨261613891384907, 261613891474966⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (515 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243154219125876, 243154219293286⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (515 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log515 (by decide :
    checkBase ⟨1757576731556931, 1757576734315405⟩ ⟨261613891384907, 261613891474966⟩ ⟨243154219125876, 243154219293286⟩ = true)

theorem expBase517 : Contains FixedConstants.scale ⟨261602008740804, 261602008831699⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (517 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243132131235852, 243132131404808⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (517 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log517 (by decide :
    checkBase ⟨1758667721190402, 1758667724005172⟩ ⟨261602008740804, 261602008831699⟩ ⟨243132131235852, 243132131404808⟩ = true)

theorem expBase518 : Contains FixedConstants.scale ⟨261596084841719, 261596084944374⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (518 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243121120052037, 243121120242848⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (518 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log518 (by decide :
    checkBase ⟨1759211633809375, 1759211637693749⟩ ⟨261596084841719, 261596084944374⟩ ⟨243121120052037, 243121120242848⟩ = true)

theorem expBase520 : Contains FixedConstants.scale ⟨261584271674341, 261584271801742⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (520 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243099162799593, 243099163036390⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (520 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log520 (by decide :
    checkBase ⟨1760296316016937, 1760296322153109⟩ ⟨261584271674341, 261584271801742⟩ ⟨243099162799593, 243099163036390⟩ = true)

theorem expBase521 : Contains FixedConstants.scale ⟨261578382347900, 261578382426365⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (521 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243088216619981, 243088216765819⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (521 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log521 (by decide :
    checkBase ⟨1760837096488327, 1760837098120895⟩ ⟨261578382347900, 261578382426365⟩ ⟨243088216619981, 243088216765819⟩ = true)

theorem expBase523 : Contains FixedConstants.scale ⟨261566637877936, 261566637956623⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (523 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243066388530505, 243066388676749⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (523 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log523 (by decide :
    checkBase ⟨1761915545994241, 1761915547626809⟩ ⟨261566637877936, 261566637956623⟩ ⟨243066388530505, 243066388676749⟩ = true)

theorem expBase524 : Contains FixedConstants.scale ⟨261560782658951, 261560782762271⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (524 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243055506477542, 243055506669563⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (524 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log524 (by decide :
    checkBase ⟨1762453224070445, 1762453227954813⟩ ⟨261560782658951, 261560782762271⟩ ⟨243055506477542, 243055506669563⟩ = true)

theorem expBase526 : Contains FixedConstants.scale ⟨261549106090723, 261549106182003⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (526 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243033806046555, 243033806216192⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (526 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log526 (by decide :
    checkBase ⟨1763525511555755, 1763525514314223⟩ ⟨261549106090723, 261549106182003⟩ ⟨243033806046555, 243033806216192⟩ = true)

theorem expBase527 : Contains FixedConstants.scale ⟨261543284636863, 261543284728255⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (527 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243022987471303, 243022987641145⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (527 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log527 (by decide :
    checkBase ⟨1764060127056849, 1764060129815321⟩ ⟨261543284636863, 261543284728255⟩ ⟨243022987471303, 243022987641145⟩ = true)

theorem expBase529 : Contains FixedConstants.scale ⟨261531675181711, 261531675273938⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (529 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243001413207906, 243001413379292⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (529 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log529 (by decide :
    checkBase ⟨1765126321401850, 1765126324216618⟩ ⟨261531675181711, 261531675273938⟩ ⟨243001413207906, 243001413379292⟩ = true)

theorem expBase530 : Contains FixedConstants.scale ⟨261525887090248, 261525887194232⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (530 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242990657349441, 242990657542671⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (530 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log530 (by decide :
    checkBase ⟨1765657907378589, 1765657911262961⟩ ⟨261525887090248, 261525887194232⟩ ⟨242990657349441, 242990657542671⟩ = true)

theorem expBase532 : Contains FixedConstants.scale ⟨261514343986056, 261514344102518⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (532 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242969207812596, 242969208029004⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (532 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log532 (by decide :
    checkBase ⟨1766718077472791, 1766718082483063⟩ ⟨261514343986056, 261514344102518⟩ ⟨242969207812596, 242969208029004⟩ = true)

theorem expBase533 : Contains FixedConstants.scale ⟨261508588902621, 261508588994677⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (533 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242958514000122, 242958514171175⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (533 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log533 (by decide :
    checkBase ⟨1767246670259535, 1767246673018007⟩ ⟨261508588902621, 261508588994677⟩ ⟨242958514000122, 242958514171175⟩ = true)

theorem expBase535 : Contains FixedConstants.scale ⟨261497111411360, 261497111503637⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (535 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242937187794059, 242937187965515⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (535 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log535 (by decide :
    checkBase ⟨1768300884887829, 1768300887646301⟩ ⟨261497111411360, 261497111503637⟩ ⟨242937187794059, 242937187965515⟩ = true)

theorem expBase536 : Contains FixedConstants.scale ⟨261491388921616, 261491389038518⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (536 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242926555245602, 242926555462808⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (536 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log536 (by decide :
    checkBase ⟨1768826514123305, 1768826519133573⟩ ⟨261491388921616, 261491389038518⟩ ⟨242926555245602, 242926555462808⟩ = true)

theorem expBase538 : Contains FixedConstants.scale ⟨261479976312106, 261479976404715⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (538 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242905350987781, 242905351159843⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (538 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log538 (by decide :
    checkBase ⟨1769874840396601, 1769874843155069⟩ ⟨261479976312106, 261479976404715⟩ ⟨242905350987781, 242905351159843⟩ = true)

theorem expBase539 : Contains FixedConstants.scale ⟨261474286080701, 261474286186289⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (539 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242894779068380, 242894779264551⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (539 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log539 (by decide :
    checkBase ⟨1770397541875142, 1770397545815814⟩ ⟨261474286080701, 261474286186289⟩ ⟨242894779068380, 242894779264551⟩ = true)

theorem expBase541 : Contains FixedConstants.scale ⟨261462937616155, 261462937696838⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (541 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242873695366332, 242873695516226⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (541 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log541 (by decide :
    checkBase ⟨1771440044121821, 1771440045754389⟩ ⟨261462937616155, 261462937696838⟩ ⟨242873695366332, 242873695516226⟩ = true)

theorem expBase542 : Contains FixedConstants.scale ⟨261457279278399, 261457279371448⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (542 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242863183386755, 242863183559619⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (542 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log542 (by decide :
    checkBase ⟨1771959849757773, 1771959852516241⟩ ⟨261457279278399, 261457279371448⟩ ⟨242863183386755, 242863183559619⟩ = true)

theorem expBase544 : Contains FixedConstants.scale ⟨261445994208247, 261445994350537⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (544 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242842218822896, 242842219087227⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (544 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log544 (by decide :
    checkBase ⟨1772996588923743, 1772996596185811⟩ ⟨261445994208247, 261445994350537⟩ ⟨242842218822896, 242842219087227⟩ = true)

theorem expBase545 : Contains FixedConstants.scale ⟨261440367440844, 261440367534224⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (545 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242831766171049, 242831766344517⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (545 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log545 (by decide :
    checkBase ⟨1773513533426815, 1773513536185287⟩ ⟨261440367440844, 261440367534224⟩ ⟨242831766171049, 242831766344517⟩ = true)

theorem expBase547 : Contains FixedConstants.scale ⟨261429145131822, 261429145213167⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (547 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242810919546184, 242810919697289⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (547 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log547 (by decide :
    checkBase ⟨1774544579013365, 1774544580645933⟩ ⟨261429145131822, 261429145213167⟩ ⟨242810919546184, 242810919697289⟩ = true)

theorem expBase548 : Contains FixedConstants.scale ⟨261423549519714, 261423549625678⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (548 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242800525439741, 242800525636573⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (548 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log548 (by decide :
    checkBase ⟨1775058687576891, 1775058691461259⟩ ⟨261423549519714, 261423549625678⟩ ⟨242800525439741, 242800525636573⟩ = true)

theorem expBase550 : Contains FixedConstants.scale ⟨261412389239208, 261412389357645⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (550 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242779795370577, 242779795590569⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (550 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log550 (by decide :
    checkBase ⟨1776084097912623, 1776084102922899⟩ ⟨261412389239208, 261412389357645⟩ ⟨242779795370577, 242779795590569⟩ = true)

theorem expBase551 : Contains FixedConstants.scale ⟨261406824501865, 261406824595904⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (551 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242769459277343, 242769459452013⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (551 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log551 (by decide :
    checkBase ⟨1776595407025315, 1776595409783787⟩ ⟨261406824501865, 261406824595904⟩ ⟨242769459277343, 242769459452013⟩ = true)

theorem expBase553 : Contains FixedConstants.scale ⟨261395725590257, 261395725684516⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (553 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242748844516629, 242748844691700⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (553 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log553 (by decide :
    checkBase ⟨1777615245013107, 1777615247771579⟩ ⟨261395725590257, 261395725684516⟩ ⟨242748844516629, 242748844691700⟩ = true)

theorem expBase554 : Contains FixedConstants.scale ⟨261390191354258, 261390191448625⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (554 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242738565732081, 242738565907349⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (554 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log554 (by decide :
    checkBase ⟨1778123781694733, 1778123784453201⟩ ⟨261390191354258, 261390191448625⟩ ⟨242738565732081, 242738565907349⟩ = true)

theorem expBase556 : Contains FixedConstants.scale ⟨261379153131903, 261379153238742⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (556 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242718064995808, 242718065194232⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (556 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log556 (by decide :
    checkBase ⟨1779138106469849, 1779138110354217⟩ ⟨261379153131903, 261379153238742⟩ ⟨242718064995808, 242718065194232⟩ = true)

theorem expBase557 : Contains FixedConstants.scale ⟨261373649090990, 261373649173436⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (557 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242707842940390, 242707843093507⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (557 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log557 (by decide :
    checkBase ⟨1779643902838249, 1779643904470817⟩ ⟨261373649090990, 261373649173436⟩ ⟨242707842940390, 242707843093507⟩ = true)

theorem expBase559 : Contains FixedConstants.scale ⟨261362670906958, 261362671002487⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (559 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242687454998314, 242687455175721⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (559 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log559 (by decide :
    checkBase ⟨1780652774239576, 1780652777054344⟩ ⟨261362670906958, 261362671002487⟩ ⟨242687454998314, 242687455175721⟩ = true)

theorem expBase560 : Contains FixedConstants.scale ⟨261357196687177, 261357196831207⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (560 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242677288966958, 242677289234430⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (560 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log560 (by decide :
    checkBase ⟨1781155855190023, 1781155862452095⟩ ⟨261357196687177, 261357196831207⟩ ⟨242677288966958, 242677289234430⟩ = true)

theorem expBase562 : Contains FixedConstants.scale ⟨261346277927448, 261346278022692⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (562 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242657012657797, 242657012834664⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (562 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log562 (by decide :
    checkBase ⟨1782159334357465, 1782159337115933⟩ ⟨261346277927448, 261346278022692⟩ ⟨242657012657797, 242657012834664⟩ = true)

theorem expBase563 : Contains FixedConstants.scale ⟨261340833274621, 261340833357725⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (563 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242646902168080, 242646902322400⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (563 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log563 (by decide :
    checkBase ⟨1782659735010805, 1782659736643373⟩ ⟨261340833274621, 261340833357725⟩ ⟨242646902168080, 242646902322400⟩ = true)

theorem expBase565 : Contains FixedConstants.scale ⟨261329973241802, 261329973337374⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (565 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242626736176138, 242626736353603⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (565 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log565 (by decide :
    checkBase ⟨1783657873709075, 1783657876467547⟩ ⟨261329973241802, 261329973337374⟩ ⟨242626736176138, 242626736353603⟩ = true)

theorem expBase566 : Contains FixedConstants.scale ⟨261324557804573, 261324557900255⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (566 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242616680565375, 242616680743040⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (566 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log566 (by decide :
    checkBase ⟨1784155619155707, 1784155621914175⟩ ⟨261324557804573, 261324557900255⟩ ⟨242616680565375, 242616680743040⟩ = true)

theorem expBase568 : Contains FixedConstants.scale ⟨261313755897769, 261313756018167⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (568 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242596623754560, 242596623978110⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (568 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log568 (by decide :
    checkBase ⟨1785148476119953, 1785148481130221⟩ ⟨261313755897769, 261313756018167⟩ ⟨242596623754560, 242596623978110⟩ = true)

theorem expBase569 : Contains FixedConstants.scale ⟨261308369390431, 261308369474190⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (569 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242586622482171, 242586622637688⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (569 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log569 (by decide :
    checkBase ⟨1785643596629007, 1785643598261577⟩ ⟨261308369390431, 261308369474190⟩ ⟨242586622482171, 242586622637688⟩ = true)

theorem expBase571 : Contains FixedConstants.scale ⟨261297625012528, 261297625096507⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (571 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242566673723799, 242566673879718⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (571 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log571 (by decide :
    checkBase ⟨1786631229139509, 1786631230772077⟩ ⟨261297625012528, 261297625096507⟩ ⟨242566673723799, 242566673879718⟩ = true)

theorem expBase572 : Contains FixedConstants.scale ⟨261292267074213, 261292267195658⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (572 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242556726109845, 242556726335320⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (572 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log572 (by decide :
    checkBase ⟨1787123747205288, 1787123752271856⟩ ⟨261292267074213, 261292267195658⟩ ⟨242556726109845, 242556726335320⟩ = true)

theorem expBase574 : Contains FixedConstants.scale ⟨261281579613754, 261281579722555⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (574 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242536884248986, 242536884450978⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (574 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log574 (by decide :
    checkBase ⟨1788106209432621, 1788106213316993⟩ ⟨261281579613754, 261281579722555⟩ ⟨242536884248986, 242536884450978⟩ = true)

theorem expBase575 : Contains FixedConstants.scale ⟨261276249999941, 261276250108851⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (575 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242526989829740, 242526990031930⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (575 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log575 (by decide :
    checkBase ⟨1788596157299177, 1788596161183553⟩ ⟨261276249999941, 261276250108851⟩ ⟨242526989829740, 242526990031930⟩ = true)

theorem expBase577 : Contains FixedConstants.scale ⟨261265618859780, 261265618944414⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (577 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242507253738409, 242507253895524⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (577 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log577 (by decide :
    checkBase ⟨1789573503073505, 1789573504706073⟩ ⟨261265618859780, 261265618944414⟩ ⟨242507253738409, 242507253895524⟩ = true)

theorem expBase578 : Contains FixedConstants.scale ⟨261260317243663, 261260317352899⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (578 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242497411897557, 242497412100340⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (578 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log578 (by decide :
    checkBase ⟨1790060904626463, 1790060908510835⟩ ⟨261260317243663, 261260317352899⟩ ⟨242497411897557, 242497412100340⟩ = true)

theorem expBase580 : Contains FixedConstants.scale ⟨261249741812725, 261249741934423⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (580 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242477780422289, 242477780648197⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (580 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log580 (by decide :
    checkBase ⟨1791033184742547, 1791033189752819⟩ ⟨261249741812725, 261249741934423⟩ ⟨242477780422289, 242477780648197⟩ = true)

theorem expBase581 : Contains FixedConstants.scale ⟨261244467939819, 261244468037134⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (581 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242467990677962, 242467990858605⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (581 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log581 (by decide :
    checkBase ⟨1791518069669059, 1791518072427531⟩ ⟨261244467939819, 261244468037134⟩ ⟨242467990677962, 242467990858605⟩ = true)

theorem expBase583 : Contains FixedConstants.scale ⟨261233947664314, 261233947762458⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (583 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242448462771994, 242448462954168⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (583 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log583 (by decide :
    checkBase ⟨1792485338566940, 1792485341381708⟩ ⟨261233947664314, 261233947762458⟩ ⟨242448462771994, 242448462954168⟩ = true)

theorem expBase584 : Contains FixedConstants.scale ⟨261228701199393, 261228701321524⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (584 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242438724492621, 242438724719314⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (584 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log584 (by decide :
    checkBase ⟨1792967728280023, 1792967733290291⟩ ⟨261228701199393, 261228701321524⟩ ⟨242438724492621, 242438724719314⟩ = true)

theorem expBase586 : Contains FixedConstants.scale ⟨261218235517399, 261218235615257⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (586 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242419299094448, 242419299276080⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (586 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log586 (by decide :
    checkBase ⟨1793930037955917, 1793930040714385⟩ ⟨261218235517399, 261218235615257⟩ ⟨242419299094448, 242419299276080⟩ = true)

theorem expBase587 : Contains FixedConstants.scale ⟨261213016220161, 261213016305882⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (587 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242409611824833, 242409611983934⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (587 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log587 (by decide :
    checkBase ⟨1794409961869081, 1794409963501649⟩ ⟨261213016220161, 261213016305882⟩ ⟨242409611824833, 242409611983934⟩ = true)

theorem expBase589 : Contains FixedConstants.scale ⟨261202604540424, 261202604638607⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (589 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242390287818853, 242390288001078⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (589 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log589 (by decide :
    checkBase ⟨1795367360109129, 1795367362867601⟩ ⟨261202604540424, 261202604638607⟩ ⟨242390287818853, 242390288001078⟩ = true)

theorem expBase590 : Contains FixedConstants.scale ⟨261197412102757, 261197412213292⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (590 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242380650978111, 242380651183256⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (590 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log590 (by decide :
    checkBase ⟨1795844840537189, 1795844844421561⟩ ⟨261197412102757, 261197412213292⟩ ⟨242380650978111, 242380651183256⟩ = true)

theorem expBase592 : Contains FixedConstants.scale ⟨261187053885893, 261187054021130⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (592 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242361427345345, 242361427596325⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (592 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log592 (by decide :
    checkBase ⟨1796797378312607, 1796797384448777⟩ ⟨261187053885893, 261187054021130⟩ ⟨242361427345345, 242361427596325⟩ = true)

theorem expBase593 : Contains FixedConstants.scale ⟨261181888076944, 261181888163316⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (593 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242351840496145, 242351840656436⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (593 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log593 (by decide :
    checkBase ⟨1797272443929011, 1797272445561579⟩ ⟨261181888076944, 261181888163316⟩ ⟨242351840496145, 242351840656436⟩ = true)

theorem expBase595 : Contains FixedConstants.scale ⟨261171582785833, 261171582896907⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (595 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242332716222141, 242332716428266⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (595 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log595 (by decide :
    checkBase ⟨1798220170892743, 1798220174777119⟩ ⟨261171582785833, 261171582896907⟩ ⟨242332716222141, 242332716428266⟩ = true)

theorem expBase596 : Contains FixedConstants.scale ⟨261166443280954, 261166443392136⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (596 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242323178753252, 242323178959573⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (596 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log596 (by decide :
    checkBase ⟨1798692840989919, 1798692844874287⟩ ⟨261166443280954, 261166443392136⟩ ⟨242323178753252, 242323178959573⟩ = true)

theorem expBase598 : Contains FixedConstants.scale ⟨261156190392490, 261156190504499⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (598 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242304152849891, 242304153057739⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (598 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log598 (by decide :
    checkBase ⟨1799635806591842, 1799635810532510⟩ ⟨261156190392490, 261156190504499⟩ ⟨242304152849891, 242304153057739⟩ = true)

theorem expBase599 : Contains FixedConstants.scale ⟨261151076963254, 261151077050275⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (599 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242294664328807, 242294664490284⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (599 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log599 (by decide :
    checkBase ⟨1800106108566211, 1800106110198779⟩ ⟨261151076963254, 261151077050275⟩ ⟨242294664328807, 242294664490284⟩ = true)

end F8Direct.FixedExpBase
