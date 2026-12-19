import Conjectures.Goldbach.F8Direct.FixedExpKernel
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs07
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs08
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs09

namespace F8Direct.FixedExpBase
open FixedPoint FixedExp

theorem expBase301 : Contains FixedConstants.scale ⟨263265585211370, 263265585276593⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (301 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246234209401610, 246234209523618⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (301 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log301 (by decide :
    checkBase ⟨1606408727499215, 1606408730257687⟩ ⟨263265585211370, 263265585276593⟩ ⟨246234209401610, 246234209523618⟩ = true)

theorem expBase302 : Contains FixedConstants.scale ⟨263255352752665, 263255352817391⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (302 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246215068788054, 246215068909127⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (302 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log302 (by decide :
    checkBase ⟨1607342310367426, 1607342313069598⟩ ⟨263255352752665, 263255352817391⟩ ⟨246215068788054, 246215068909127⟩ = true)

theorem expBase304 : Contains FixedConstants.scale ⟨263234990255017, 263234990357002⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (304 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246176981358412, 246176981549166⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (304 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log304 (by decide :
    checkBase ⟨1609200236062576, 1609200242142448⟩ ⟨263234990255017, 263234990357002⟩ ⟨246176981358412, 246176981549166⟩ = true)

theorem expBase305 : Contains FixedConstants.scale ⟨263224859802283, 263224859867373⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (305 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246158033753586, 246158033875326⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (305 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log305 (by decide :
    checkBase ⟨1610124622742178, 1610124625444354⟩ ⟨263224859802283, 263224859867373⟩ ⟨246158033753586, 246158033875326⟩ = true)

theorem expBase307 : Contains FixedConstants.scale ⟨263204699290711, 263204699343705⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (307 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246120328486347, 246120328585456⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (307 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log307 (by decide :
    checkBase ⟨1611964335584462, 1611964337160734⟩ ⟨263204699290711, 263204699343705⟩ ⟨246120328486347, 246120328585456⟩ = true)

theorem expBase308 : Contains FixedConstants.scale ⟨263194668787032, 263194668877775⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (308 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246101569977652, 246101570147352⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (308 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log308 (by decide :
    checkBase ⟨1612879700464927, 1612879705475199⟩ ⟨263194668787032, 263194668877775⟩ ⟨246101569977652, 246101570147352⟩ = true)

theorem expBase310 : Contains FixedConstants.scale ⟨263174706292934, 263174706370963⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (310 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246064239321597, 246064239467510⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (310 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log310 (by decide :
    checkBase ⟨1614701551912914, 1614701555740990⟩ ⟨263174706292934, 263174706370963⟩ ⟨246064239321597, 246064239467510⟩ = true)

theorem expBase311 : Contains FixedConstants.scale ⟨263164773863741, 263164773917219⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (311 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246045666339803, 246045666439802⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (311 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log311 (by decide :
    checkBase ⟨1615608075486518, 1615608077062790⟩ ⟨263164773863741, 263164773917219⟩ ⟨246045666339803, 246045666439802⟩ = true)

theorem expBase313 : Contains FixedConstants.scale ⟨263145005549894, 263145005603613⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (313 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246008702993996, 246008703094438⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (313 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log313 (by decide :
    checkBase ⟨1617412408438868, 1617412410015140⟩ ⟨263145005549894, 263145005603613⟩ ⟨246008702993996, 246008703094438⟩ = true)

theorem expBase314 : Contains FixedConstants.scale ⟨263135169258074, 263135169324249⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (314 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245990311855149, 245990311978877⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (314 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log314 (by decide :
    checkBase ⟨1618310255452862, 1618310258155034⟩ ⟨263135169258074, 263135169324249⟩ ⟨245990311855149, 245990311978877⟩ = true)

theorem expBase316 : Contains FixedConstants.scale ⟨263115591404630, 263115591483379⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (316 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245953708742548, 245953708889774⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (316 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log316 (by decide :
    checkBase ⟨1620097403602892, 1620097407430964⟩ ⟨263115591404630, 263115591483379⟩ ⟨245953708742548, 245953708889774⟩ = true)

theorem expBase317 : Contains FixedConstants.scale ⟨263105849453746, 263105849507949⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (317 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245935496027901, 245935496129234⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (317 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log317 (by decide :
    checkBase ⟨1620986741887938, 1620986743464210⟩ ⟨263105849453746, 263105849507949⟩ ⟨245935496027901, 245935496129234⟩ = true)

theorem expBase319 : Contains FixedConstants.scale ⟨263086458451821, 263086458519213⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (319 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245899246283165, 245899246409144⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (319 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log319 (by decide :
    checkBase ⟨1622757030017451, 1622757032775923⟩ ⟨263086458451821, 263086458519213⟩ ⟨245899246283165, 245899246409144⟩ = true)

theorem expBase320 : Contains FixedConstants.scale ⟨263076808999060, 263076809127615⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (320 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245881208489350, 245881208729655⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (320 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log320 (by decide :
    checkBase ⟨1623638013779808, 1623638022111480⟩ ⟨263076808999060, 263076809127615⟩ ⟨245881208489350, 245881208729655⟩ = true)

theorem expBase322 : Contains FixedConstants.scale ⟨263057601367185, 263057601447269⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (322 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245845305489413, 245845305639102⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (322 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log322 (by decide :
    checkBase ⟨1625391759851481, 1625391763735853⟩ ⟨263057601367185, 263057601447269⟩ ⟨245845305489413, 245845305639102⟩ = true)

theorem expBase323 : Contains FixedConstants.scale ⟨263048042760449, 263048042827706⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (323 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245827439471579, 245827439597288⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (323 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log323 (by decide :
    checkBase ⟨1626264551765296, 1626264554467472⟩ ⟨263048042760449, 263048042827706⟩ ⟨245827439471579, 245827439597288⟩ = true)

theorem expBase325 : Contains FixedConstants.scale ⟨263029015022270, 263029015102097⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (325 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245791876606864, 245791876756056⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (325 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log325 (by decide :
    checkBase ⟨1628002056575722, 1628002060403802⟩ ⟨263029015022270, 263029015102097⟩ ⟨245791876606864, 245791876756056⟩ = true)

theorem expBase326 : Contains FixedConstants.scale ⟨263019545540731, 263019545608348⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (326 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245774179093603, 245774179219971⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (326 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log326 (by decide :
    checkBase ⟨1628866804291036, 1628866806993210⟩ ⟨263019545540731, 263019545608348⟩ ⟨245774179093603, 245774179219971⟩ = true)

theorem expBase328 : Contains FixedConstants.scale ⟨263000694400025, 263000694492537⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (328 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245738950095014, 245738950267895⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (328 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log328 (by decide :
    checkBase ⟨1630588368022406, 1630588372976378⟩ ⟨263000694400025, 263000694492537⟩ ⟨245738950095014, 245738950267895⟩ = true)

theorem expBase329 : Contains FixedConstants.scale ⟨262991312412543, 262991312481135⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (329 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245721417984412, 245721418112588⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (329 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log329 (by decide :
    checkBase ⟨1631445219026587, 1631445221785061⟩ ⟨262991312412543, 262991312481135⟩ ⟨245721417984412, 245721418112588⟩ = true)

theorem expBase331 : Contains FixedConstants.scale ⟨262972634664632, 262972634720520⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (331 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245686516757565, 245686516861995⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (331 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log331 (by decide :
    checkBase ⟨1633151133788506, 1633151135364778⟩ ⟨262972634664632, 262972634720520⟩ ⟨245686516757565, 245686516861995⟩ = true)

theorem expBase332 : Contains FixedConstants.scale ⟨262963338548325, 262963338628986⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (332 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245669146964932, 245669147115645⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (332 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log332 (by decide :
    checkBase ⟨1634000228258844, 1634000232086916⟩ ⟨262963338548325, 262963338628986⟩ ⟨245669146964932, 245669147115645⟩ = true)

theorem expBase334 : Contains FixedConstants.scale ⟨262944831032068, 262944831100642⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (334 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245634567500313, 245634567628433⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (334 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log334 (by decide :
    checkBase ⟨1635690774304224, 1635690777006396⟩ ⟨262944831032068, 262944831100642⟩ ⟨245634567500313, 245634567628433⟩ = true)

theorem expBase335 : Contains FixedConstants.scale ⟨262935619273924, 262935619342618⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (335 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245617357147984, 245617357276324⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (335 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log335 (by decide :
    checkBase ⟨1636532254682090, 1636532257384266⟩ ⟨262935619273924, 262935619342618⟩ ⟨245617357147984, 245617357276324⟩ = true)

theorem expBase337 : Contains FixedConstants.scale ⟨262917278932101, 262917278988709⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (337 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245583093633641, 245583093739394⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (337 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log337 (by decide :
    checkBase ⟨1638207706481648, 1638207708057920⟩ ⟨262917278932101, 262917278988709⟩ ⟨245583093633641, 245583093739394⟩ = true)

theorem expBase338 : Contains FixedConstants.scale ⟨262908149998977, 262908150080969⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (338 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245566039807999, 245566039961167⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (338 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log338 (by decide :
    checkBase ⟨1639041705868387, 1639041709752759⟩ ⟨262908149998977, 262908150080969⟩ ⟨245566039807999, 245566039961167⟩ = true)

theorem expBase340 : Contains FixedConstants.scale ⟨262889973843515, 262889973937451⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (340 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245532086564438, 245532086739906⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (340 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log340 (by decide :
    checkBase ⟨1640702329482528, 1640702334436504⟩ ⟨262889973843515, 262889973937451⟩ ⟨245532086564438, 245532086739906⟩ = true)

theorem expBase341 : Contains FixedConstants.scale ⟨262880926304367, 262880926374393⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (341 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245515186544203, 245515186675004⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (341 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log341 (by decide :
    checkBase ⟨1641528983101265, 1641528985859737⟩ ⟨262880926304367, 262880926374393⟩ ⟨245515186544203, 245515186675004⟩ = true)

theorem expBase343 : Contains FixedConstants.scale ⟨262862911449707, 262862911532293⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (343 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245481538086581, 245481538240832⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (343 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log343 (by decide :
    checkBase ⟨1643175039711327, 1643175043595703⟩ ⟨262862911449707, 262862911532293⟩ ⟨245481538086581, 245481538240832⟩ = true)

theorem expBase344 : Contains FixedConstants.scale ⟨262853943832125, 262853943927151⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (344 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245464789074752, 245464789252232⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (344 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log344 (by decide :
    checkBase ⟨1643994472002447, 1643994477012715⟩ ⟨262853943832125, 262853943927151⟩ ⟨245464789074752, 245464789252232⟩ = true)

theorem expBase346 : Contains FixedConstants.scale ⟨262836087475261, 262836087545882⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (346 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245431440075460, 245431440207350⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (346 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log346 (by decide :
    checkBase ⟨1645626216688631, 1645626219447101⟩ ⟨262836087475261, 262836087545882⟩ ⟨245431440075460, 245431440207350⟩ = true)

theorem expBase347 : Contains FixedConstants.scale ⟨262827198417967, 262827198476387⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (347 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245414839484103, 245414839593203⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (347 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log347 (by decide :
    checkBase ⟨1646438555408397, 1646438557040967⟩ ⟨262827198417967, 262827198476387⟩ ⟨245414839484103, 245414839593203⟩ = true)

theorem expBase349 : Contains FixedConstants.scale ⟨262809497779878, 262809497838536⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (349 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245381784663264, 245381784772802⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (349 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log349 (by decide :
    checkBase ⟨1648056232137191, 1648056233769759⟩ ⟨262809497779878, 262809497838536⟩ ⟨245381784663264, 245381784772802⟩ = true)

theorem expBase350 : Contains FixedConstants.scale ⟨262800685889758, 262800685984876⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (350 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245365329846433, 245365330024049⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (350 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log350 (by decide :
    checkBase ⟨1648861595748808, 1648861600702788⟩ ⟨262800685889758, 262800685984876⟩ ⟨245365329846433, 245365330024049⟩ = true)

theorem expBase352 : Contains FixedConstants.scale ⟨262783138292417, 262783138413022⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (352 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245332564115626, 245332564340819⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (352 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log352 (by decide :
    checkBase ⟨1650465444968159, 1650465452230227⟩ ⟨262783138292417, 262783138413022⟩ ⟨245332564115626, 245332564340819⟩ = true)

theorem expBase353 : Contains FixedConstants.scale ⟨262774402320893, 262774402380028⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (353 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245316252698666, 245316252809079⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (353 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log353 (by decide :
    checkBase ⟨1651263958889421, 1651263960521989⟩ ⟨262774402320893, 262774402380028⟩ ⟨245316252698666, 245316252809079⟩ = true)

theorem expBase355 : Contains FixedConstants.scale ⟨262757005174928, 262757005246002⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (355 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245283771137739, 245283771270435⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (355 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log355 (by decide :
    checkBase ⟨1652854216678738, 1652854219380914⟩ ⟨262757005174928, 262757005246002⟩ ⟨245283771137739, 245283771270435⟩ = true)

theorem expBase356 : Contains FixedConstants.scale ⟨262748343747902, 262748343832025⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (356 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245267600512966, 245267600670019⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (356 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log356 (by decide :
    checkBase ⟨1653645988704599, 1653645992588967⟩ ⟨262748343747902, 262748343832025⟩ ⟨245267600512966, 245267600670019⟩ = true)

theorem expBase358 : Contains FixedConstants.scale ⟨262731094514985, 262731094587029⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (358 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245235398299719, 245235398434213⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (358 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log358 (by decide :
    checkBase ⟨1655222884016001, 1655222886774469⟩ ⟨262731094514985, 262731094587029⟩ ⟨245235398299719, 245235398434213⟩ = true)

theorem expBase359 : Contains FixedConstants.scale ⟨262722506427058, 262722506486906⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (359 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245219366175730, 245219366287452⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (359 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log359 (by decide :
    checkBase ⟨1656008031465879, 1656008033098447⟩ ⟨262722506427058, 262722506486906⟩ ⟨245219366175730, 245219366287452⟩ = true)

theorem expBase361 : Contains FixedConstants.scale ⟨262705402603971, 262705402675756⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (361 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245187438556067, 245187438690064⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (361 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log361 (by decide :
    checkBase ⟨1657571784817576, 1657571787519752⟩ ⟨262705402603971, 262705402675756⟩ ⟨245187438556067, 245187438690064⟩ = true)

theorem expBase362 : Contains FixedConstants.scale ⟨262696886611792, 262696886684310⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (362 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245171542571855, 245171542707216⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (362 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log362 (by decide :
    checkBase ⟨1658350415931273, 1658350418689741⟩ ⟨262696886611792, 262696886684310⟩ ⟨245171542571855, 245171542707216⟩ = true)

theorem expBase364 : Contains FixedConstants.scale ⟨262679925786368, 262679925883747⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (364 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245139884964131, 245139885145885⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (364 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log364 (by decide :
    checkBase ⟨1659901245041473, 1659901250051745⟩ ⟨262679925786368, 262679925883747⟩ ⟨245139884964131, 245139885145885⟩ = true)

theorem expBase365 : Contains FixedConstants.scale ⟨262671480715659, 262671480787914⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (365 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245124122888842, 245124123023699⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (365 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log365 (by decide :
    checkBase ⟨1660673468838808, 1660673471540984⟩ ⟨262671480715659, 262671480787914⟩ ⟨245124122888842, 245124123023699⟩ = true)

theorem expBase367 : Contains FixedConstants.scale ⟨262654660554481, 262654660615277⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (367 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245092730860781, 245092730974244⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (367 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log367 (by decide :
    checkBase ⟨1662211587830241, 1662211589462809⟩ ⟨262654660554481, 262654660615277⟩ ⟨245092730860781, 245092730974244⟩ = true)

theorem expBase368 : Contains FixedConstants.scale ⟨262646285190618, 262646285300779⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (368 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245077100389435, 245077100595020⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (368 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log368 (by decide :
    checkBase ⟨1662977504354713, 1662977510490881⟩ ⟨262646285190618, 262646285300779⟩ ⟨245077100389435, 245077100595020⟩ = true)

theorem expBase370 : Contains FixedConstants.scale ⟨262629603382191, 262629603467348⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (370 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245045969551991, 245045969710903⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (370 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log370 (by decide :
    checkBase ⟨1664503118871392, 1664503122699470⟩ ⟨262629603382191, 262629603467348⟩ ⟨245045969551991, 245045969710903⟩ = true)

theorem expBase371 : Contains FixedConstants.scale ⟨262621296656860, 262621296730438⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (371 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨245030468653803, 245030468791103⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (371 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log371 (by decide :
    checkBase ⟨1665262836403125, 1665262839161597⟩ ⟨262621296656860, 262621296730438⟩ ⟨245030468653803, 245030468791103⟩ = true)

theorem expBase373 : Contains FixedConstants.scale ⟨262604750943488, 262604751004992⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (373 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244999594720565, 244999594835328⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (373 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log373 (by decide :
    checkBase ⟨1666776146939247, 1666776148571815⟩ ⟨262604750943488, 262604751004992⟩ ⟨244999594720565, 244999594835328⟩ = true)

theorem expBase374 : Contains FixedConstants.scale ⟨262596511699374, 262596511785615⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (374 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244984221199755, 244984221360670⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (374 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log374 (by decide :
    checkBase ⟨1667529760670879, 1667529764555251⟩ ⟨262596511699374, 262596511785615⟩ ⟨244984221199755, 244984221360670⟩ = true)

theorem expBase376 : Contains FixedConstants.scale ⟨262580099885108, 262580099983892⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (376 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244953600001712, 244953600186018⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (376 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log376 (by decide :
    checkBase ⟨1669030963529819, 1669030968540089⟩ ⟨262580099885108, 262580099983892⟩ ⟨244953600001712, 244953600186018⟩ = true)

theorem expBase377 : Contains FixedConstants.scale ⟨262571927083321, 262571927157606⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (377 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244938351884545, 244938352023138⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (377 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log377 (by decide :
    checkBase ⟨1669778574593997, 1669778577352469⟩ ⟨262571927083321, 262571927157606⟩ ⟨244938351884545, 244938352023138⟩ = true)

theorem expBase379 : Contains FixedConstants.scale ⟨262555647054538, 262555647116749⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (379 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244907979408378, 244907979524438⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (379 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log379 (by decide :
    checkBase ⟨1671267864223173, 1671267865855741⟩ ⟨262555647054538, 262555647116749⟩ ⟨244907979408378, 244907979524438⟩ = true)

theorem expBase380 : Contains FixedConstants.scale ⟨262547539583661, 262547539682297⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (380 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244892854586829, 244892854770837⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (380 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log380 (by decide :
    checkBase ⟨1672009562534808, 1672009567488784⟩ ⟨262547539583661, 262547539682297⟩ ⟨244892854586829, 244892854770837⟩ = true)

theorem expBase382 : Contains FixedConstants.scale ⟨262531389246803, 262531389321673⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (382 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244862726858686, 244862726998349⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (382 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log382 (by decide :
    checkBase ⟨1673487125958327, 1673487128716795⟩ ⟨262531389246803, 262531389321673⟩ ⟨244862726858686, 244862726998349⟩ = true)

theorem expBase383 : Contains FixedConstants.scale ⟨262523346130375, 262523346193057⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (383 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244847723477507, 244847723594432⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (383 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log383 (by decide :
    checkBase ⟨1674223009232413, 1674223010864981⟩ ⟨262523346130375, 262523346193057⟩ ⟨244847723477507, 244847723594432⟩ = true)

theorem expBase385 : Contains FixedConstants.scale ⟨262507323417001, 262507323504528⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (385 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244817836572359, 244817836735617⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (385 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log385 (by decide :
    checkBase ⟨1675689026937159, 1675689030821535⟩ ⟨262507323417001, 262507323504528⟩ ⟨244817836572359, 244817836735617⟩ = true)

theorem expBase386 : Contains FixedConstants.scale ⟨262499343623789, 262499343699129⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (386 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244802952675087, 244802952815610⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (386 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log386 (by decide :
    checkBase ⟨1676419183478091, 1676419186236561⟩ ⟨262499343623789, 262499343699129⟩ ⟨244802952675087, 244802952815610⟩ = true)

theorem expBase388 : Contains FixedConstants.scale ⟨262483446574086, 262483446661963⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (388 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244773302872442, 244773303036338⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (388 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log388 (by decide :
    checkBase ⟨1677873837195055, 1677873841079423⟩ ⟨262483446574086, 262483446661963⟩ ⟨244773302872442, 244773303036338⟩ = true)

theorem expBase389 : Contains FixedConstants.scale ⟨262475529126308, 262475529189694⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (389 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244758536603254, 244758536721470⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (389 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log389 (by decide :
    checkBase ⟨1678598356035517, 1678598357668085⟩ ⟨262475529126308, 262475529189694⟩ ⟨244758536603254, 244758536721470⟩ = true)

theorem expBase391 : Contains FixedConstants.scale ⟨262459755789510, 262459755865433⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (391 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244729120201331, 244729120342920⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (391 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log391 (by decide :
    checkBase ⟨1680041820057433, 1680041822815905⟩ ⟨262459755789510, 262459755865433⟩ ⟨244729120201331, 244729120342920⟩ = true)

theorem expBase392 : Contains FixedConstants.scale ⟨262451899689477, 262451899802425⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (392 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244714469668193, 244714469878823⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (392 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log392 (by decide :
    checkBase ⟨1680760784214559, 1680760790350731⟩ ⟨262451899689477, 262451899802425⟩ ⟨244714469668193, 244714469878823⟩ = true)

theorem expBase394 : Contains FixedConstants.scale ⟨262436248190501, 262436248266776⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (394 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244685283108148, 244685283250380⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (394 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log394 (by decide :
    checkBase ⟨1682193231624643, 1682193234383111⟩ ⟨262436248190501, 262436248266776⟩ ⟨244685283108148, 244685283250380⟩ = true)

theorem expBase395 : Contains FixedConstants.scale ⟨262428452548729, 262428452624505⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (395 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244670746621695, 244670746762993⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (395 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log395 (by decide :
    checkBase ⟨1682906730075124, 1682906732777300⟩ ⟨262428452548729, 262428452624505⟩ ⟨244670746621695, 244670746762993⟩ = true)

theorem expBase397 : Contains FixedConstants.scale ⟨262412920993944, 262412921058266⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (397 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244641786311823, 244641786431756⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (397 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log397 (by decide :
    checkBase ⟨1684328324422685, 1684328326055253⟩ ⟨262412920993944, 262412921058266⟩ ⟨244641786311823, 244641786431756⟩ = true)

theorem expBase398 : Contains FixedConstants.scale ⟨262405184867649, 262405184944390⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (398 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244627362084148, 244627362227233⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (398 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log398 (by decide :
    checkBase ⟨1685036437382141, 1685036440140611⟩ ⟨262405184867649, 262405184944390⟩ ⟨244627362084148, 244627362227233⟩ = true)

theorem expBase400 : Contains FixedConstants.scale ⟨262389771425149, 262389771550706⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (400 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244598624549545, 244598624783634⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (400 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log400 (by decide :
    checkBase ⟨1686447340252040, 1686447347457816⟩ ⟨262389771425149, 262389771550706⟩ ⟨244598624549545, 244598624783634⟩ = true)

theorem expBase401 : Contains FixedConstants.scale ⟨262382093960482, 262382094025273⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (401 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244584310959393, 244584311080187⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (401 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log401 (by decide :
    checkBase ⟨1687150152333855, 1687150153966425⟩ ⟨262382093960482, 262382094025273⟩ ⟨244584310959393, 244584311080187⟩ = true)

theorem expBase403 : Contains FixedConstants.scale ⟨262366796904976, 262366796982299⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (403 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244555792925556, 244555793069704⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (403 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log403 (by decide :
    checkBase ⟨1688550527677811, 1688550530436283⟩ ⟨262366796904976, 262366796982299⟩ ⟨244555792925556, 244555793069704⟩ = true)

theorem expBase404 : Contains FixedConstants.scale ⟨262359177151925, 262359177241662⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (404 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244541588173188, 244541588340475⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (404 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log404 (by decide :
    checkBase ⟨1689248111057349, 1689248114941717⟩ ⟨262359177151925, 262359177241662⟩ ⟨244541588173188, 244541588340475⟩ = true)

theorem expBase406 : Contains FixedConstants.scale ⟨262343994737396, 262343994827364⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (406 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244513286328551, 244513286496258⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (406 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log406 (by decide :
    checkBase ⟨1690638113767083, 1690638117651455⟩ ⟨262343994737396, 262343994827364⟩ ⟨244513286328551, 244513286496258⟩ = true)

theorem expBase407 : Contains FixedConstants.scale ⟨262336431887377, 262336431965164⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (407 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244499188878678, 244499189023675⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (407 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log407 (by decide :
    checkBase ⟨1691330550059743, 1691330552818217⟩ ⟨262336431887377, 262336431965164⟩ ⟨244499188878678, 244499189023675⟩ = true)

theorem expBase409 : Contains FixedConstants.scale ⟨262321362418348, 262321362484070⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (409 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244471100007424, 244471100129925⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (409 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log409 (by decide :
    checkBase ⟨1692710332669799, 1692710334302367⟩ ⟨262321362418348, 262321362484070⟩ ⟨244471100007424, 244471100129925⟩ = true)

theorem expBase410 : Contains FixedConstants.scale ⟨262313855602798, 262313855692613⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (410 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244457108213700, 244457108381103⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (410 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log410 (by decide :
    checkBase ⟨1693397694494638, 1693397698322714⟩ ⟨262313855602798, 262313855692613⟩ ⟨244457108213700, 244457108381103⟩ = true)

theorem expBase412 : Contains FixedConstants.scale ⟨262298897408031, 262298897498693⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (412 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244429229146692, 244429229315664⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (412 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log412 (by decide :
    checkBase ⟨1694767405084699, 1694767408969069⟩ ⟨262298897408031, 262298897498693⟩ ⟨244429229146692, 244429229315664⟩ = true)

theorem expBase413 : Contains FixedConstants.scale ⟨262291445843037, 262291445921520⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (413 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244415341521285, 244415341667554⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (413 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log413 (by decide :
    checkBase ⟨1695449769561725, 1695449772320197⟩ ⟨262291445843037, 262291445921520⟩ ⟨244415341521285, 244415341667554⟩ = true)

theorem expBase415 : Contains FixedConstants.scale ⟨262276597307577, 262276597385676⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (415 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244387669195734, 244387669341279⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (415 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log415 (by decide :
    checkBase ⟨1696809554731076, 1696809557433252⟩ ⟨262276597307577, 262276597385676⟩ ⟨244387669195734, 244387669341279⟩ = true)

theorem expBase416 : Contains FixedConstants.scale ⟨262269200141738, 262269200269743⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (416 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244373884125746, 244373884364289⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (416 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log416 (by decide :
    checkBase ⟨1697486989544705, 1697486996806773⟩ ⟨262269200141738, 262269200269743⟩ ⟨244373884125746, 244373884364289⟩ = true)

theorem expBase418 : Contains FixedConstants.scale ⟨262254459695962, 262254459787316⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (418 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244346415564752, 244346415734985⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (418 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log418 (by decide :
    checkBase ⟨1698836993723159, 1698836997607531⟩ ⟨262254459695962, 262254459787316⟩ ⟨244346415564752, 244346415734985⟩ = true)

theorem expBase419 : Contains FixedConstants.scale ⟨262247116212745, 262247116279629⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (419 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244332731689315, 244332731813946⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (419 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log419 (by decide :
    checkBase ⟨1699509575745149, 1699509577377717⟩ ⟨262247116212745, 262247116279629⟩ ⟨244332731689315, 244332731813946⟩ = true)

theorem expBase421 : Contains FixedConstants.scale ⟨262232482267496, 262232482334610⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (421 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244305463880936, 244305464005989⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (421 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log421 (by decide :
    checkBase ⟨1700849935309911, 1700849936942479⟩ ⟨262232482267496, 262232482334610⟩ ⟨244305463880936, 244305464005989⟩ = true)

theorem expBase422 : Contains FixedConstants.scale ⟨262225191642907, 262225191722430⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (422 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244291879639601, 244291879787771⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (422 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log422 (by decide :
    checkBase ⟨1701517728599245, 1701517731357713⟩ ⟨262225191642907, 262225191722430⟩ ⟨244291879639601, 244291879787771⟩ = true)

theorem expBase424 : Contains FixedConstants.scale ⟨262210662684484, 262210662788820⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (424 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244264809713841, 244264809908232⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (424 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log424 (by decide :
    checkBase ⟨1702848580906357, 1702848585916625⟩ ⟨262210662684484, 262210662788820⟩ ⟨244264809713841, 244264809908232⟩ = true)

theorem expBase425 : Contains FixedConstants.scale ⟨262203424197973, 262203424289519⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (425 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244251323739569, 244251323910126⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (425 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log425 (by decide :
    checkBase ⟨1703511655954760, 1703511659782840⟩ ⟨262203424197973, 262203424289519⟩ ⟨244251323739569, 244251323910126⟩ = true)

theorem expBase427 : Contains FixedConstants.scale ⟨262188998769331, 262188998849430⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (427 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244224448933267, 244224449082490⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (427 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log427 (by decide :
    checkBase ⟨1704833137680161, 1704833140438633⟩ ⟨262188998769331, 262188998849430⟩ ⟨244224448933267, 244224449082490⟩ = true)

theorem expBase428 : Contains FixedConstants.scale ⟨262181811659870, 262181811752373⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (428 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244211059784232, 244211059956558⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (428 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log428 (by decide :
    checkBase ⟨1705491558415597, 1705491562299965⟩ ⟨262181811659870, 262181811752373⟩ ⟨244211059784232, 244211059956558⟩ = true)

theorem expBase430 : Contains FixedConstants.scale ⟨262167488280568, 262167488373301⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (430 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244184377291893, 244184377464638⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (430 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log430 (by decide :
    checkBase ⟨1706803798474679, 1706803802359051⟩ ⟨262167488280568, 262167488373301⟩ ⟨244184377291893, 244184377464638⟩ = true)

theorem expBase431 : Contains FixedConstants.scale ⟨262160351859095, 262160351927366⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (431 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244171083660960, 244171083788134⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (431 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log431 (by decide :
    checkBase ⟨1707457632564387, 1707457634196955⟩ ⟨262160351859095, 262160351927366⟩ ⟨244171083660960, 244171083788134⟩ = true)

theorem expBase433 : Contains FixedConstants.scale ⟨262146129109913, 262146129178413⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (433 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244144590792356, 244144590919949⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (433 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log433 (by decide :
    checkBase ⟨1708760759784115, 1708760761416683⟩ ⟨262146129109913, 262146129178413⟩ ⟨244144590792356, 244144590919949⟩ = true)

theorem expBase434 : Contains FixedConstants.scale ⟨262139042627405, 262139042720597⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (434 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244131391261292, 244131391434874⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (434 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log434 (by decide :
    checkBase ⟨1709410066850897, 1709410070735269⟩ ⟨262139042627405, 262139042720597⟩ ⟨244131391261292, 244131391434874⟩ = true)

theorem expBase436 : Contains FixedConstants.scale ⟨262124919111950, 262124919205369⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (436 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244105085369903, 244105085543898⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (436 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log436 (by decide :
    checkBase ⟨1710704206954583, 1710704210838951⟩ ⟨262124919111950, 262124919205369⟩ ⟨244105085369903, 244105085543898⟩ = true)

theorem expBase437 : Contains FixedConstants.scale ⟨262117881920913, 262117882002161⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (437 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244091978710179, 244091978861501⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (437 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log437 (by decide :
    checkBase ⟨1711349053109713, 1711349055868185⟩ ⟨262117881920913, 262117882002161⟩ ⟨244091978710179, 244091978861501⟩ = true)

theorem expBase439 : Contains FixedConstants.scale ⟨262103856278071, 262103856347263⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (439 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244065857216340, 244065857345201⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (439 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log439 (by decide :
    checkBase ⟨1712634329769449, 1712634331402017⟩ ⟨262103856278071, 262103856347263⟩ ⟨244065857216340, 244065857345201⟩ = true)

theorem expBase440 : Contains FixedConstants.scale ⟨262096867652688, 262096867771137⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (440 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244052842054112, 244052842274702⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (440 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log440 (by decide :
    checkBase ⟨1713274771440391, 1713274777576563⟩ ⟨262096867652688, 262096867771137⟩ ⟨244052842054112, 244052842274702⟩ = true)

theorem expBase442 : Contains FixedConstants.scale ⟨262082938543277, 262082938637383⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (442 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244026902420128, 244026902595374⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (442 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log442 (by decide :
    checkBase ⟨1714551305247425, 1714551309131797⟩ ⟨262082938543277, 262082938637383⟩ ⟨244026902420128, 244026902595374⟩ = true)

theorem expBase443 : Contains FixedConstants.scale ⟨262075997888610, 262075997958261⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (443 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨244013977625850, 244013977755552⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (443 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log443 (by decide :
    checkBase ⟨1715187408286325, 1715187409918893⟩ ⟨262075997888610, 262075997958261⟩ ⟨244013977625850, 244013977755552⟩ = true)

theorem expBase445 : Contains FixedConstants.scale ⟨262062163975678, 262062164057842⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (445 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243988217319266, 243988217472262⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (445 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log445 (by decide :
    checkBase ⟨1716455315176831, 1716455317935303⟩ ⟨262062163975678, 262062164057842⟩ ⟨243988217319266, 243988217472262⟩ = true)

theorem expBase446 : Contains FixedConstants.scale ⟨262055270593209, 262055270675488⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (446 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243975381571033, 243975381724238⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (446 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log446 (by decide :
    checkBase ⟨1717087133562585, 1717087136321053⟩ ⟨262055270593209, 262055270675488⟩ ⟨243975381571033, 243975381724238⟩ = true)

theorem expBase448 : Contains FixedConstants.scale ⟨262041530585462, 262041530729385⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (448 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243949798145492, 243949798413465⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (448 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log448 (by decide :
    checkBase ⟨1718346528717791, 1718346537105759⟩ ⟨262041530585462, 262041530729385⟩ ⟨243949798145492, 243949798413465⟩ = true)

theorem expBase449 : Contains FixedConstants.scale ⟨262034683887879, 262034683958218⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (449 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨243937050328997, 243937050459960⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (449 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log449 (by decide :
    checkBase ⟨1718974124276809, 1718974125909377⟩ ⟨262034683887879, 262034683958218⟩ ⟨243937050328997, 243937050459960⟩ = true)

end F8Direct.FixedExpBase
