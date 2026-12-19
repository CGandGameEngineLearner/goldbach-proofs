import Conjectures.Goldbach.F8Direct.FixedExpKernel
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs12
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs13
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs14
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs15

namespace F8Direct.FixedExpBase
open FixedPoint FixedExp

theorem expBase601 : Contains FixedConstants.scale ⟨261140875938887, 261140876026126⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (601 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242275735779632, 242275735941507⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (601 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log601 (by decide :
    checkBase ⟨1801044359357333, 1801044360989901⟩ ⟨261140875938887, 261140876026126⟩ ⟨242275735779632, 242275735941507⟩ = true)

theorem expBase602 : Contains FixedConstants.scale ⟨261135788285803, 261135788398243⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (602 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242266295642138, 242266295850769⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (602 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log602 (by decide :
    checkBase ⟨1801512313412662, 1801512317353330⟩ ⟨261135788285803, 261135788398243⟩ ⟨242266295642138, 242266295850769⟩ = true)

theorem expBase604 : Contains FixedConstants.scale ⟨261125638606751, 261125638718794⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (604 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242247463467689, 242247463675576⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (604 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log604 (by decide :
    checkBase ⟨1802445896280873, 1802445900165241⟩ ⟨261125638606751, 261125638718794⟩ ⟨242247463467689, 242247463675576⟩ = true)

theorem expBase605 : Contains FixedConstants.scale ⟨261120576509915, 261120576622677⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (605 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242238071297401, 242238071506618⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (605 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log605 (by decide :
    checkBase ⟨1802911529100974, 1802911533041646⟩ ⟨261120576509915, 261120576622677⟩ ⟨242238071297401, 242238071506618⟩ = true)

theorem expBase607 : Contains FixedConstants.scale ⟨261110477676457, 261110477764342⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (607 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242219334553892, 242219334716946⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (607 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log607 (by decide :
    checkBase ⟨1803840491391153, 1803840493023721⟩ ⟨261110477676457, 261110477764342⟩ ⟨242219334553892, 242219334716946⟩ = true)

theorem expBase608 : Contains FixedConstants.scale ⟨261105440839843, 261105440989034⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (608 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242209989793340, 242209990070130⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (608 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log608 (by decide :
    checkBase ⟨1804303821976023, 1804303829238091⟩ ⟨261105440839843, 261105440989034⟩ ⟨242209989793340, 242209990070130⟩ = true)

theorem expBase610 : Contains FixedConstants.scale ⟨261095392341543, 261095392454230⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (610 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242191347517406, 242191347726463⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (610 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log610 (by decide :
    checkBase ⟨1805228208655625, 1805228212539997⟩ ⟨261095392341543, 261095392454230⟩ ⟨242191347517406, 242191347726463⟩ = true)

theorem expBase611 : Contains FixedConstants.scale ⟨261090380581563, 261090380682732⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (611 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242182049817875, 242182050005560⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (611 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log611 (by decide :
    checkBase ⟨1805689265766948, 1805689268581718⟩ ⟨261090380581563, 261090380682732⟩ ⟨242182049817875, 242182050005560⟩ = true)

theorem expBase613 : Contains FixedConstants.scale ⟨261080381904661, 261080381993193⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (613 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242163501040279, 242163501204515⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (613 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log613 (by decide :
    checkBase ⟨1806609120041249, 1806609121673817⟩ ⟨261080381904661, 261080381993193⟩ ⟨242163501040279, 242163501204515⟩ = true)

theorem expBase614 : Contains FixedConstants.scale ⟨261075394926662, 261075395027540⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (614 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242154249847148, 242154250034283⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (614 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log614 (by decide :
    checkBase ⟨1807067921497909, 1807067924256377⟩ ⟨261075394926662, 261075395027540⟩ ⟨242154249847148, 242154250034283⟩ = true)

theorem expBase616 : Contains FixedConstants.scale ⟨261065445568837, 261065445707254⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (616 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242135793620176, 242135793876938⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (616 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log616 (by decide :
    checkBase ⟨1807983286378374, 1807983292570842⟩ ⟨261065445568837, 261065445707254⟩ ⟨242135793620176, 242135793876938⟩ = true)

theorem expBase617 : Contains FixedConstants.scale ⟨261060483173075, 261060483262037⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (617 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242126588555036, 242126588720056⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (617 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log617 (by decide :
    checkBase ⟨1808439858050897, 1808439859683465⟩ ⟨261060483173075, 261060483262037⟩ ⟨242126588555036, 242126588720056⟩ = true)

theorem expBase619 : Contains FixedConstants.scale ⟨261050582696496, 261050582785673⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (619 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242108224050881, 242108224216294⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (619 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log619 (by decide :
    checkBase ⟨1809350781100653, 1809350782733221⟩ ⟨261050582696496, 261050582785673⟩ ⟨242108224050881, 242108224216294⟩ = true)

theorem expBase620 : Contains FixedConstants.scale ⟨261045644569485, 261045644695479⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (620 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242099064524473, 242099064758173⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (620 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log620 (by decide :
    checkBase ⟨1809805137826361, 1809805142836633⟩ ⟨261045644569485, 261045644695479⟩ ⟨242099064524473, 242099064758173⟩ = true)

theorem expBase622 : Contains FixedConstants.scale ⟨261035792492732, 261035792594468⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (622 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242080790834750, 242080791023448⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (622 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log622 (by decide :
    checkBase ⟨1810711661399965, 1810711664158433⟩ ⟨261035792492732, 261035792594468⟩ ⟨242080790834750, 242080791023448⟩ = true)

theorem expBase623 : Contains FixedConstants.scale ⟨261030878460005, 261030878562460⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (623 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242071676515827, 242071676705855⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (623 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log623 (by decide :
    checkBase ⟨1811163830114814, 1811163832929582⟩ ⟨261030878460005, 261030878562460⟩ ⟨242071676515827, 242071676705855⟩ = true)

theorem expBase625 : Contains FixedConstants.scale ⟨261021074279089, 261021074405005⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (625 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242053492690564, 242053492924098⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (625 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log625 (by decide :
    checkBase ⟨1812065993196504, 1812065998150488⟩ ⟨261021074279089, 261021074405005⟩ ⟨242053492690564, 242053492924098⟩ = true)

theorem expBase626 : Contains FixedConstants.scale ⟨261016184102729, 261016184204891⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (626 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242044423130315, 242044423319789⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (626 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log626 (by decide :
    checkBase ⟨1812515994352315, 1812515997110783⟩ ⟨261016184102729, 261016184204891⟩ ⟨242044423130315, 242044423319789⟩ = true)

theorem expBase628 : Contains FixedConstants.scale ⟨261006427385607, 261006427500219⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (628 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242026328353255, 242026328565811⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (628 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log628 (by decide :
    checkBase ⟨1813413841366309, 1813413845250677⟩ ⟨261006427385607, 261006427500219⟩ ⟨242026328353255, 242026328565811⟩ = true)

theorem expBase629 : Contains FixedConstants.scale ⟨261001560818505, 261001560920988⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (629 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨242017303085957, 242017303276016⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (629 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log629 (by decide :
    checkBase ⟨1813861694015327, 1813861696773801⟩ ⟨261001560818505, 261001560920988⟩ ⟨242017303085957, 242017303276016⟩ = true)

theorem expBase631 : Contains FixedConstants.scale ⟨260991851117371, 260991851207835⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (631 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241999296511863, 241999296679626⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (631 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log631 (by decide :
    checkBase ⟨1814755266683369, 1814755268315939⟩ ⟨260991851117371, 260991851207835⟩ ⟨241999296511863, 241999296679626⟩ = true)

theorem expBase632 : Contains FixedConstants.scale ⟨260987007915198, 260987008042470⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (632 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241990315077087, 241990315313105⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (632 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log632 (by decide :
    checkBase ⟨1815200989516339, 1815200994526607⟩ ⟨260987007915198, 260987008042470⟩ ⟨241990315077087, 241990315313105⟩ = true)

theorem expBase634 : Contains FixedConstants.scale ⟨260977344775802, 260977344878819⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (634 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241972395849031, 241972396040062⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (634 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log634 (by decide :
    checkBase ⟨1816090327801385, 1816090330559853⟩ ⟨260977344775802, 260977344878819⟩ ⟨241972395849031, 241972396040062⟩ = true)

theorem expBase635 : Contains FixedConstants.scale ⟨260972524758910, 260972524862034⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (635 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241963457906421, 241963458097647⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (635 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log635 (by decide :
    checkBase ⟨1816533944877773, 1816533947636245⟩ ⟨260972524758910, 260972524862034⟩ ⟨241963457906421, 241963458097647⟩ = true)

theorem expBase637 : Contains FixedConstants.scale ⟨260962907714719, 260962907830900⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (637 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241945625144953, 241945625360383⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (637 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log637 (by decide :
    checkBase ⟨1817419086451688, 1817419090392360⟩ ⟨260962907714719, 260962907830900⟩ ⟨241945625144953, 241945625360383⟩ = true)

theorem expBase638 : Contains FixedConstants.scale ⟨260958110645299, 260958110761586⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (638 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241936730246422, 241936730462045⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (638 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log638 (by decide :
    checkBase ⟨1817860615930898, 1817860619871566⟩ ⟨260958110645299, 260958110761586⟩ ⟨241936730246422, 241936730462045⟩ = true)

theorem expBase640 : Contains FixedConstants.scale ⟨260948539255724, 260948539432771⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (640 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241918983120456, 241918983448729⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (640 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log640 (by decide :
    checkBase ⟨1818741599693255, 1818741609207123⟩ ⟨260948539255724, 260948539432771⟩ ⟨241918983120456, 241918983448729⟩ = true)

theorem expBase641 : Contains FixedConstants.scale ⟨260943764960659, 260943765052190⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (641 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241910130937994, 241910131107704⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (641 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log641 (by decide :
    checkBase ⟨1819181065045123, 1819181066677691⟩ ⟨260943764960659, 260943765052190⟩ ⟨241910130937994, 241910131107704⟩ = true)

theorem expBase643 : Contains FixedConstants.scale ⟨260934238850162, 260934238941905⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (643 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241892468737295, 241892468907392⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (643 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log643 (by decide :
    checkBase ⟨1820057934840605, 1820057936473173⟩ ⟨260934238850162, 260934238941905⟩ ⟨241892468737295, 241892468907392⟩ = true)

theorem expBase644 : Contains FixedConstants.scale ⟨260929487011824, 260929487140979⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (644 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241883658675070, 241883658914526⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (644 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log644 (by decide :
    checkBase ⟨1820495345764928, 1820495350831496⟩ ⟨260929487011824, 260929487140979⟩ ⟨241883658675070, 241883658914526⟩ = true)

theorem expBase646 : Contains FixedConstants.scale ⟨260920005733337, 260920005849861⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (646 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241866080557019, 241866080773049⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (646 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log646 (by decide :
    checkBase ⟨1821368137678743, 1821368141563115⟩ ⟨260920005733337, 260920005849861⟩ ⟨241866080557019, 241866080773049⟩ = true)

theorem expBase647 : Contains FixedConstants.scale ⟨260915276233915, 260915276326083⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (647 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241857312389797, 241857312560670⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (647 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log647 (by decide :
    checkBase ⟨1821803521686023, 1821803523318591⟩ ⟨260915276233915, 260915276326083⟩ ⟨241857312389797, 241857312560670⟩ = true)

theorem expBase649 : Contains FixedConstants.scale ⟨260905839350517, 260905839455741⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (649 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241839817530823, 241839817725893⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (649 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log649 (by decide :
    checkBase ⟨1822672271725540, 1822672274540308⟩ ⟨260905839350517, 260905839455741⟩ ⟨241839817530823, 241839817725893⟩ = true)

theorem expBase650 : Contains FixedConstants.scale ⟨260901131927808, 260901132056986⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (650 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241831090765783, 241831091005256⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (650 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log650 (by decide :
    checkBase ⟨1823105642489169, 1823105647499445⟩ ⟨260901131927808, 260901132056986⟩ ⟨241831090765783, 241831091005256⟩ = true)

theorem expBase652 : Contains FixedConstants.scale ⟨260891739053502, 260891739170662⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (652 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241813678436957, 241813678654143⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (652 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log652 (by decide :
    checkBase ⟨1823970390204483, 1823970394088853⟩ ⟨260891739053502, 260891739170662⟩ ⟨241813678436957, 241813678654143⟩ = true)

theorem expBase653 : Contains FixedConstants.scale ⟨260887053551125, 260887053643931⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (653 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241804992777572, 241804992949609⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (653 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log653 (by decide :
    checkBase ⟨1824401770689465, 1824401772322033⟩ ⟨260887053551125, 260887053643931⟩ ⟨241804992777572, 241804992949609⟩ = true)

theorem expBase655 : Contains FixedConstants.scale ⟨260877704255012, 260877704360259⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (655 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241787662166947, 241787662362039⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (655 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log655 (by decide :
    checkBase ⟨1825262550542677, 1825262553301149⟩ ⟨260877704255012, 260877704360259⟩ ⟨241787662166947, 241787662362039⟩ = true)

theorem expBase656 : Contains FixedConstants.scale ⟨260873040416788, 260873040558827⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (656 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241779017131801, 241779017395087⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (656 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log656 (by decide :
    checkBase ⟨1825691953935853, 1825691960072021⟩ ⟨260873040416788, 260873040558827⟩ ⟨241779017131801, 241779017395087⟩ = true)

theorem expBase658 : Contains FixedConstants.scale ⟨260863734328720, 260863734447124⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (658 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241761767540271, 241761767759740⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (658 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log658 (by decide :
    checkBase ⟨1826548804940034, 1826548808880704⟩ ⟨260863734328720, 260863734447124⟩ ⟨241761767540271, 241761767759740⟩ = true)

theorem expBase659 : Contains FixedConstants.scale ⟨260859092017277, 260859092110719⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (659 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241753162868285, 241753163041483⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (659 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log659 (by decide :
    checkBase ⟨1826976254887429, 1826976256519997⟩ ⟨260859092017277, 260859092110719⟩ ⟨241753162868285, 241753163041483⟩ = true)

theorem expBase661 : Contains FixedConstants.scale ⟨260849828712379, 260849828806033⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (661 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241735993495515, 241735993669099⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (661 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log661 (by decide :
    checkBase ⟨1827829210015001, 1827829211647569⟩ ⟨260849828712379, 260849828806033⟩ ⟨241735993495515, 241735993669099⟩ = true)

theorem expBase662 : Contains FixedConstants.scale ⟨260845207682068, 260845207788056⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (662 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241727428725017, 241727428921458⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (662 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log662 (by decide :
    checkBase ⟨1828254719701953, 1828254722460421⟩ ⟨260845207682068, 260845207788056⟩ ⟨241727428725017, 241727428921458⟩ = true)

theorem expBase664 : Contains FixedConstants.scale ⟨260835986770485, 260835986901137⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (664 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241710338835803, 241710339077948⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (664 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log664 (by decide :
    checkBase ⟨1829103814172291, 1829103819182559⟩ ⟨260835986770485, 260835986901137⟩ ⟨241710338835803, 241710339077948⟩ = true)

theorem expBase665 : Contains FixedConstants.scale ⟨260831386858743, 260831386977273⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (665 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241701813659230, 241701813878905⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (665 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log665 (by decide :
    checkBase ⟨1829527403945023, 1829527407829399⟩ ⟨260831386858743, 260831386977273⟩ ⟨241701813659230, 241701813878905⟩ = true)

theorem expBase667 : Contains FixedConstants.scale ⟨260822207986451, 260822208093577⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (667 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241684802584982, 241684802783515⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (667 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log667 (by decide :
    checkBase ⟨1830372675317452, 1830372678132220⟩ ⟨260822207986451, 260822208093577⟩ ⟨241684802584982, 241684802783515⟩ = true)

theorem expBase668 : Contains FixedConstants.scale ⟨260817628978328, 260817629097174⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (668 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241676316597778, 241676316818027⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (668 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log668 (by decide :
    checkBase ⟨1830794360217671, 1830794364102039⟩ ⟨260817628978328, 260817629097174⟩ ⟨241676316597778, 241676316818027⟩ = true)

theorem expBase670 : Contains FixedConstants.scale ⟨260808491742458, 260808491861514⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (670 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241659383579587, 241659383800217⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (670 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log670 (by decide :
    checkBase ⟨1831635840595537, 1831635844479909⟩ ⟨260808491742458, 260808491861514⟩ ⟨241659383579587, 241659383800217⟩ = true)

theorem expBase671 : Contains FixedConstants.scale ⟨260803933473045, 260803933580592⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (671 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241650936470039, 241650936669338⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (671 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log671 (by decide :
    checkBase ⟨1832055639843976, 1832055642658744⟩ ⟨260803933473045, 260803933580592⟩ ⟨241650936470039, 241650936669338⟩ = true)

theorem expBase673 : Contains FixedConstants.scale ⟨260794837511970, 260794837606891⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (673 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241634080825629, 241634081001524⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (673 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log673 (by decide :
    checkBase ⟨1832893364185349, 1832893365817917⟩ ⟨260794837511970, 260794837606891⟩ ⟨241634080825629, 241634081001524⟩ = true)

theorem expBase674 : Contains FixedConstants.scale ⟨260790299772307, 260790299879558⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (674 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241625672200490, 241625672399230⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (674 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log674 (by decide :
    checkBase ⟨1833311292395095, 1833311295153563⟩ ⟨260790299772307, 260790299879558⟩ ⟨241625672200490, 241625672399230⟩ = true)

theorem expBase676 : Contains FixedConstants.scale ⟨260781244691410, 260781244823931⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (676 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241608893186654, 241608893432212⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (676 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log676 (by decide :
    checkBase ⟨1834145291781834, 1834145296848402⟩ ⟨260781244691410, 260781244823931⟩ ⟨241608893186654, 241608893432212⟩ = true)

theorem expBase677 : Contains FixedConstants.scale ⟨260776727334778, 260776727430121⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (677 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241600522768113, 241600522944778⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (677 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log677 (by decide :
    checkBase ⟨1834561368928495, 1834561370561063⟩ ⟨260776727334778, 260776727430121⟩ ⟨241600522768113, 241600522944778⟩ = true)

theorem expBase679 : Contains FixedConstants.scale ⟨260767712795201, 260767712903589⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (679 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241583819745160, 241583819945990⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (679 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log679 (by decide :
    checkBase ⟨1835391678605270, 1835391681420038⟩ ⟨260767712795201, 260767712903589⟩ ⟨241583819745160, 241583819945990⟩ = true)

theorem expBase680 : Contains FixedConstants.scale ⟨260763215579367, 260763215723918⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (680 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241575487078518, 241575487346348⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (680 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log680 (by decide :
    checkBase ⟨1835805915395975, 1835805921532147⟩ ⟨260763215579367, 260763215723918⟩ ⟨241575487078518, 241575487346348⟩ = true)

theorem expBase682 : Contains FixedConstants.scale ⟨260754241233975, 260754241354900⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (682 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241558859391609, 241558859615657⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (682 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log682 (by decide :
    checkBase ⟨1836632569014712, 1836632572955380⟩ ⟨260754241233975, 260754241354900⟩ ⟨241558859391609, 241558859615657⟩ = true)

theorem expBase683 : Contains FixedConstants.scale ⟨260749764047197, 260749764143782⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (683 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241550564264048, 241550564442996⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (683 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log683 (by decide :
    checkBase ⟨1837044987785438, 1837044989474302⟩ ⟨260749764047197, 260749764143782⟩ ⟨241550564264048, 241550564442996⟩ = true)

theorem expBase685 : Contains FixedConstants.scale ⟨260740829506118, 260740829614524⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (685 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241534011179348, 241534011380190⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (685 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log685 (by decide :
    checkBase ⟨1837868014049123, 1837868016807595⟩ ⟨260740829506118, 260740829614524⟩ ⟨241534011179348, 241534011380190⟩ = true)

theorem expBase686 : Contains FixedConstants.scale ⟨260736372117825, 260736372251390⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (686 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241525753157975, 241525753405425⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (686 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log686 (by decide :
    checkBase ⟨1838278625624774, 1838278630691346⟩ ⟨260736372117825, 260736372251390⟩ ⟨241525753157975, 241525753405425⟩ = true)

theorem expBase688 : Contains FixedConstants.scale ⟨260727477047440, 260727477193436⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (688 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241509274046064, 241509274316534⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (688 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log688 (by decide :
    checkBase ⟨1839098057915894, 1839098064108358⟩ ⟨260727477047440, 260727477193436⟩ ⟨241509274046064, 241509274316534⟩ = true)

theorem expBase689 : Contains FixedConstants.scale ⟨260723039339535, 260723039448970⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (689 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241501052906459, 241501053109194⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (689 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log689 (by decide :
    checkBase ⟨1839506883143486, 1839506885958254⟩ ⟨260723039339535, 260723039448970⟩ ⟨241501052906459, 241501053109194⟩ = true)

theorem expBase691 : Contains FixedConstants.scale ⟨260714183407872, 260714183505295⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (691 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241484647141140, 241484647321616⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (691 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log691 (by decide :
    checkBase ⟨1840322753800324, 1840322755489188⟩ ⟨260714183407872, 260714183505295⟩ ⟨241484647141140, 241484647321616⟩ = true)

theorem expBase692 : Contains FixedConstants.scale ⟨260709765146852, 260709765268821⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (692 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241476462445173, 241476462671116⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (692 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log692 (by decide :
    checkBase ⟨1840729802602078, 1840729806542744⟩ ⟨260709765146852, 260709765268821⟩ ⟨241476462445173, 241476462671116⟩ = true)

theorem expBase694 : Contains FixedConstants.scale ⟨260700948001209, 260700948111167⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (694 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241460129362028, 241460129565715⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (694 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log694 (by decide :
    checkBase ⟨1841542141321844, 1841542144136610⟩ ⟨260700948001209, 260700948111167⟩ ⟨241460129362028, 241460129565715⟩ = true)

theorem expBase695 : Contains FixedConstants.scale ⟨260696549061413, 260696549170863⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (695 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241451980871437, 241451981074179⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (695 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log695 (by decide :
    checkBase ⟨1841947432942081, 1841947435700553⟩ ⟨260696549061413, 260696549170863⟩ ⟨241451980871437, 241451981074179⟩ = true)

theorem expBase697 : Contains FixedConstants.scale ⟨260687770359053, 260687770468712⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (697 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241435719824687, 241435720027809⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (697 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log697 (by decide :
    checkBase ⟨1842756269638573, 1842756272397045⟩ ⟨260687770359053, 260687770468712⟩ ⟨241435719824687, 241435720027809⟩ = true)

theorem expBase698 : Contains FixedConstants.scale ⟨260683390559644, 260683390670020⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (698 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241427607199085, 241427607403531⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (698 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log698 (by decide :
    checkBase ⟨1843159818050638, 1843159820865402⟩ ⟨260683390559644, 260683390670020⟩ ⟨241427607199085, 241427607403531⟩ = true)

theorem expBase700 : Contains FixedConstants.scale ⟨260674649956901, 260674650103530⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (700 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241411417541403, 241411417812990⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (700 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log700 (by decide :
    checkBase ⟨1843965181662255, 1843965187798431⟩ ⟨260674649956901, 260674650103530⟩ ⟨241411417541403, 241411417812990⟩ = true)

theorem expBase701 : Contains FixedConstants.scale ⟨260670289158465, 260670289256935⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (701 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241403340517215, 241403340699599⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (701 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log701 (by decide :
    checkBase ⟨1844367004064328, 1844367005753192⟩ ⟨260670289158465, 260670289256935⟩ ⟨241403340517215, 241403340699599⟩ = true)

theorem expBase703 : Contains FixedConstants.scale ⟨260661586357674, 260661586467959⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (703 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241387221686647, 241387221890908⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (703 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log703 (by decide :
    checkBase ⟨1845168927067607, 1845168929826081⟩ ⟨260661586357674, 260661586467959⟩ ⟨241387221686647, 241387221890908⟩ = true)

theorem expBase704 : Contains FixedConstants.scale ⟨260657244317996, 260657244490088⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (704 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241379179809980, 241379180128709⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (704 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log704 (by decide :
    checkBase ⟨1845569030881606, 1845569039325870⟩ ⟨260657244317996, 260657244490088⟩ ⟨241379179809980, 241379180128709⟩ = true)

theorem expBase706 : Contains FixedConstants.scale ⟨260648579019674, 260648579130883⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (706 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241363131241368, 241363131447330⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (706 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log706 (by decide :
    checkBase ⟨1846367544802868, 1846367547617632⟩ ⟨260648579019674, 260648579130883⟩ ⟨241363131241368, 241363131447330⟩ = true)

theorem expBase707 : Contains FixedConstants.scale ⟨260644255664128, 260644255775440⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (707 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241355124368806, 241355124574956⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (707 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log707 (by decide :
    checkBase ⟨1846765952467564, 1846765955282332⟩ ⟨260644255664128, 260644255775440⟩ ⟨241355124368806, 241355124574956⟩ = true)

theorem expBase709 : Contains FixedConstants.scale ⟨260635627488145, 260635627587447⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (709 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241339145347790, 241339145531692⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (709 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log709 (by decide :
    checkBase ⟨1847561080622622, 1847561082311486⟩ ⟨260635627488145, 260635627587447⟩ ⟨241339145347790, 241339145531692⟩ = true)

theorem expBase710 : Contains FixedConstants.scale ⟨260631322615008, 260631322738238⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (710 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241331173100606, 241331173328816⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (710 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log710 (by decide :
    checkBase ⟨1847957802592185, 1847957806476557⟩ ⟨260631322615008, 260631322738238⟩ ⟨241331173100606, 241331173328816⟩ = true)

theorem expBase712 : Contains FixedConstants.scale ⟨260622731258123, 260622731394388⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (712 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241315263055397, 241315263307738⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (712 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log712 (by decide :
    checkBase ⟨1848749574618046, 1848749579684610⟩ ⟨260622731258123, 260622731394388⟩ ⟨241315263055397, 241315263307738⟩ = true)

theorem expBase713 : Contains FixedConstants.scale ⟨260618444746773, 260618444858708⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (713 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241307325205137, 241307325412420⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (713 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log713 (by decide :
    checkBase ⟨1849144628401266, 1849144631216034⟩ ⟨260618444746773, 260618444858708⟩ ⟨241307325205137, 241307325412420⟩ = true)

theorem expBase715 : Contains FixedConstants.scale ⟨260609889910451, 260609890034810⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (715 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241291483572813, 241291483803095⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (715 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log715 (by decide :
    checkBase ⟨1849933073677520, 1849933077618192⟩ ⟨260609889910451, 260609890034810⟩ ⟨241291483572813, 241291483803095⟩ = true)

theorem expBase716 : Contains FixedConstants.scale ⟨260605621569902, 260605621694365⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (716 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241283579760800, 241283579991271⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (716 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log716 (by decide :
    checkBase ⟨1850326469929448, 1850326473870112⟩ ⟨260605621569902, 260605621694365⟩ ⟨241283579760800, 241283579991271⟩ = true)

theorem expBase718 : Contains FixedConstants.scale ⟨260597102958811, 260597103071265⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (718 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241267805984524, 241267806192751⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (718 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log718 (by decide :
    checkBase ⟨1851111617379326, 1851111620194090⟩ ⟨260597102958811, 260597103071265⟩ ⟨241267805984524, 241267806192751⟩ = true)

theorem expBase719 : Contains FixedConstants.scale ⟨260592852654604, 260592852754946⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (719 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241259935956833, 241259936142630⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (719 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log719 (by decide :
    checkBase ⟨1851503371626214, 1851503373315078⟩ ⟨260592852654604, 260592852754946⟩ ⟨241259935956833, 241259936142630⟩ = true)

theorem expBase721 : Contains FixedConstants.scale ⟨260584369940714, 260584370053478⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (721 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241244229419375, 241244229628166⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (721 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log721 (by decide :
    checkBase ⟨1852285246494914, 1852285249309684⟩ ⟨260584369940714, 260584370053478⟩ ⟨241244229419375, 241244229628166⟩ = true)

theorem expBase722 : Contains FixedConstants.scale ⟨260580137504067, 260580137628538⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (722 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241236392858604, 241236393089068⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (722 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log722 (by decide :
    checkBase ⟨1852675370731023, 1852675374615395⟩ ⟨260580137504067, 260580137628538⟩ ⟨241236392858604, 241236393089068⟩ = true)

theorem expBase724 : Contains FixedConstants.scale ⟨260571690405474, 260571690530764⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (724 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241220753028294, 241220753260266⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (724 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log724 (by decide :
    checkBase ⟨1853454001844720, 1853454005785384⟩ ⟨260571690405474, 260571690530764⟩ ⟨241220753028294, 241220753260266⟩ = true)

theorem expBase725 : Contains FixedConstants.scale ⟨260567475705535, 260567475830317⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (725 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241212949687346, 241212949918374⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (725 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log725 (by decide :
    checkBase ⟨1853842511214779, 1853842515099155⟩ ⟨260567475705535, 260567475830317⟩ ⟨241212949687346, 241212949918374⟩ = true)

theorem expBase727 : Contains FixedConstants.scale ⟨260559063932764, 260559064033935⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (727 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241197376018640, 241197376205947⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (727 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log727 (by decide :
    checkBase ⟨1854617925965586, 1854617927654452⟩ ⟨260559063932764, 260559064033935⟩ ⟨241197376018640, 241197376205947⟩ = true)

theorem expBase728 : Contains FixedConstants.scale ⟨260554866791553, 260554866941682⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (728 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241189605563235, 241189605841178⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (728 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log728 (by decide :
    checkBase ⟨1855004830954920, 1855004837147388⟩ ⟨260554866791553, 260554866941682⟩ ⟨241189605563235, 241189605841178⟩ = true)

theorem expBase730 : Contains FixedConstants.scale ⟨260546490040682, 260546490165979⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (730 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241174097483988, 241174097715951⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (730 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log730 (by decide :
    checkBase ⟨1855777054752255, 1855777058636627⟩ ⟨260546490040682, 260546490165979⟩ ⟨241174097483988, 241174097715951⟩ = true)

theorem expBase731 : Contains FixedConstants.scale ⟨260542310367544, 260542310481341⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (731 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241166359741589, 241166359952258⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (731 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log731 (by decide :
    checkBase ⟨1856162373618614, 1856162376433382⟩ ⟨260542310367544, 260542310481341⟩ ⟨241166359741589, 241166359952258⟩ = true)

theorem expBase733 : Contains FixedConstants.scale ⟨260533968343066, 260533968444857⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (733 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241150916695381, 241150916883818⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (733 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log733 (by decide :
    checkBase ⟨1856931431947824, 1856931433636688⟩ ⟨260533968343066, 260533968444857⟩ ⟨241150916695381, 241150916883818⟩ = true)

theorem expBase734 : Contains FixedConstants.scale ⟨260529805953046, 260529806067154⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (734 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241143211318941, 241143211530176⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (734 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log734 (by decide :
    checkBase ⟨1857315173743688, 1857315176558452⟩ ⟨260529805953046, 260529806067154⟩ ⟨241143211318941, 241143211530176⟩ = true)

theorem expBase736 : Contains FixedConstants.scale ⟨260521498345099, 260521498508260⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (736 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241127832722921, 241127833024953⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (736 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log736 (by decide :
    checkBase ⟨1858081090268160, 1858081097586524⟩ ⟨260521498345099, 260521498508260⟩ ⟨241127832722921, 241127833024953⟩ = true)

theorem expBase737 : Contains FixedConstants.scale ⟨260517353138497, 260517353252912⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (737 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241120159523292, 241120159735085⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (737 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log737 (by decide :
    checkBase ⟨1858463271783888, 1858463274598656⟩ ⟨260517353138497, 260517353252912⟩ ⟨241120159523292, 241120159735085⟩ = true)

theorem expBase739 : Contains FixedConstants.scale ⟨260509079726838, 260509079829248⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (739 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241104844960645, 241104845150210⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (739 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log739 (by decide :
    checkBase ⟨1859226077617464, 1859226079306328⟩ ⟨260509079726838, 260509079829248⟩ ⟨241104844960645, 241104845150210⟩ = true)

theorem expBase740 : Contains FixedConstants.scale ⟨260504951490953, 260504951629489⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (740 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241097203539566, 241097203795997⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (740 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log740 (by decide :
    checkBase ⟨1859606704784839, 1859606709795113⟩ ⟨260504951490953, 260504951629489⟩ ⟨241097203539566, 241097203795997⟩ = true)

theorem expBase742 : Contains FixedConstants.scale ⟨260496711966256, 260496712093398⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (742 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241081952428709, 241081952664042⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (742 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log742 (by decide :
    checkBase ⟨1860366422316572, 1860366426257240⟩ ⟨260496711966256, 260496712093398⟩ ⟨241081952428709, 241081952664042⟩ = true)

theorem expBase743 : Contains FixedConstants.scale ⟨260492600635294, 260492600738117⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (743 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241074342659923, 241074342850241⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (743 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log743 (by decide :
    checkBase ⟨1860745514379342, 1860745516068208⟩ ⟨260492600635294, 260492600738117⟩ ⟨241074342659923, 241074342850241⟩ = true)

theorem expBase745 : Contains FixedConstants.scale ⟨260484394711505, 260484394826133⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (745 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241059154462487, 241059154674648⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (745 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log745 (by decide :
    checkBase ⟨1861502167462151, 1861502170220623⟩ ⟨260484394711505, 260484394826133⟩ ⟨241059154462487, 241059154674648⟩ = true)

theorem expBase746 : Contains FixedConstants.scale ⟨260480300106168, 260480300221509⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (746 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241051576009707, 241051576223184⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (746 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log746 (by decide :
    checkBase ⟨1861879732852694, 1861879735667458⟩ ⟨260480300106168, 260480300221509⟩ ⟨241051576009707, 241051576223184⟩ = true)

theorem expBase748 : Contains FixedConstants.scale ⟨260472127516773, 260472127656738⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (748 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241036450223625, 241036450482668⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (748 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log748 (by decide :
    checkBase ⟨1862633346584326, 1862633351650894⟩ ⟨260472127516773, 260472127656738⟩ ⟨241036450223625, 241036450482668⟩ = true)

theorem expBase749 : Contains FixedConstants.scale ⟨260468049527283, 260468049642932⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (749 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨241028902879304, 241028903093341⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (749 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log749 (by decide :
    checkBase ⟨1863009399825812, 1863009402640580⟩ ⟨260468049527283, 260468049642932⟩ ⟨241028902879304, 241028903093341⟩ = true)

end F8Direct.FixedExpBase
