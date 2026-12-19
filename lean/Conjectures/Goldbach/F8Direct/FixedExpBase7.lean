import Conjectures.Goldbach.F8Direct.FixedExpKernel
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs21
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs22
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs23
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs24
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs25

namespace F8Direct.FixedExpBase
open FixedPoint FixedExp

theorem expBase1051 : Contains FixedConstants.scale ⟨259436086678669, 259436086811758⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1051 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239122794707007, 239122794952345⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1051 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1051 (by decide :
    checkBase ⟨1958361409581384, 1958361411270248⟩ ⟨259436086678669, 259436086811758⟩ ⟨239122794707007, 239122794952345⟩ = true)

theorem expBase1052 : Contains FixedConstants.scale ⟨259433195320786, 259433195478290⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1052 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239117464795246, 239117465085587⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1052 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1052 (by decide :
    checkBase ⟨1958629097469202, 1958629101409866⟩ ⟨259433195320786, 259433195478290⟩ ⟨239117464795246, 239117465085587⟩ = true)

theorem expBase1054 : Contains FixedConstants.scale ⟨259427420961931, 259427421119624⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1054 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239106820554578, 239106820845261⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1054 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1054 (by decide :
    checkBase ⟨1959163712970296, 1959163716910964⟩ ⟨259427420961931, 259427421119624⟩ ⟨239106820554578, 239106820845261⟩ = true)

theorem expBase1055 : Contains FixedConstants.scale ⟨259424537944281, 259424538089906⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1055 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239101506194585, 239101506463020⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1055 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1055 (by decide :
    checkBase ⟨1959430640984924, 1959430643799692⟩ ⟨259424537944281, 259424538089906⟩ ⟨239101506194585, 239101506463020⟩ = true)

theorem expBase1057 : Contains FixedConstants.scale ⟨259418780181829, 259418780327641⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1057 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239090892900961, 239090893169735⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1057 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1057 (by decide :
    checkBase ⟨1959963737691088, 1959963740505856⟩ ⟨259418780181829, 259418780327641⟩ ⟨239090892900961, 239090893169735⟩ = true)

theorem expBase1058 : Contains FixedConstants.scale ⟨259415905426162, 259415905584836⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1058 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239085593946965, 239085594239443⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1058 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1058 (by decide :
    checkBase ⟨1960229907315297, 1960229911312261⟩ ⟨259415905426162, 259415905584836⟩ ⟨239085593946965, 239085594239443⟩ = true)

theorem expBase1060 : Contains FixedConstants.scale ⟨259410164159806, 259410164330219⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1060 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239075011412444, 239075011726553⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1060 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1060 (by decide :
    checkBase ⟨1960761493292036, 1960761498358604⟩ ⟨259410164159806, 259410164330219⟩ ⟨239075011412444, 239075011726553⟩ = true)

theorem expBase1061 : Contains FixedConstants.scale ⟨259407297656225, 259407297790253⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1061 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239069727844684, 239069728091725⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1061 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1061 (by decide :
    checkBase ⟨1961026912234620, 1961026913923484⟩ ⟨259407297656225, 259407297790253⟩ ⟨239069727844684, 239069728091725⟩ = true)

theorem expBase1063 : Contains FixedConstants.scale ⟨259401572803638, 259401572937854⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1063 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239059175914495, 239059176161877⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1063 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1063 (by decide :
    checkBase ⟨1961556997093190, 1961556998782054⟩ ⟨259401572803638, 259401572937854⟩ ⟨239059175914495, 239059176161877⟩ = true)

theorem expBase1064 : Contains FixedConstants.scale ⟨259398714438222, 259398714621169⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1064 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239053907521488, 239053907858686⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1064 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1064 (by decide :
    checkBase ⟨1961821663386238, 1961821669578706⟩ ⟨259398714438222, 259398714621169⟩ ⟨239053907521488, 239053907858686⟩ = true)

theorem expBase1066 : Contains FixedConstants.scale ⟨259393005912862, 259393006071676⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1066 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239043386033124, 239043386325835⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1066 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1066 (by decide :
    checkBase ⟨1962350256172982, 1962350260113650⟩ ⟨259393005912862, 259393006071676⟩ ⟨239043386033124, 239043386325835⟩ = true)

theorem expBase1067 : Contains FixedConstants.scale ⟨259390155711828, 259390155859185⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1067 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239038132861702, 239038133133293⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1067 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1067 (by decide :
    checkBase ⟨1962614180769085, 1962614183640149⟩ ⟨259390155711828, 259390155859185⟩ ⟨239038132861702, 239038133133293⟩ = true)

theorem expBase1069 : Contains FixedConstants.scale ⟨259384463403704, 259384463538482⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1069 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239027641609465, 239027641857867⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1069 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1069 (by decide :
    checkBase ⟨1963141288199078, 1963141289887942⟩ ⟨259384463403704, 259384463538482⟩ ⟨239027641609465, 239027641857867⟩ = true)

theorem expBase1070 : Contains FixedConstants.scale ⟨259381621273407, 259381621432596⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1070 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239022403485553, 239022403778942⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1070 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1070 (by decide :
    checkBase ⟨1963404470801276, 1963404474741944⟩ ⟨259381621273407, 259381621432596⟩ ⟨239022403485553, 239022403778942⟩ = true)

theorem expBase1072 : Contains FixedConstants.scale ⟨259375945078058, 259375945261749⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1072 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239011942273974, 239011942612514⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1072 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1072 (by decide :
    checkBase ⟨1963930100036752, 1963930106229216⟩ ⟨259375945078058, 259375945261749⟩ ⟨239011942273974, 239011942612514⟩ = true)

theorem expBase1073 : Contains FixedConstants.scale ⟨259373111021170, 259373111168480⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1073 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239006719201029, 239006719472516⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1073 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1073 (by decide :
    checkBase ⟨1964192549275346, 1964192552090116⟩ ⟨259373111021170, 259373111168480⟩ ⟨239006719201029, 239006719472516⟩ = true)

theorem expBase1075 : Contains FixedConstants.scale ⟨259367450872400, 259367451032055⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1075 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238996287905190, 238996288199422⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1075 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1075 (by decide :
    checkBase ⟨1964716710860358, 1964716714801030⟩ ⟨259367450872400, 259367451032055⟩ ⟨238996287905190, 238996288199422⟩ = true)

theorem expBase1076 : Contains FixedConstants.scale ⟨259364624795467, 259364624955214⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1076 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238991079709526, 238991080003924⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1076 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1076 (by decide :
    checkBase ⟨1964978426310048, 1964978430250712⟩ ⟨259364624795467, 259364624955214⟩ ⟨238991079709526, 238991080003924⟩ = true)

theorem expBase1078 : Contains FixedConstants.scale ⟨259358980597488, 259358980770188⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1078 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238980678150000, 238980678468262⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1078 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1078 (by decide :
    checkBase ⟨1965501127788589, 1965501132911457⟩ ⟨259358980597488, 259358980770188⟩ ⟨238980678150000, 238980678468262⟩ = true)

theorem expBase1079 : Contains FixedConstants.scale ⟨259356162485973, 259356162633843⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1079 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238975484803384, 238975485075885⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1079 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1079 (by decide :
    checkBase ⟨1965762116409420, 1965762119224188⟩ ⟨259356162485973, 259356162633843⟩ ⟨238975484803384, 238975485075885⟩ = true)

theorem expBase1081 : Contains FixedConstants.scale ⟨259350534155966, 259350534304630⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1081 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238965112824675, 238965113098634⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1081 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1081 (by decide :
    checkBase ⟨1966283366490403, 1966283369361469⟩ ⟨259350534155966, 259350534304630⟩ ⟨238965112824675, 238965113098634⟩ = true)

theorem expBase1082 : Contains FixedConstants.scale ⟨259347723940934, 259347724089083⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1082 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238959934198642, 238959934471649⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1082 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1082 (by decide :
    checkBase ⟨1966543630035268, 1966543632850032⟩ ⟨259347723940934, 259347724089083⟩ ⟨238959934198642, 238959934471649⟩ = true)

theorem expBase1084 : Contains FixedConstants.scale ⟨259342111378588, 259342111539080⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1084 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238949591613049, 238949591908795⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1084 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1084 (by decide :
    checkBase ⟨1967063435671220, 1967063439611884⟩ ⟨259342111378588, 259342111539080⟩ ⟨238949591613049, 238949591908795⟩ = true)

theorem expBase1085 : Contains FixedConstants.scale ⟨259339309027953, 259339309188538⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1085 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238944427647055, 238944427942969⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1085 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1085 (by decide :
    checkBase ⟨1967322979236576, 1967322983177248⟩ ⟨259339309027953, 259339309188538⟩ ⟨238944427647055, 238944427942969⟩ = true)

theorem expBase1087 : Contains FixedConstants.scale ⟨259333712169586, 259333712306044⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1087 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238934114334404, 238934114585853⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1087 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1087 (by decide :
    checkBase ⟨1967841350631862, 1967841352320726⟩ ⟨259333712169586, 259333712306044⟩ ⟨238934114334404, 238934114585853⟩ = true)

theorem expBase1088 : Contains FixedConstants.scale ⟨259330917603572, 259330917813060⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1088 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238928964880040, 238928965266056⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1088 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1088 (by decide :
    checkBase ⟨1968100174837190, 1968100183281454⟩ ⟨259330917603572, 259330917813060⟩ ⟨238928964880040, 238928965266056⟩ = true)

theorem expBase1090 : Contains FixedConstants.scale ⟨259325336356179, 259325336517228⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1090 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238918680666150, 238918680962903⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1090 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1090 (by decide :
    checkBase ⟨1968617119340262, 1968617123280930⟩ ⟨259325336356179, 259325336517228⟩ ⟨238918680666150, 238918680962903⟩ = true)

theorem expBase1091 : Contains FixedConstants.scale ⟨259322549616595, 259322549753426⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1091 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238913545799062, 238913546051188⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1091 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1091 (by decide :
    checkBase ⟨1968875236006240, 1968875237695104⟩ ⟨259322549616595, 259322549753426⟩ ⟨238913545799062, 238913546051188⟩ = true)

theorem expBase1093 : Contains FixedConstants.scale ⟨259316983857497, 259316983994514⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1093 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238903290455103, 238903290707566⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1093 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1093 (by decide :
    checkBase ⟨1969390758085712, 1969390759774576⟩ ⟨259316983857497, 259316983994514⟩ ⟨238903290455103, 238903290707566⟩ = true)

theorem expBase1094 : Contains FixedConstants.scale ⟨259314204834561, 259314204983825⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1094 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238898169971622, 238898170246647⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1094 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1094 (by decide :
    checkBase ⟨1969648164926812, 1969648167741576⟩ ⟨259314204834561, 259314204983825⟩ ⟨238898169971622, 238898170246647⟩ = true)

theorem expBase1096 : Contains FixedConstants.scale ⟨259308654490419, 259308654664179⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1096 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238887943359712, 238887943679865⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1096 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1096 (by decide :
    checkBase ⟨1970162273490338, 1970162278556902⟩ ⟨259308654490419, 259308654664179⟩ ⟨238887943359712, 238887943679865⟩ = true)

theorem expBase1097 : Contains FixedConstants.scale ⟨259305883184101, 259305883321489⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1097 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238882837258410, 238882837511546⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1097 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1097 (by decide :
    checkBase ⟨1970418978322116, 1970418980010980⟩ ⟨259305883184101, 259305883321489⟩ ⟨238882837258410, 238882837511546⟩ = true)

theorem expBase1099 : Contains FixedConstants.scale ⟨259300348188353, 259300348338081⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1099 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238872639253177, 238872639529043⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1099 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1099 (by decide :
    checkBase ⟨1970931682776524, 1970931685591292⟩ ⟨259300348188353, 259300348338081⟩ ⟨238872639253177, 238872639529043⟩ = true)

theorem expBase1100 : Contains FixedConstants.scale ⟨259297584495512, 259297584681797⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1100 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238867547342661, 238867547685877⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1100 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1100 (by decide :
    checkBase ⟨1971187683826070, 1971187690018542⟩ ⟨259297584495512, 259297584681797⟩ ⟨238867547342661, 238867547685877⟩ = true)

theorem expBase1102 : Contains FixedConstants.scale ⟨259292064776360, 259292064938520⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1102 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238857377809111, 238857378107873⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1102 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1102 (by decide :
    checkBase ⟨1971698992938762, 1971698996879430⟩ ⟨259292064776360, 259292064938520⟩ ⟨238857377809111, 238857378107873⟩ = true)

theorem expBase1103 : Contains FixedConstants.scale ⟨259289308722259, 259289308860204⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1103 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238852300134577, 238852300388723⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1103 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1103 (by decide :
    checkBase ⟨1971954300183492, 1971954301872356⟩ ⟨259289308722259, 259289308860204⟩ ⟨238852300134577, 238852300388723⟩ = true)

theorem expBase1105 : Contains FixedConstants.scale ⟨259283804153462, 259283804315901⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1105 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238842158837438, 238842159136704⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1105 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1105 (by decide :
    checkBase ⟨1972464217633104, 1972464221573776⟩ ⟨259283804153462, 259283804315901⟩ ⟨238842158837438, 238842159136704⟩ = true)

theorem expBase1106 : Contains FixedConstants.scale ⟨259281055653882, 259281055816413⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1106 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238837095242386, 238837095541818⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1106 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1106 (by decide :
    checkBase ⟨1972718830926554, 1972718834867222⟩ ⟨259281055653882, 259281055816413⟩ ⟨238837095242386, 238837095541818⟩ = true)

theorem expBase1108 : Contains FixedConstants.scale ⟨259275566189319, 259275566352036⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1108 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238826982094024, 238826982393793⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1108 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1108 (by decide :
    checkBase ⟨1973227367608180, 1973227371548844⟩ ⟨259275566189319, 259275566352036⟩ ⟨238826982094024, 238826982393793⟩ = true)

theorem expBase1109 : Contains FixedConstants.scale ⟨259272825227373, 259272825365875⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1109 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238821932546016, 238821932801172⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1109 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1109 (by decide :
    checkBase ⟨1973481292952212, 1973481294641076⟩ ⟨259272825227373, 259272825365875⟩ ⟨238821932546016, 238821932801172⟩ = true)

theorem expBase1111 : Contains FixedConstants.scale ⟨259267350766316, 259267350917763⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1111 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238811847358220, 238811847637218⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1111 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1111 (by decide :
    checkBase ⟨1973988454631379, 1973988457502443⟩ ⟨259267350766316, 259267350917763⟩ ⟨238811847358220, 238811847637218⟩ = true)

theorem expBase1112 : Contains FixedConstants.scale ⟨259264617265124, 259264617440363⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1112 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238806811714309, 238806812037133⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1112 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1112 (by decide :
    checkBase ⟨1974241692383296, 1974241697449860⟩ ⟨259264617265124, 259264617440363⟩ ⟨238806811714309, 238806812037133⟩ = true)

theorem expBase1114 : Contains FixedConstants.scale ⟨259259157751375, 259259157902492⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1114 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238796754380929, 238796754659310⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1114 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1114 (by decide :
    checkBase ⟨1974747488751696, 1974747491566460⟩ ⟨259259157751375, 259259157902492⟩ ⟨238796754380929, 238796754659310⟩ = true)

theorem expBase1115 : Contains FixedConstants.scale ⟨259256431705983, 259256431857192⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1115 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238791732630684, 238791732909231⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1115 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1115 (by decide :
    checkBase ⟨1975000045948264, 1975000048763032⟩ ⟨259256431705983, 259256431857192⟩ ⟨238791732630684, 238791732909231⟩ = true)

theorem expBase1117 : Contains FixedConstants.scale ⟨259250987034061, 259250987173302⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1117 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238781702954806, 238781703211301⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1117 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1117 (by decide :
    checkBase ⟨1975504482088372, 1975504483777236⟩ ⟨259250987034061, 259250987173302⟩ ⟨238781702954806, 238781703211301⟩ = true)

theorem expBase1118 : Contains FixedConstants.scale ⟨259248268379797, 259248268544043⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1118 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238776694977798, 238776695280352⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1118 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1118 (by decide :
    checkBase ⟨1975756360153023, 1975756364149987⟩ ⟨259248268379797, 259248268544043⟩ ⟨238776694977798, 238776695280352⟩ = true)

theorem expBase1120 : Contains FixedConstants.scale ⟨259242838445928, 259242838658359⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1120 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238766692765684, 238766693156990⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1120 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1120 (by decide :
    checkBase ⟨1976259441103470, 1976259449547738⟩ ⟨259242838445928, 259242838658359⟩ ⟨238766692765684, 238766693156990⟩ = true)

theorem expBase1121 : Contains FixedConstants.scale ⟨259240127198813, 259240127350577⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1121 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238761698590141, 238761698869693⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1121 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1121 (by decide :
    checkBase ⟨1976510648733404, 1976510651548172⟩ ⟨259240127198813, 259240127350577⟩ ⟨238761698590141, 238761698869693⟩ = true)

theorem expBase1123 : Contains FixedConstants.scale ⟨259234711983110, 259234712122905⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1123 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238751723802600, 238751724060100⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1123 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1123 (by decide :
    checkBase ⟨1977012387355608, 1977012389044472⟩ ⟨259234711983110, 259234712122905⟩ ⟨238751723802600, 238751724060100⟩ = true)

theorem expBase1124 : Contains FixedConstants.scale ⟨259232008017916, 259232008182108⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1124 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238746743196574, 238746743499009⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1124 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1124 (by decide :
    checkBase ⟨1977262920270912, 1977262924211576⟩ ⟨259232008017916, 259232008182108⟩ ⟨238746743196574, 238746743499009⟩ = true)

theorem expBase1126 : Contains FixedConstants.scale ⟨259226607411808, 259226607564031⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1126 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238736795631082, 238736795911465⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1126 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1126 (by decide :
    checkBase ⟨1977763320924252, 1977763323739016⟩ ⟨259226607411808, 259226607564031⟩ ⟨238736795631082, 238736795911465⟩ = true)

theorem expBase1127 : Contains FixedConstants.scale ⟨259223910737578, 259223910902653⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1127 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238731828609970, 238731828914022⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1127 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1127 (by decide :
    checkBase ⟨1978013187175143, 1978013191172111⟩ ⟨259223910737578, 259223910902653⟩ ⟨238731828609970, 238731828914022⟩ = true)

theorem expBase1129 : Contains FixedConstants.scale ⟨259218524669302, 259218524809650⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1129 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238721908131827, 238721908390329⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1129 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1129 (by decide :
    checkBase ⟨1978512257565530, 1978512259254394⟩ ⟨259218524669302, 259218524809650⟩ ⟨238721908131827, 238721908390329⟩ = true)

theorem expBase1130 : Contains FixedConstants.scale ⟨259215835235610, 259215835400353⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1130 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238716954601496, 238716954904927⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1130 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1130 (by decide :
    checkBase ⟨1978761459622522, 1978761463563190⟩ ⟨259215835235610, 259215835400353⟩ ⟨238716954601496, 238716954904927⟩ = true)

theorem expBase1132 : Contains FixedConstants.scale ⟨259210463608748, 259210463773674⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1132 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238707061030617, 238707061334378⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1132 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1132 (by decide :
    checkBase ⟨1979259205069154, 1979259209009818⟩ ⟨259210463608748, 259210463773674⟩ ⟨238707061030617, 238707061334378⟩ = true)

theorem expBase1133 : Contains FixedConstants.scale ⟨259207781400512, 259207781553987⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1133 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238702120962044, 238702121244712⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1133 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1133 (by decide :
    checkBase ⟨1979507748658729, 1979507751529795⟩ ⟨259207781400512, 259207781553987⟩ ⟨238702120962044, 238702121244712⟩ = true)

theorem expBase1135 : Contains FixedConstants.scale ⟨259202424151060, 259202424304112⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1135 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238692254178069, 238692254459952⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1135 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1135 (by decide :
    checkBase ⟨1980004177333060, 1980004180147828⟩ ⟨259202424151060, 259202424304112⟩ ⟨238692254178069, 238692254459952⟩ = true)

theorem expBase1136 : Contains FixedConstants.scale ⟨259199749088331, 259199749277924⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1136 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238687327422772, 238687327771952⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1136 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1136 (by decide :
    checkBase ⟨1980252062033400, 1980252068225864⟩ ⟨259199749088331, 259199749277924⟩ ⟨238687327422772, 238687327771952⟩ = true)

theorem expBase1138 : Contains FixedConstants.scale ⟨259194406157319, 259194406310645⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1138 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238677487314636, 238677487597016⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1138 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1138 (by decide :
    checkBase ⟨1980747182542454, 1980747185357220⟩ ⟨259194406157319, 259194406310645⟩ ⟨238677487314636, 238677487597016⟩ = true)

theorem expBase1139 : Contains FixedConstants.scale ⟨259191738244174, 259191738397593⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1139 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238672573878902, 238672574161450⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1139 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1139 (by decide :
    checkBase ⟨1980994415739472, 1980994418554240⟩ ⟨259191738244174, 259191738397593⟩ ⟨238672573878902, 238672574161450⟩ = true)

theorem expBase1141 : Contains FixedConstants.scale ⟨259186409519888, 259186409673490⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1141 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238662760238423, 238662760521302⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1141 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1141 (by decide :
    checkBase ⟨1981488231614698, 1981488234429468⟩ ⟨259186409519888, 259186409673490⟩ ⟨238662760238423, 238662760521302⟩ = true)

theorem expBase1142 : Contains FixedConstants.scale ⟨259183748700399, 259183748854094⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1142 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238657860018035, 238657860301083⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1142 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1142 (by decide :
    checkBase ⟨1981734815052956, 1981734817867720⟩ ⟨259183748700399, 259183748854094⟩ ⟨238657860018035, 238657860301083⟩ = true)

theorem expBase1144 : Contains FixedConstants.scale ⟨259178434107290, 259178434298221⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1144 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238648072703664, 238648073055278⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1144 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1144 (by decide :
    checkBase ⟨1982227333118735, 1982227339367499⟩ ⟨259178434107290, 259178434298221⟩ ⟨238648072703664, 238648073055278⟩ = true)

theorem expBase1145 : Contains FixedConstants.scale ⟨259175780362719, 259175780516688⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1145 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238643185662910, 238643185946453⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1145 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1145 (by decide :
    checkBase ⟨1982473271908618, 1982473274723386⟩ ⟨259175780362719, 259175780516688⟩ ⟨238643185662910, 238643185946453⟩ = true)

theorem expBase1147 : Contains FixedConstants.scale ⟨259170479863601, 259170480017753⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1147 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238633424603766, 238633424887640⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1147 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1147 (by decide :
    checkBase ⟨1982964502359160, 1982964505173930⟩ ⟨259170479863601, 259170480017753⟩ ⟨238633424603766, 238633424887640⟩ = true)

theorem expBase1148 : Contains FixedConstants.scale ⟨259167833107357, 259167833285898⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1148 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238628550581988, 238628550910772⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1148 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1148 (by decide :
    checkBase ⟨1983209795346068, 1983209800412636⟩ ⟨259167833107357, 259167833285898⟩ ⟨238628550581988, 238628550910772⟩ = true)

theorem expBase1150 : Contains FixedConstants.scale ⟨259162546609607, 259162546788330⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1150 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238618815605124, 238618815934236⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1150 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1150 (by decide :
    checkBase ⟨1983699743212624, 1983699748279196⟩ ⟨259162546609607, 259162546788330⟩ ⟨238618815605124, 238618815934236⟩ = true)

theorem expBase1151 : Contains FixedConstants.scale ⟨259159906866082, 259159907008452⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1151 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238613954646056, 238613954908223⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1151 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1151 (by decide :
    checkBase ⟨1983944399392040, 1983944401080904⟩ ⟨259159906866082, 259159907008452⟩ ⟨238613954646056, 238613954908223⟩ = true)

theorem expBase1153 : Contains FixedConstants.scale ⟨259154634296406, 259154634438960⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1153 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238604245614140, 238604245876641⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1153 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1153 (by decide :
    checkBase ⟨1984433071349348, 1984433073038212⟩ ⟨259154634296406, 259154634438960⟩ ⟨238604245614140, 238604245876641⟩ = true)

theorem expBase1154 : Contains FixedConstants.scale ⟨259152001474346, 259152001629140⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1154 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238599397548566, 238599397833603⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1154 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1154 (by decide :
    checkBase ⟨1984677088986952, 1984677091801716⟩ ⟨259152001474346, 259152001629140⟩ ⟨238599397548566, 238599397833603⟩ = true)

theorem expBase1156 : Contains FixedConstants.scale ⟨259146742747793, 259146742927064⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1156 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238589714302828, 238589714632930⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1156 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1156 (by decide :
    checkBase ⟨1985164490539910, 1985164495606478⟩ ⟨259146742747793, 259146742927064⟩ ⟨238589714302828, 238589714632930⟩ = true)

theorem expBase1157 : Contains FixedConstants.scale ⟨259144116853103, 259144117008778⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1157 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238584879140456, 238584879427106⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1157 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1157 (by decide :
    checkBase ⟨1985407876855175, 1985407879726239⟩ ⟨259144116853103, 259144117008778⟩ ⟨238584879140456, 238584879427106⟩ = true)

theorem expBase1159 : Contains FixedConstants.scale ⟨259138871922154, 259138872077404⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1159 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238575221591071, 238575221876933⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1159 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1159 (by decide :
    checkBase ⟨1985894016851840, 1985894019666608⟩ ⟨259138871922154, 259138872077404⟩ ⟨238575221591071, 238575221876933⟩ = true)

theorem expBase1160 : Contains FixedConstants.scale ⟨259136252871072, 259136253062854⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1160 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238570399176510, 238570399529634⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1160 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1160 (by decide :
    checkBase ⟨1986136770655994, 1986136776848462⟩ ⟨259136252871072, 259136253062854⟩ ⟨238570399176510, 238570399529634⟩ = true)

theorem expBase1162 : Contains FixedConstants.scale ⟨259131021663290, 259131021830961⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1162 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238560767187793, 238560767496516⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1162 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1162 (by decide :
    checkBase ⟨1986621655582506, 1986621659523174⟩ ⟨259131021663290, 259131021830961⟩ ⟨238560767187793, 238560767496516⟩ = true)

theorem expBase1163 : Contains FixedConstants.scale ⟨259128409480469, 259128409623938⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1163 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238555957565287, 238555957829446⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1163 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1163 (by decide :
    checkBase ⟨1986863785735688, 1986863787424552⟩ ⟨259128409480469, 259128409623938⟩ ⟨238555957565287, 238555957829446⟩ = true)

theorem expBase1165 : Contains FixedConstants.scale ⟨259123191894791, 259123192050588⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1165 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238546350948868, 238546351235719⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1165 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1165 (by decide :
    checkBase ⟨1987347419272306, 1987347422087074⟩ ⟨259123191894791, 259123192050588⟩ ⟨238546350948868, 238546351235719⟩ = true)

theorem expBase1166 : Contains FixedConstants.scale ⟨259120586495799, 259120586664441⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1166 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238541553961819, 238541554272317⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1166 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1166 (by decide :
    checkBase ⟨1987588924480387, 1987588928477351⟩ ⟨259120586495799, 259120586664441⟩ ⟨238541553961819, 238541554272317⟩ = true)

theorem expBase1168 : Contains FixedConstants.scale ⟨259115382474274, 259115382666783⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1168 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238531972608730, 238531972963164⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1168 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1168 (by decide :
    checkBase ⟨1988071314193470, 1988071320385934⟩ ⟨259115382474274, 259115382666783⟩ ⟨238531972608730, 238531972963164⟩ = true)

theorem expBase1169 : Contains FixedConstants.scale ⟨259112783867373, 259112784023535⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1169 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238527188271220, 238527188558732⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1169 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1169 (by decide :
    checkBase ⟨1988312201627886, 1988312204442654⟩ ⟨259112783867373, 259112784023535⟩ ⟨238527188271220, 238527188558732⟩ = true)

theorem expBase1171 : Contains FixedConstants.scale ⟨259107593363411, 259107593507611⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1171 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238517632093429, 238517632358912⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1171 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1171 (by decide :
    checkBase ⟨1988793356114512, 1988793357803376⟩ ⟨259107593363411, 259107593507611⟩ ⟨238517632093429, 238517632358912⟩ = true)

theorem expBase1172 : Contains FixedConstants.scale ⟨259105001458638, 259105001627218⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1172 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238512860238702, 238512860549068⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1172 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1172 (by decide :
    checkBase ⟨1989033623869364, 1989033627810028⟩ ⟨259105001458638, 259105001627218⟩ ⟨238512860238702, 238512860549068⟩ = true)

theorem expBase1174 : Contains FixedConstants.scale ⟨259099824385010, 259099824541628⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1174 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238503329073378, 238503329361715⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1174 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1174 (by decide :
    checkBase ⟨1989513547782528, 1989513550597292⟩ ⟨259099824385010, 259099824541628⟩ ⟨238503329073378, 238503329361715⟩ = true)

theorem expBase1175 : Contains FixedConstants.scale ⟨259097239184197, 259097239353050⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1175 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238498569703697, 238498570014556⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1175 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1175 (by decide :
    checkBase ⟨1989753202387730, 1989753206328404⟩ ⟨259097239184197, 259097239353050⟩ ⟨238498569703697, 238498570014556⟩ = true)

theorem expBase1177 : Contains FixedConstants.scale ⟨259092075471548, 259092075629046⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1177 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238489063420936, 238489063710885⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1177 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1177 (by decide :
    checkBase ⟨1990231901989627, 1990231904860691⟩ ⟨259092075471548, 259092075629046⟩ ⟨238489063420936, 238489063710885⟩ = true)

theorem expBase1178 : Contains FixedConstants.scale ⟨259089496934759, 259089497103884⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1178 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238484316461674, 238484316773024⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1178 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1178 (by decide :
    checkBase ⟨1990470946022576, 1990470949963244⟩ ⟨259089496934759, 259089497103884⟩ ⟨238484316461674, 238484316773024⟩ = true)

theorem expBase1180 : Contains FixedConstants.scale ⟨259084346503411, 259084346684863⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1180 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238474834912592, 238474835246629⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1180 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1180 (by decide :
    checkBase ⟨1990948426450636, 1990948431517204⟩ ⟨259084346503411, 259084346684863⟩ ⟨238474834912592, 238474835246629⟩ = true)

theorem expBase1181 : Contains FixedConstants.scale ⟨259081774619972, 259081774765081⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1181 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238470100343000, 238470100610131⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1181 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1181 (by decide :
    checkBase ⟨1991186865236956, 1991186866925820⟩ ⟨259081774619972, 259081774765081⟩ ⟨238470100343000, 238470100610131⟩ = true)

theorem expBase1183 : Contains FixedConstants.scale ⟨259076637407400, 259076637577586⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1183 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238460643410311, 238460643723599⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1183 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1183 (by decide :
    checkBase ⟨1991663133192049, 1991663137189017⟩ ⟨259076637407400, 259076637577586⟩ ⟨238460643410311, 238460643723599⟩ = true)

theorem expBase1184 : Contains FixedConstants.scale ⟨259074072083522, 259074072289624⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1184 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238455921056647, 238455921436047⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1184 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1184 (by decide :
    checkBase ⟨1991900964226054, 1991900971544420⟩ ⟨259074072083522, 259074072289624⟩ ⟨238455921056647, 238455921436047⟩ = true)

theorem expBase1186 : Contains FixedConstants.scale ⟨259068948065469, 259068948223176⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1186 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238446488693528, 238446488983835⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1186 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1186 (by decide :
    checkBase ⟨1992376029842458, 1992376032657222⟩ ⟨259068948065469, 259068948223176⟩ ⟨238446488693528, 238446488983835⟩ = true)

theorem expBase1187 : Contains FixedConstants.scale ⟨259066389327731, 259066389473385⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1187 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238441778603641, 238441778871759⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1187 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1187 (by decide :
    checkBase ⟨1992613261752538, 1992613263441402⟩ ⟨259066389327731, 259066389473385⟩ ⟨238441778603641, 238441778871759⟩ = true)

theorem expBase1189 : Contains FixedConstants.scale ⟨259061278370266, 259061278528246⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1189 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238432370561399, 238432370852200⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1189 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1189 (by decide :
    checkBase ⟨1993087124898592, 1993087127713360⟩ ⟨259061278370266, 259061278528246⟩ ⟨238432370561399, 238432370852200⟩ = true)

theorem expBase1190 : Contains FixedConstants.scale ⟨259058726143167, 259058726325525⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1190 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238427672595237, 238427672930909⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1190 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1190 (by decide :
    checkBase ⟨1993323756806190, 1993323761872762⟩ ⟨259058726143167, 259058726325525⟩ ⟨238427672595237, 238427672930909⟩ = true)

theorem expBase1192 : Contains FixedConstants.scale ⟨259053628216387, 259053628398925⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1192 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238418288816696, 238418289152692⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1192 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1192 (by decide :
    checkBase ⟨1993796426903366, 1993796431969930⟩ ⟨259053628216387, 259053628398925⟩ ⟨238418288816696, 238418289152692⟩ = true)

theorem expBase1193 : Contains FixedConstants.scale ⟨259051082515460, 259051082661659⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1193 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238413603001787, 238413603270892⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1193 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1193 (by decide :
    checkBase ⟨1994032466322368, 1994032468011232⟩ ⟨259051082515460, 259051082661659⟩ ⟨238413603001787, 238413603270892⟩ = true)

theorem expBase1195 : Contains FixedConstants.scale ⟨259045997541388, 259045997699911⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1195 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238404243341295, 238404243633079⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1195 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1195 (by decide :
    checkBase ⟨1994503948242688, 1994503951057456⟩ ⟨259045997541388, 259045997699911⟩ ⟨238404243341295, 238404243633079⟩ = true)

theorem expBase1196 : Contains FixedConstants.scale ⟨259043458272800, 259043458456306⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1196 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238399569503868, 238399569841633⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1196 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1196 (by decide :
    checkBase ⟨1994739392505289, 1994739397628153⟩ ⟨259043458272800, 259043458456306⟩ ⟨238399569503868, 238399569841633⟩ = true)

theorem expBase1198 : Contains FixedConstants.scale ⟨259038386210711, 259038386369506⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1198 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238390233884364, 238390234176640⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1198 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1198 (by decide :
    checkBase ⟨1995209694479658, 1995209697294422⟩ ⟨259038386210711, 259038386369506⟩ ⟨238390233884364, 238390234176640⟩ = true)

theorem expBase1199 : Contains FixedConstants.scale ⟨259035853384627, 259035853544119⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1199 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238385572042083, 238385572335639⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1199 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1199 (by decide :
    checkBase ⟨1995444550528613, 1995444553399677⟩ ⟨259035853384627, 259035853544119⟩ ⟨238385572042083, 238385572335639⟩ = true)

theorem expBase1201 : Contains FixedConstants.scale ⟨259030794145183, 259030794292106⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1201 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238376260297045, 238376260567461⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1201 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1201 (by decide :
    checkBase ⟨1995913676176670, 1995913677865534⟩ ⟨259030794145183, 259030794292106⟩ ⟨238376260297045, 238376260567461⟩ = true)

theorem expBase1202 : Contains FixedConstants.scale ⟨259028267711646, 259028267870803⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1202 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨238371610356921, 238371610649852⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1202 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1202 (by decide :
    checkBase ⟨1996147945270780, 1996147948085544⟩ ⟨259028267711646, 259028267870803⟩ ⟨238371610356921, 238371610649852⟩ = true)

end F8Direct.FixedExpBase
