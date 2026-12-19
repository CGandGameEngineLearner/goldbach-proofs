import Conjectures.Goldbach.F8Direct.FixedExpKernel
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs03
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs04
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs05
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs06

namespace F8Direct.FixedExpBase
open FixedPoint FixedExp

theorem expBase151 : Contains FixedConstants.scale ⟨265402436614410, 265402436647358⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (151 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250247656768699, 250247656830833⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (151 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log151 (by decide :
    checkBase ⟨1412238724453979, 1412238725973955⟩ ⟨265402436614410, 265402436647358⟩ ⟨250247656768699, 250247656830833⟩ = true)

theorem expBase152 : Contains FixedConstants.scale ⟨265381908042422, 265381908112816⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (152 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250208945531357, 250208945664096⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (152 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log152 (by decide :
    checkBase ⟨1414096650149129, 1414096655046805⟩ ⟨265381908042422, 265381908112816⟩ ⟨250208945531357, 250208945664096⟩ = true)

theorem expBase154 : Contains FixedConstants.scale ⟨265341257716885, 265341257775710⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (154 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250132299039685, 250132299150593⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (154 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log154 (by decide :
    checkBase ⟨1417776114551480, 1417776118379556⟩ ⟨265341257716885, 265341257775710⟩ ⟨250132299039685, 250132299150593⟩ = true)

theorem expBase155 : Contains FixedConstants.scale ⟨265321132410835, 265321132456726⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (155 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250094356970606, 250094357057121⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (155 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log155 (by decide :
    checkBase ⟨1419597965999467, 1419597968645347⟩ ⟨265321132410835, 265321132456726⟩ ⟨250094356970606, 250094357057121⟩ = true)

theorem expBase157 : Contains FixedConstants.scale ⟨265281272916177, 265281272949885⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (157 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250019218697258, 250019218760796⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (157 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log157 (by decide :
    checkBase ⟨1423206669539415, 1423206671059391⟩ ⟨265281272916177, 265281272949885⟩ ⟨250019218697258, 250019218760796⟩ = true)

theorem expBase158 : Contains FixedConstants.scale ⟨265261535387870, 265261535434138⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (158 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249982016087565, 249982016174771⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (158 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log158 (by decide :
    checkBase ⟨1424993817689445, 1424993820335321⟩ ⟨265261535387870, 265261535434138⟩ ⟨249982016087565, 249982016174771⟩ = true)

theorem expBase160 : Contains FixedConstants.scale ⟨265222436677181, 265222436773431⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (160 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249908328402814, 249908328584200⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (160 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log160 (by decide :
    checkBase ⟨1428534427866361, 1428534435015837⟩ ⟨265222436677181, 265222436773431⟩ ⟨249908328402814, 249908328584200⟩ = true)

theorem expBase161 : Contains FixedConstants.scale ⟨265203072389932, 265203072437199⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (161 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249871837372451, 249871837461521⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (161 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log161 (by decide :
    checkBase ⟨1430288173938034, 1430288176640210⟩ ⟨265203072389932, 265203072437199⟩ ⟨249871837372451, 249871837461521⟩ = true)

theorem expBase163 : Contains FixedConstants.scale ⟨265164706184263, 265164706218730⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (163 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249799546046555, 249799546111495⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (163 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log163 (by decide :
    checkBase ⟨1433763218377589, 1433763219897567⟩ ⟨265164706184263, 265164706218730⟩ ⟨249799546046555, 249799546111495⟩ = true)

theorem expBase164 : Contains FixedConstants.scale ⟨265145701295688, 265145701355139⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (164 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249763740056544, 249763740168549⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (164 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log164 (by decide :
    checkBase ⟨1435484782108959, 1435484785880735⟩ ⟨265145701295688, 265145701355139⟩ ⟨249763740056544, 249763740168549⟩ = true)

theorem expBase166 : Contains FixedConstants.scale ⟨265108040773695, 265108040820969⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (166 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249692793669237, 249692793758288⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (166 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log166 (by decide :
    checkBase ⟨1438896642345397, 1438896644991273⟩ ⟨265108040773695, 265108040820969⟩ ⟨249692793669237, 249692793758288⟩ = true)

theorem expBase167 : Contains FixedConstants.scale ⟨265089382312134, 265089382347108⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (167 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249657647851466, 249657647917343⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (167 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log167 (by decide :
    checkBase ⟨1440587188390777, 1440587189910753⟩ ⟨265089382312134, 265089382347108⟩ ⟨249657647851466, 249657647917343⟩ = true)

theorem expBase169 : Contains FixedConstants.scale ⟨265052402112501, 265052402160775⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (169 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249587997791447, 249587997882363⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (169 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log169 (by decide :
    checkBase ⟨1443938119954940, 1443938122657116⟩ ⟨265052402112501, 265052402160775⟩ ⟨249587997791447, 249587997882363⟩ = true)

theorem expBase170 : Contains FixedConstants.scale ⟨265034077714280, 265034077774480⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (170 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249553488451180, 249553488564549⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (170 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log170 (by decide :
    checkBase ⟨1445598743569081, 1445598747340861⟩ ⟨265034077714280, 265034077774480⟩ ⟨249553488451180, 249553488564549⟩ = true)

theorem expBase172 : Contains FixedConstants.scale ⟨264997753846013, 264997753907085⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (172 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249485088742432, 249485088857427⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (172 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log172 (by decide :
    checkBase ⟨1448890886089000, 1448890889917072⟩ ⟨264997753846013, 264997753907085⟩ ⟨249485088742432, 249485088857427⟩ = true)

theorem expBase173 : Contains FixedConstants.scale ⟨264979751854634, 264979751890988⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (173 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249451193542936, 249451193611384⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (173 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log173 (by decide :
    checkBase ⟨1450522630775184, 1450522632351458⟩ ⟨264979751854634, 264979751890988⟩ ⟨249451193542936, 249451193611384⟩ = true)

theorem expBase175 : Contains FixedConstants.scale ⟨264944061537631, 264944061598455⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (175 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249384000540175, 249384000654679⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (175 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log175 (by decide :
    checkBase ⟨1453758009835361, 1453758013607145⟩ ⟨264944061537631, 264944061598455⟩ ⟨249384000540175, 249384000654679⟩ = true)

theorem expBase176 : Contains FixedConstants.scale ⟨264926370823985, 264926370910392⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (176 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249350698162116, 249350698324771⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (176 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log176 (by decide :
    checkBase ⟨1455361859054712, 1455361865134584⟩ ⟨264926370823985, 264926370910392⟩ ⟨249350698162116, 249350698324771⟩ = true)

theorem expBase178 : Contains FixedConstants.scale ⟨264891292498933, 264891292548336⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (178 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249284670565527, 249284670658512⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (178 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log178 (by decide :
    checkBase ⟨1458542402791152, 1458542405493324⟩ ⟨264891292498933, 264891292548336⟩ ⟨249284670565527, 249284670658512⟩ = true)

theorem expBase179 : Contains FixedConstants.scale ⟨264873902583141, 264873902620254⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (179 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249251940934496, 249251941004345⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (179 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log179 (by decide :
    checkBase ⟨1460119298102554, 1460119299678826⟩ ⟨264873902583141, 264873902620254⟩ ⟨249251940934496, 249251941004345⟩ = true)

theorem expBase181 : Contains FixedConstants.scale ⟨264839415683998, 264839415721363⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (181 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249187039357826, 249187039428140⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (181 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log181 (by decide :
    checkBase ⟨1463246830017826, 1463246831594098⟩ ⟨264839415683998, 264839415721363⟩ ⟨249187039357826, 249187039428140⟩ = true)

theorem expBase182 : Contains FixedConstants.scale ⟨264822316527920, 264822316590238⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (182 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249154863252037, 249154863369300⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (182 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log182 (by decide :
    checkBase ⟨1464797659128026, 1464797662956102⟩ ⟨264822316527920, 264822316590238⟩ ⟨249154863252037, 249154863369300⟩ = true)

theorem expBase184 : Contains FixedConstants.scale ⟨264788401563121, 264788401638100⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (184 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249091050372216, 249091050513286⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (184 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log184 (by decide :
    checkBase ⟨1467873918441266, 1467873923395238⟩ ⟨264788401563121, 264788401638100⟩ ⟨249091050372216, 249091050513286⟩ = true)

theorem expBase185 : Contains FixedConstants.scale ⟨264771583699673, 264771583749335⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (185 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨249059409664315, 249059409757746⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (185 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log185 (by decide :
    checkBase ⟨1469399532957945, 1469399535603827⟩ ⟨264771583699673, 264771583749335⟩ ⟨249059409664315, 249059409757746⟩ = true)

theorem expBase187 : Contains FixedConstants.scale ⟨264738222124682, 264738222175215⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (187 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248996649978527, 248996650073585⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (187 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log187 (by decide :
    checkBase ⟨1472426174757432, 1472426177459608⟩ ⟨264738222124682, 264738222175215⟩ ⟨248996649978527, 248996650073585⟩ = true)

theorem expBase188 : Contains FixedConstants.scale ⟨264721676457441, 264721676520508⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (188 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248965527257063, 248965527375690⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (188 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log188 (by decide :
    checkBase ⟨1473927377616372, 1473927381444446⟩ ⟨264721676457441, 264721676520508⟩ ⟨248965527257063, 248965527375690⟩ = true)

theorem expBase190 : Contains FixedConstants.scale ⟨264688850597712, 264688850660408⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (190 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248903786935052, 248903787052967⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (190 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log190 (by decide :
    checkBase ⟨1476905976621361, 1476905980393141⟩ ⟨264688850597712, 264688850660408⟩ ⟨248903786935052, 248903787052967⟩ = true)

theorem expBase191 : Contains FixedConstants.scale ⟨264672568540461, 264672568579088⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (191 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248873165765690, 248873165838334⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (191 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log191 (by decide :
    checkBase ⟨1478383540044880, 1478383541621152⟩ ⟨264672568540461, 264672568579088⟩ ⟨248873165765690, 248873165838334⟩ = true)

theorem expBase193 : Contains FixedConstants.scale ⟨264640261556829, 264640261595708⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (193 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248812412582093, 248812412655201⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (193 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log193 (by decide :
    checkBase ⟨1481315597564644, 1481315599140918⟩ ⟨264640261556829, 264640261595708⟩ ⟨248812412582093, 248812412655201⟩ = true)

theorem expBase194 : Contains FixedConstants.scale ⟨264624234852517, 264624234903926⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (194 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248782277165844, 248782277262508⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (194 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log194 (by decide :
    checkBase ⟨1482770251281608, 1482770253983780⟩ ⟨264624234852517, 264624234903926⟩ ⟨248782277165844, 248782277262508⟩ = true)

theorem expBase196 : Contains FixedConstants.scale ⟨264592430674949, 264592430751414⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (196 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248722480373251, 248722480517010⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (196 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log196 (by decide :
    checkBase ⟨1485657198301112, 1485657203255088⟩ ⟨264592430674949, 264592430751414⟩ ⟨248722480373251, 248722480517010⟩ = true)

theorem expBase197 : Contains FixedConstants.scale ⟨264576651524050, 264576651563433⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (197 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248692815786734, 248692815860772⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (197 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log197 (by decide :
    checkBase ⟨1487089645711196, 1487089647287468⟩ ⟨264576651524050, 264576651563433⟩ ⟨248692815786734, 248692815860772⟩ = true)

theorem expBase199 : Contains FixedConstants.scale ⟨264545334852118, 264545334891753⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (199 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248633946114364, 248633946188867⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (199 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log199 (by decide :
    checkBase ⟨1489932851468694, 1489932853044968⟩ ⟨264545334852118, 264545334891753⟩ ⟨248633946114364, 248633946188867⟩ = true)

theorem expBase200 : Contains FixedConstants.scale ⟨264529795699258, 264529795787999⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (200 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248604737907567, 248604738074365⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (200 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log200 (by decide :
    checkBase ⟨1491343754338593, 1491343760362173⟩ ⟨264529795699258, 264529795787999⟩ ⟨248604737907567, 248604738074365⟩ = true)

theorem expBase202 : Contains FixedConstants.scale ⟨264498951902474, 264498951954885⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (202 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248546767371874, 248546767470375⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (202 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log202 (by decide :
    checkBase ⟨1494144525143902, 1494144527846074⟩ ⟨264498951902474, 264498951954885⟩ ⟨248546767371874, 248546767470375⟩ = true)

theorem expBase203 : Contains FixedConstants.scale ⟨264483645661827, 264483645714363⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (203 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248518001990912, 248518002089642⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (203 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log203 (by decide :
    checkBase ⟨1495534527853636, 1495534530555812⟩ ⟨264483645661827, 264483645714363⟩ ⟨248518001990912, 248518002089642⟩ = true)

theorem expBase205 : Contains FixedConstants.scale ⟨264453260715732, 264453260767898⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (205 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248460903773601, 248460903871624⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (205 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log205 (by decide :
    checkBase ⟨1498294108581191, 1498294111227071⟩ ⟨264453260715732, 264453260767898⟩ ⟨248460903773601, 248460903871624⟩ = true)

theorem expBase206 : Contains FixedConstants.scale ⟨264438180523559, 264438180576469⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (206 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248432568094651, 248432568194067⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (206 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log206 (by decide :
    checkBase ⟨1499663819171252, 1499663821873426⟩ ⟨264438180523559, 264438180576469⟩ ⟨248432568094651, 248432568194067⟩ = true)

theorem expBase208 : Contains FixedConstants.scale ⟨264408241049602, 264408241139945⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (208 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248376316615919, 248376316785650⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (208 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log208 (by decide :
    checkBase ⟨1502383403631258, 1502383409711130⟩ ⟨264408241049602, 264408241139945⟩ ⟨248376316615919, 248376316785650⟩ = true)

theorem expBase209 : Contains FixedConstants.scale ⟨264393380382358, 264393380435643⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (209 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248348398166378, 248348398266482⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (209 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log209 (by decide :
    checkBase ⟨1503733407809712, 1503733410511888⟩ ⟨264393380382358, 264393380435643⟩ ⟨248348398166378, 248348398266482⟩ = true)

theorem expBase211 : Contains FixedConstants.scale ⟨264363873622257, 264363873663400⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (211 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248292969035065, 248292969112350⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (211 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log211 (by decide :
    checkBase ⟨1506414142685798, 1506414144262070⟩ ⟨264363873622257, 264363873663400⟩ ⟨248292969035065, 248292969112350⟩ = true)

theorem expBase212 : Contains FixedConstants.scale ⟨264349226167235, 264349226233286⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (212 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248265455749731, 248265455873796⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (212 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log212 (by decide :
    checkBase ⟨1507744994992910, 1507744998820982⟩ ⟨264349226167235, 264349226233286⟩ ⟨248265455749731, 248265455873796⟩ = true)

theorem expBase214 : Contains FixedConstants.scale ⟨264320139836815, 264320139890724⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (214 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248210825487239, 248210825588487⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (214 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log214 (by decide :
    checkBase ⟨1510387972502150, 1510387975204322⟩ ⟨264320139836815, 264320139890724⟩ ⟨248210825487239, 248210825588487⟩ = true)

theorem expBase215 : Contains FixedConstants.scale ⟨264305699637596, 264305699691631⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (215 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248183705980832, 248183706082311⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (215 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log215 (by decide :
    checkBase ⟨1511700212561232, 1511700215263408⟩ ⟨264305699637596, 264305699691631⟩ ⟨248183705980832, 248183706082311⟩ = true)

theorem expBase217 : Contains FixedConstants.scale ⟨264277021984796, 264277022039078⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (217 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248129852128728, 248129852230660⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (217 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log217 (by decide :
    checkBase ⟨1514306480937450, 1514306483639626⟩ ⟨264277021984796, 264277022039078⟩ ⟨248129852128728, 248129852230660⟩ = true)

theorem expBase218 : Contains FixedConstants.scale ⟨264262783279492, 264262783333899⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (218 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248103115391358, 248103115493519⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (218 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log218 (by decide :
    checkBase ⟨1515600621041136, 1515600623743308⟩ ⟨264262783279492, 264262783333899⟩ ⟨248103115391358, 248103115493519⟩ = true)

theorem expBase220 : Contains FixedConstants.scale ⟨264234503035596, 264234503115025⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (220 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248050016418476, 248050016567604⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (220 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log220 (by decide :
    checkBase ⟨1518171185526944, 1518171190480920⟩ ⟨264234503035596, 264234503115025⟩ ⟨248050016418476, 248050016567604⟩ = true)

theorem expBase221 : Contains FixedConstants.scale ⟨264220460321893, 264220460376673⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (221 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨248023651937192, 248023652040037⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (221 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log221 (by decide :
    checkBase ⟨1519447719333978, 1519447722036154⟩ ⟨264220460321893, 264220460376673⟩ ⟨248023651937192, 248023652040037⟩ = true)

theorem expBase223 : Contains FixedConstants.scale ⟨264192566715052, 264192566757698⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (223 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247971287263791, 247971287343847⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (223 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log223 (by decide :
    checkBase ⟨1521983547649138, 1521983549225410⟩ ⟨264192566715052, 264192566757698⟩ ⟨247971287263791, 247971287343847⟩ = true)

theorem expBase224 : Contains FixedConstants.scale ⟨264178714645305, 264178714749993⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (224 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247945284825041, 247945285021552⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (224 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log224 (by decide :
    checkBase ⟨1523242942804344, 1523242950010116⟩ ⟨264178714645305, 264178714749993⟩ ⟨247945284825041, 247945285021552⟩ = true)

theorem expBase226 : Contains FixedConstants.scale ⟨264151197305745, 264151197361148⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (226 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247893634643711, 247893634747699⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (226 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log226 (by decide :
    checkBase ⟨1525744961323396, 1525744964025568⟩ ⟨264151197305745, 264151197361148⟩ ⟨247893634643711, 247893634747699⟩ = true)

theorem expBase227 : Contains FixedConstants.scale ⟨264137530880048, 264137530923194⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (227 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247867984695234, 247867984776212⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (227 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log227 (by decide :
    checkBase ⟨1526987679033934, 1526987680610206⟩ ⟨264137530880048, 264137530923194⟩ ⟨247867984695234, 247867984776212⟩ = true)

theorem expBase229 : Contains FixedConstants.scale ⟨264110379805706, 264110379849100⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (229 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247817029905356, 247817029986791⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (229 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log229 (by decide :
    checkBase ⟨1529456773609492, 1529456775185764⟩ ⟨264110379805706, 264110379849100⟩ ⟨247817029905356, 247817029986791⟩ = true)

theorem expBase230 : Contains FixedConstants.scale ⟨264096894087761, 264096894156040⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (230 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247791723022324, 247791723150452⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (230 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log230 (by decide :
    checkBase ⟨1530683244913498, 1530683248741574⟩ ⟨264096894087761, 264096894156040⟩ ⟨247791723022324, 247791723150452⟩ = true)

theorem expBase232 : Contains FixedConstants.scale ⟨264070099728025, 264070099808929⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (232 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247741445386285, 247741445538089⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (232 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log232 (by decide :
    checkBase ⟨1533120272356868, 1533120277310840⟩ ⟨264070099728025, 264070099808929⟩ ⟨247741445386285, 247741445538089⟩ = true)

theorem expBase233 : Contains FixedConstants.scale ⟨264056790076511, 264056790120404⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (233 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247716472705088, 247716472787442⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (233 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log233 (by decide :
    checkBase ⟨1534330920973180, 1534330922549452⟩ ⟨264056790076511, 264056790120404⟩ ⟨247716472705088, 247716472787442⟩ = true)

theorem expBase235 : Contains FixedConstants.scale ⟨264030343237743, 264030343294262⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (235 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247666854670002, 247666854776035⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (235 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log235 (by decide :
    checkBase ⟨1536736704088604, 1536736706790782⟩ ⟨264030343237743, 264030343294262⟩ ⟨247666854670002, 247666854776035⟩ = true)

theorem expBase236 : Contains FixedConstants.scale ⟨264017205085999, 264017205155017⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (236 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247642207474365, 247642207603841⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (236 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log236 (by decide :
    checkBase ⟨1537931928151510, 1537931931979582⟩ ⟨264017205085999, 264017205155017⟩ ⟨247642207474365, 247642207603841⟩ = true)

theorem expBase238 : Contains FixedConstants.scale ⟨263991096925391, 263991096994656⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (238 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247593232159712, 247593232289638⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (238 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log238 (by decide :
    checkBase ⟨1540307258507064, 1540307262335140⟩ ⟨263991096925391, 263991096994656⟩ ⟨247593232159712, 247593232289638⟩ = true)

theorem expBase239 : Contains FixedConstants.scale ⟨263978125976646, 263978126021286⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (239 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247568902246591, 247568902330322⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (239 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log239 (by decide :
    checkBase ⟨1541487449943562, 1541487451519834⟩ ⟨263978125976646, 263978126021286⟩ ⟨247568902246591, 247568902330322⟩ = true)

theorem expBase241 : Contains FixedConstants.scale ⟨263952347972064, 263952348016953⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (241 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247520553386826, 247520553471016⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (241 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log241 (by decide :
    checkBase ⟨1543833088323842, 1543833089900116⟩ ⟨263952347972064, 263952348016953⟩ ⟨247520553386826, 247520553471016⟩ = true)

theorem expBase242 : Contains FixedConstants.scale ⟨263939540004724, 263939540075100⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (242 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247496532700727, 247496532832711⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (242 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log242 (by decide :
    checkBase ⟨1544998616715295, 1544998620599667⟩ ⟨263939540004724, 263939540075100⟩ ⟨247496532700727, 247496532832711⟩ = true)

theorem expBase244 : Contains FixedConstants.scale ⟨263914083957457, 263914084027461⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (244 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247448794649698, 247448794780972⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (244 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log244 (by decide :
    checkBase ⟨1547315296269946, 1547315300098018⟩ ⟨263914083957457, 263914084027461⟩ ⟨247448794649698, 247448794780972⟩ = true)

theorem expBase245 : Contains FixedConstants.scale ⟨263901434986507, 263901435056633⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (245 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247425075585061, 247425075716558⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (245 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log245 (by decide :
    checkBase ⟨1548466524773344, 1548466528601424⟩ ⟨263901434986507, 263901435056633⟩ ⟨247425075585061, 247425075716558⟩ = true)

theorem expBase247 : Contains FixedConstants.scale ⟨263876293003364, 263876293061367⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (247 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247377933281701, 247377933390455⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (247 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log247 (by decide :
    checkBase ⟨1550754952386258, 1550754955088434⟩ ⟨263876293003364, 263876293061367⟩ ⟨247377933281701, 247377933390455⟩ = true)

theorem expBase248 : Contains FixedConstants.scale ⟨263863799126998, 263863799209862⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (248 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247354508394908, 247354508550268⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (248 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log248 (by decide :
    checkBase ⟨1551892225440682, 1551892230394654⟩ ⟨263863799126998, 263863799209862⟩ ⟨247354508394908, 247354508550268⟩ = true)

theorem expBase250 : Contains FixedConstants.scale ⟨263838963584910, 263838963667400⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (250 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247307947296205, 247307947450849⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (250 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log250 (by decide :
    checkBase ⟨1554153080810825, 1554153085708509⟩ ⟨263838963584910, 263838963667400⟩ ⟨247307947296205, 247307947450849⟩ = true)

theorem expBase251 : Contains FixedConstants.scale ⟨263826621109457, 263826621155587⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (251 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247284809539511, 247284809625987⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (251 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log251 (by decide :
    checkBase ⟨1555276736564828, 1555276738141100⟩ ⟨263826621109457, 263826621155587⟩ ⟨247284809539511, 247284809625987⟩ = true)

theorem expBase253 : Contains FixedConstants.scale ⟨263802084668628, 263802084727990⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (253 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247238815644529, 247238815755799⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (253 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log253 (by decide :
    checkBase ⟨1557510676101849, 1557510678860321⟩ ⟨263802084668628, 263802084727990⟩ ⟨247238815644529, 247238815755799⟩ = true)

theorem expBase254 : Contains FixedConstants.scale ⟨263789889942221, 263789890001087⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (254 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247215958053917, 247215958164253⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (254 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log254 (by decide :
    checkBase ⟨1558621032492094, 1558621035194266⟩ ⟨263789889942221, 263789890001087⟩ ⟨247215958053917, 247215958164253⟩ = true)

theorem expBase256 : Contains FixedConstants.scale ⟨263765645500490, 263765645633787⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (256 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247170517817672, 247170518067494⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (256 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log256 (by decide :
    checkBase ⟨1560828687307576, 1560828696765144⟩ ⟨263765645500490, 263765645633787⟩ ⟨247170517817672, 247170518067494⟩ = true)

theorem expBase257 : Contains FixedConstants.scale ⟨263753595107129, 263753595154001⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (257 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247147933876360, 247147933964203⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (257 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log257 (by decide :
    checkBase ⟨1561926060968424, 1561926062544696⟩ ⟨263753595107129, 263753595154001⟩ ⟨247147933876360, 247147933964203⟩ = true)

theorem expBase259 : Contains FixedConstants.scale ⟨263729635895023, 263729635954504⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (259 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247103034387384, 247103034498847⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (259 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log259 (by decide :
    checkBase ⟨1564108047895928, 1564108050598106⟩ ⟨263729635895023, 263729635954504⟩ ⟨247103034387384, 247103034498847⟩ = true)

theorem expBase260 : Contains FixedConstants.scale ⟨263717726380755, 263717726465083⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (260 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247080717512328, 247080717670345⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (260 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log260 (by decide :
    checkBase ⟨1565192730103490, 1565192735057466⟩ ⟨263717726380755, 263717726465083⟩ ⟨247080717512328, 247080717670345⟩ = true)

theorem expBase262 : Contains FixedConstants.scale ⟨263694045791548, 263694045851398⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (262 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247036346173654, 247036346285794⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (262 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log262 (by decide :
    checkBase ⟨1567349638156998, 1567349640859170⟩ ⟨263694045791548, 263694045851398⟩ ⟨247036346173654, 247036346285794⟩ = true)

theorem expBase263 : Contains FixedConstants.scale ⟨263682273990517, 263682274038130⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (263 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨247014290326355, 247014290415562⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (263 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log263 (by decide :
    checkBase ⟨1568421925642308, 1568421927218580⟩ ⟨263682273990517, 263682274038130⟩ ⟨247014290326355, 247014290415562⟩ = true)

theorem expBase265 : Contains FixedConstants.scale ⟨263658865618439, 263658865678657⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (265 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246970434926659, 246970435039473⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (265 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log265 (by decide :
    checkBase ⟨1570554321465142, 1570554324167318⟩ ⟨263658865618439, 263658865678657⟩ ⟨246970434926659, 246970435039473⟩ = true)

theorem expBase266 : Contains FixedConstants.scale ⟨263647228369963, 263647228442662⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (266 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246948634082725, 246948634218915⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (266 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log266 (by decide :
    checkBase ⟨1571614491559344, 1571614495387420⟩ ⟨263647228369963, 263647228442662⟩ ⟨246948634082725, 246948634218915⟩ = true)

theorem expBase268 : Contains FixedConstants.scale ⟨263624086086554, 263624086159497⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (268 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246905282938921, 246905283075556⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (268 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log268 (by decide :
    checkBase ⟨1573722928209858, 1573722932037930⟩ ⟨263624086086554, 263624086159497⟩ ⟨246905282938921, 246905283075556⟩ = true)

theorem expBase269 : Contains FixedConstants.scale ⟨263612580397062, 263612580445414⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (269 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246883731391269, 246883731481837⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (269 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log269 (by decide :
    checkBase ⟨1574771254483154, 1574771256059426⟩ ⟨263612580397062, 263612580445414⟩ ⟨246883731391269, 246883731481837⟩ = true)

theorem expBase271 : Contains FixedConstants.scale ⟨263589698248857, 263589698297454⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (271 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246840873156356, 246840873247375⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (271 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log271 (by decide :
    checkBase ⟨1576856263844326, 1576856265420598⟩ ⟨263589698248857, 263589698297454⟩ ⟨246840873156356, 246840873247375⟩ = true)

theorem expBase272 : Contains FixedConstants.scale ⟨263578321138920, 263578321237062⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (272 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246819565228448, 246819565412252⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (272 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log272 (by decide :
    checkBase ⟨1577893003010296, 1577893009090168⟩ ⟨263578321138920, 263578321237062⟩ ⟨246819565228448, 246819565412252⟩ = true)

theorem expBase274 : Contains FixedConstants.scale ⟨263555693393990, 263555693455311⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (274 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246777188978295, 246777189093130⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (274 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log274 (by decide :
    checkBase ⟨1579955101663444, 1579955104365616⟩ ⟨263555693393990, 263555693455311⟩ ⟨246777188978295, 246777189093130⟩ = true)

theorem expBase275 : Contains FixedConstants.scale ⟨263544442091471, 263544442165267⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (275 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246756119385710, 246756119523901⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (275 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log275 (by decide :
    checkBase ⟨1580980511999176, 1580980515827256⟩ ⟨263544442091471, 263544442165267⟩ ⟨246756119385710, 246756119523901⟩ = true)

theorem expBase277 : Contains FixedConstants.scale ⟨263522063163027, 263522063212362⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (277 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246714214475568, 246714214567946⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (277 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log277 (by decide :
    checkBase ⟨1583020195781286, 1583020197357558⟩ ⟨263522063163027, 263522063212362⟩ ⟨246714214475568, 246714214567946⟩ = true)

theorem expBase278 : Contains FixedConstants.scale ⟨263510934914153, 263510934975962⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (278 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246693377971961, 246693378087691⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (278 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log278 (by decide :
    checkBase ⟨1584034520556402, 1584034523258574⟩ ⟨263510934914153, 263510934975962⟩ ⟨246693377971961, 246693378087691⟩ = true)

theorem expBase280 : Contains FixedConstants.scale ⟨263488799395095, 263488799494202⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (280 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246651934100827, 246651934286376⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (280 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log280 (by decide :
    checkBase ⟨1586052269276576, 1586052275356452⟩ ⟨263488799395095, 263488799494202⟩ ⟨246651934100827, 246651934286376⟩ = true)

theorem expBase281 : Contains FixedConstants.scale ⟨263477791583171, 263477791632996⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (281 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246631325700068, 246631325793347⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (281 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log281 (by decide :
    checkBase ⟨1587055748444018, 1587055750020290⟩ ⟨263477791583171, 263477791632996⟩ ⟨246631325700068, 246631325793347⟩ = true)

theorem expBase283 : Contains FixedConstants.scale ⟨263455894313381, 263455894363451⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (283 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246590333036292, 246590333130023⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (283 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log283 (by decide :
    checkBase ⟨1589052033242260, 1589052034818532⟩ ⟨263455894313381, 263455894363451⟩ ⟨246590333036292, 246590333130023⟩ = true)

theorem expBase284 : Contains FixedConstants.scale ⟨263445004307422, 263445004382312⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (284 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246569947728892, 246569947869078⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (284 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log284 (by decide :
    checkBase ⟨1590044890206506, 1590044894034578⟩ ⟨263445004307422, 263445004382312⟩ ⟨246569947728892, 246569947869078⟩ = true)

theorem expBase286 : Contains FixedConstants.scale ⟨263423340223403, 263423340299153⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (286 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246529396628342, 246529396770127⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (286 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log286 (by decide :
    checkBase ⟨1592020161291841, 1592020165176213⟩ ⟨263423340223403, 263423340299153⟩ ⟨246529396628342, 246529396770127⟩ = true)

theorem expBase287 : Contains FixedConstants.scale ⟨263412565597202, 263412565660108⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (287 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246509229791414, 246509229909154⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (287 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log287 (by decide :
    checkBase ⟨1593002623519174, 1593002626221350⟩ ⟨263412565597202, 263412565660108⟩ ⟨246509229791414, 246509229909154⟩ = true)

theorem expBase289 : Contains FixedConstants.scale ⟨263391129813579, 263391129876729⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (289 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246469110949738, 246469111067924⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (289 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log289 (by decide :
    checkBase ⟨1594957318713016, 1594957321415192⟩ ⟨263391129813579, 263391129876729⟩ ⟨246469110949738, 246469111067924⟩ = true)

theorem expBase290 : Contains FixedConstants.scale ⟨263380468130599, 263380468206216⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (290 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246449157944160, 246449158085673⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (290 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log290 (by decide :
    checkBase ⟨1595929598829100, 1595929602657176⟩ ⟨263380468130599, 263380468206216⟩ ⟨246449157944160, 246449158085673⟩ = true)

theorem expBase292 : Contains FixedConstants.scale ⟨263359255912361, 263359255988219⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (292 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246409462344532, 246409462486484⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (292 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log292 (by decide :
    checkBase ⟨1597864142366576, 1597864146194648⟩ ⟨263359255912361, 263359255988219⟩ ⟨246409462344532, 246409462486484⟩ = true)

theorem expBase293 : Contains FixedConstants.scale ⟨263348704873426, 263348704924717⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (293 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246389718791245, 246389718887222⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (293 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log293 (by decide :
    checkBase ⟨1598826452042470, 1598826453618742⟩ ⟨263348704873426, 263348704924717⟩ ⟨246389718791245, 246389718887222⟩ = true)

theorem expBase295 : Contains FixedConstants.scale ⟨263327711625327, 263327711689206⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (295 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246350437684240, 246350437803762⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (295 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log295 (by decide :
    checkBase ⟨1600741254623742, 1600741257325918⟩ ⟨263327711625327, 263327711689206⟩ ⟨246350437684240, 246350437803762⟩ = true)

theorem expBase296 : Contains FixedConstants.scale ⟨263317268927996, 263317269016682⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (296 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246330899200936, 246330899366867⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (296 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log296 (by decide :
    checkBase ⟨1601693792399160, 1601693797353134⟩ ⟨263317268927996, 263317269016682⟩ ⟨246330899200936, 246330899366867⟩ = true)

theorem expBase298 : Contains FixedConstants.scale ⟨263296490225254, 263296490289496⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (298 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246292024161708, 246292024281895⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (298 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log298 (by decide :
    checkBase ⟨1603589255076472, 1603589257778644⟩ ⟨263296490225254, 263296490289496⟩ ⟨246292024161708, 246292024281895⟩ = true)

theorem expBase299 : Contains FixedConstants.scale ⟨263286153715372, 263286153780352⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (299 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨246272686646287, 246272686767850⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (299 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log299 (by decide :
    checkBase ⟨1604532220678395, 1604532223436867⟩ ⟨263286153715372, 263286153780352⟩ ⟨246272686646287, 246272686767850⟩ = true)

end F8Direct.FixedExpBase
