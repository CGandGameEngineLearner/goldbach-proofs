import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs04

namespace F8Direct.FixedTrigs
open FixedPoint

def cert193 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1481315597564644,1481315599140918⟩ 3350

theorem trig193 : Contains FixedConstants.scale ⟨-243920237419678,-243919357359395⟩
    (Real.cos (1000*Real.log (193:ℝ))) ∧
    Contains FixedConstants.scale ⟨-140468980745832,-140467275469212⟩
      (Real.sin (1000*Real.log (193:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1481315597564644,1481315599140918⟩ cert193 = true := by decide
  have h := FixedTrigCertificate.sound cert193 FixedIntegerLogs.log193 hc
  exact h

def cert194 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1482770251281608,1482770253983780⟩ 3354

theorem trig194 : Contains FixedConstants.scale ⟨-233462855708190,-233461197228930⟩
    (Real.cos (1000*Real.log (194:ℝ))) ∧
    Contains FixedConstants.scale ⟨157236083195941,157239002687734⟩
      (Real.sin (1000*Real.log (194:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1482770251281608,1482770253983780⟩ cert194 = true := by decide
  have h := FixedTrigCertificate.sound cert194 FixedIntegerLogs.log194 hc
  exact h

def cert196 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1485657198301112,1485657203255088⟩ 3360

theorem trig196 : Contains FixedConstants.scale ⟨273473405550028,273474645862278⟩
    (Real.cos (1000*Real.log (196:ℝ))) ∧
    Contains FixedConstants.scale ⟨66631694947328,66636752518050⟩
      (Real.sin (1000*Real.log (196:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1485657198301112,1485657203255088⟩ cert196 = true := by decide
  have h := FixedTrigCertificate.sound cert196 FixedIntegerLogs.log196 hc
  exact h

def cert197 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1487089645711196,1487089647287468⟩ 3363

theorem trig197 : Contains FixedConstants.scale ⟨162555207780646,162556941838659⟩
    (Real.cos (1000*Real.log (197:ℝ))) ∧
    Contains FixedConstants.scale ⟨-229791038508020,-229790011342791⟩
      (Real.sin (1000*Real.log (197:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1487089645711196,1487089647287468⟩ cert197 = true := by decide
  have h := FixedTrigCertificate.sound cert197 FixedIntegerLogs.log197 hc
  exact h

def cert199 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1489932851468694,1489932853044968⟩ 3370

theorem trig199 : Contains FixedConstants.scale ⟨-270606718857311,-270606223094650⟩
    (Real.cos (1000*Real.log (199:ℝ))) ∧
    Contains FixedConstants.scale ⟨77460779307544,77462432377738⟩
      (Real.sin (1000*Real.log (199:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1489932851468694,1489932853044968⟩ cert199 = true := by decide
  have h := FixedTrigCertificate.sound cert199 FixedIntegerLogs.log199 hc
  exact h

def cert200 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1491343754338593,1491343760362173⟩ 3373

theorem trig200 : Contains FixedConstants.scale ⟨-6013834119684,-6007753785108⟩
    (Real.cos (1000*Real.log (200:ℝ))) ∧
    Contains FixedConstants.scale ⟨281410697767947,281410882704081⟩
      (Real.sin (1000*Real.log (200:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1491343754338593,1491343760362173⟩ cert200 = true := by decide
  have h := FixedTrigCertificate.sound cert200 FixedIntegerLogs.log200 hc
  exact h

def cert202 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1494144525143902,1494144527846074⟩ 3379

theorem trig202 : Contains FixedConstants.scale ⟨146379531180786,146382426386186⟩
    (Real.cos (1000*Real.log (202:ℝ))) ∧
    Contains FixedConstants.scale ⟨-240418677681735,-240417143175967⟩
      (Real.sin (1000*Real.log (202:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1494144525143902,1494144527846074⟩ cert202 = true := by decide
  have h := FixedTrigCertificate.sound cert202 FixedIntegerLogs.log202 hc
  exact h

def cert203 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1495534527853636,1495534530555812⟩ 3382

theorem trig203 : Contains FixedConstants.scale ⟨-201525177291551,-201523030679799⟩
    (Real.cos (1000*Real.log (203:ℝ))) ∧
    Contains FixedConstants.scale ⟨-196511569832755,-196508534246309⟩
      (Real.sin (1000*Real.log (203:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1495534527853636,1495534530555812⟩ cert203 = true := by decide
  have h := FixedTrigCertificate.sound cert203 FixedIntegerLogs.log203 hc
  exact h

def cert205 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1498294108581191,1498294111227071⟩ 3389

theorem trig205 : Contains FixedConstants.scale ⟨114457376196119,114460156388611⟩
    (Real.cos (1000*Real.log (205:ℝ))) ∧
    Contains FixedConstants.scale ⟨257151811013092,257152975424937⟩
      (Real.sin (1000*Real.log (205:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1498294108581191,1498294111227071⟩ cert205 = true := by decide
  have h := FixedTrigCertificate.sound cert205 FixedIntegerLogs.log205 hc
  exact h

def cert206 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1499663819171252,1499663821873426⟩ 3392

theorem trig206 : Contains FixedConstants.scale ⟨271651088040547,271651860345481⟩
    (Real.cos (1000*Real.log (206:ℝ))) ∧
    Contains FixedConstants.scale ⟨-73714616990610,-73711826788765⟩
      (Real.sin (1000*Real.log (206:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1499663819171252,1499663821873426⟩ cert206 = true := by decide
  have h := FixedTrigCertificate.sound cert206 FixedIntegerLogs.log206 hc
  exact h

def cert208 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1502383403631258,1502383409711130⟩ 3398

theorem trig208 : Contains FixedConstants.scale ⟨-281366025402256,-281365799851081⟩
    (Real.cos (1000*Real.log (208:ℝ))) ∧
    Contains FixedConstants.scale ⟨7831835274117,7837972228157⟩
      (Real.sin (1000*Real.log (208:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1502383403631258,1502383409711130⟩ cert208 = true := by decide
  have h := FixedTrigCertificate.sound cert208 FixedIntegerLogs.log208 hc
  exact h

def cert209 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1503733407809712,1503733410511888⟩ 3401

theorem trig209 : Contains FixedConstants.scale ⟨-15740162337565,-15737402455102⟩
    (Real.cos (1000*Real.log (209:ℝ))) ∧
    Contains FixedConstants.scale ⟨281034508442792,281034715909951⟩
      (Real.sin (1000*Real.log (209:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1503733407809712,1503733410511888⟩ cert209 = true := by decide
  have h := FixedTrigCertificate.sound cert209 FixedIntegerLogs.log209 hc
  exact h

def cert211 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1506414142685798,1506414144262070⟩ 3407

theorem trig211 : Contains FixedConstants.scale ⟨43466683139697,43468322031572⟩
    (Real.cos (1000*Real.log (211:ℝ))) ∧
    Contains FixedConstants.scale ⟨-278098583878196,-278098283184614⟩
      (Real.sin (1000*Real.log (211:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1506414142685798,1506414144262070⟩ cert211 = true := by decide
  have h := FixedTrigCertificate.sound cert211 FixedIntegerLogs.log211 hc
  exact h

def cert212 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1507744994992910,1507744998820982⟩ 3410

theorem trig212 : Contains FixedConstants.scale ⟨-277379605550127,-277378895417509⟩
    (Real.cos (1000*Real.log (212:ℝ))) ∧
    Contains FixedConstants.scale ⟨-47844546664891,-47840643656457⟩
      (Real.sin (1000*Real.log (212:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1507744994992910,1507744998820982⟩ cert212 = true := by decide
  have h := FixedTrigCertificate.sound cert212 FixedIntegerLogs.log212 hc
  exact h

def cert214 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1510387972502150,1510387975204322⟩ 3416

theorem trig214 : Contains FixedConstants.scale ⟨278884743482983,278885166632651⟩
    (Real.cos (1000*Real.log (214:ℝ))) ∧
    Contains FixedConstants.scale ⟨38095130295205,38097897072417⟩
      (Real.sin (1000*Real.log (214:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1510387972502150,1510387975204322⟩ cert214 = true := by decide
  have h := FixedTrigCertificate.sound cert214 FixedIntegerLogs.log214 hc
  exact h

def cert215 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1511700212561232,1511700215263408⟩ 3419

theorem trig215 : Contains FixedConstants.scale ⟨24003700166886,24006461924352⟩
    (Real.cos (1000*Real.log (215:ℝ))) ∧
    Contains FixedConstants.scale ⟨-280449637355174,-280449350329564⟩
      (Real.sin (1000*Real.log (215:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1511700212561232,1511700215263408⟩ cert215 = true := by decide
  have h := FixedTrigCertificate.sound cert215 FixedIntegerLogs.log215 hc
  exact h

def cert217 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1514306480937450,1514306483639626⟩ 3425

theorem trig217 : Contains FixedConstants.scale ⟨22511053618310,22513814979008⟩
    (Real.cos (1000*Real.log (217:ℝ))) ∧
    Contains FixedConstants.scale ⟨280573121159143,280573393806050⟩
      (Real.sin (1000*Real.log (217:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1514306480937450,1514306483639626⟩ cert217 = true := by decide
  have h := FixedTrigCertificate.sound cert217 FixedIntegerLogs.log217 hc
  exact h

def cert218 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1515600621041136,1515600623743308⟩ 3428

theorem trig218 : Contains FixedConstants.scale ⟨276153951272552,276154533805773⟩
    (Real.cos (1000*Real.log (218:ℝ))) ∧
    Contains FixedConstants.scale ⟨-54471534110623,-54468758529142⟩
      (Real.sin (1000*Real.log (218:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1515600621041136,1515600623743308⟩ cert218 = true := by decide
  have h := FixedTrigCertificate.sound cert218 FixedIntegerLogs.log218 hc
  exact h

def cert220 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1518171185526944,1518171190480920⟩ 3434

theorem trig220 : Contains FixedConstants.scale ⟨-248746898719287,-248744429262702⟩
    (Real.cos (1000*Real.log (220:ℝ))) ∧
    Contains FixedConstants.scale ⟨131731055796757,131736264259226⟩
      (Real.sin (1000*Real.log (220:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1518171185526944,1518171190480920⟩ cert220 = true := by decide
  have h := FixedTrigCertificate.sound cert220 FixedIntegerLogs.log220 hc
  exact h

def cert221 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1519447719333978,1519447722036154⟩ 3437

theorem trig221 : Contains FixedConstants.scale ⟨173524303597824,173527265228346⟩
    (Real.cos (1000*Real.log (221:ℝ))) ∧
    Contains FixedConstants.scale ⟨221622550196525,221624402447937⟩
      (Real.sin (1000*Real.log (221:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1519447719333978,1519447722036154⟩ cert221 = true := by decide
  have h := FixedTrigCertificate.sound cert221 FixedIntegerLogs.log221 hc
  exact h

def cert223 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1521983547649138,1521983549225410⟩ 3442

theorem trig223 : Contains FixedConstants.scale ⟨-248247042048731,-248246211970840⟩
    (Real.cos (1000*Real.log (223:ℝ))) ∧
    Contains FixedConstants.scale ⟨-132672528499372,-132670831876852⟩
      (Real.sin (1000*Real.log (223:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1521983547649138,1521983549225410⟩ cert223 = true := by decide
  have h := FixedTrigCertificate.sound cert223 FixedIntegerLogs.log223 hc
  exact h

def cert224 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1523242942804344,1523242950010116⟩ 3445

theorem trig224 : Contains FixedConstants.scale ⟨-70379437968319,-70372098960485⟩
    (Real.cos (1000*Real.log (224:ℝ))) ∧
    Contains FixedConstants.scale ⟨272534221882263,272536099140351⟩
      (Real.sin (1000*Real.log (224:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1523242942804344,1523242950010116⟩ cert224 = true := by decide
  have h := FixedTrigCertificate.sound cert224 FixedIntegerLogs.log224 hc
  exact h

def cert226 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1525744961323396,1525744964025568⟩ 3451

theorem trig226 : Contains FixedConstants.scale ⟨-78633438019950,-78630643305448⟩
    (Real.cos (1000*Real.log (226:ℝ))) ∧
    Contains FixedConstants.scale ⟨-270269100494359,-270268279134082⟩
      (Real.sin (1000*Real.log (226:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1525744961323396,1525744964025568⟩ cert226 = true := by decide
  have h := FixedTrigCertificate.sound cert226 FixedIntegerLogs.log226 hc
  exact h

def cert227 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1526987679033934,1526987680610206⟩ 3454

theorem trig227 : Contains FixedConstants.scale ⟨-235367361831927,-235366390228844⟩
    (Real.cos (1000*Real.log (227:ℝ))) ∧
    Contains FixedConstants.scale ⟨154370756380330,154372478980068⟩
      (Real.sin (1000*Real.log (227:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1526987679033934,1526987680610206⟩ cert227 = true := by decide
  have h := FixedTrigCertificate.sound cert227 FixedIntegerLogs.log227 hc
  exact h

def cert229 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1529456773609492,1529456775185764⟩ 3459

theorem trig229 : Contains FixedConstants.scale ⟨93206173886910,93207836552744⟩
    (Real.cos (1000*Real.log (229:ℝ))) ∧
    Contains FixedConstants.scale ⟨-265595129751170,-265594541430185⟩
      (Real.sin (1000*Real.log (229:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1529456773609492,1529456775185764⟩ cert229 = true := by decide
  have h := FixedTrigCertificate.sound cert229 FixedIntegerLogs.log229 hc
  exact h

def cert230 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1530683244913498,1530683248741574⟩ 3462

theorem trig230 : Contains FixedConstants.scale ⟨-281431571251046,-281431447679692⟩
    (Real.cos (1000*Real.log (230:ℝ))) ∧
    Contains FixedConstants.scale ⟨4944570693503,4948455263291⟩
      (Real.sin (1000*Real.log (230:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1530683244913498,1530683248741574⟩ cert230 = true := by decide
  have h := FixedTrigCertificate.sound cert230 FixedIntegerLogs.log230 hc
  exact h

def cert232 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1533120272356868,1533120277310840⟩ 3468

theorem trig232 : Contains FixedConstants.scale ⟨199251401767937,199255347496903⟩
    (Real.cos (1000*Real.log (232:ℝ))) ∧
    Contains FixedConstants.scale ⟨-198814884610734,-198809350618003⟩
      (Real.sin (1000*Real.log (232:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1533120272356868,1533120277310840⟩ cert232 = true := by decide
  have h := FixedTrigCertificate.sound cert232 FixedIntegerLogs.log232 hc
  exact h

def cert233 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1534330920973180,1534330922549452⟩ 3470

theorem trig233 : Contains FixedConstants.scale ⟨-261894354917405,-261893707172624⟩
    (Real.cos (1000*Real.log (233:ℝ))) ∧
    Contains FixedConstants.scale ⟨-103149654671855,-103147984858685⟩
      (Real.sin (1000*Real.log (233:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1534330920973180,1534330922549452⟩ cert233 = true := by decide
  have h := FixedTrigCertificate.sound cert233 FixedIntegerLogs.log233 hc
  exact h

def cert235 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1536736704088604,1536736706790782⟩ 3476

theorem trig235 : Contains FixedConstants.scale ⟨246676272482153,246677686911121⟩
    (Real.cos (1000*Real.log (235:ℝ))) ∧
    Contains FixedConstants.scale ⟨-135569243623957,-135566369977002⟩
      (Real.sin (1000*Real.log (235:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1536736704088604,1536736706790782⟩ cert235 = true := by decide
  have h := FixedTrigCertificate.sound cert235 FixedIntegerLogs.log235 hc
  exact h

def cert236 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1537931928151510,1537931931979582⟩ 3478

theorem trig236 : Contains FixedConstants.scale ⟨-231965413329079,-231963051001050⟩
    (Real.cos (1000*Real.log (236:ℝ))) ∧
    Contains FixedConstants.scale ⟨-159440944009245,-159436824052548⟩
      (Real.sin (1000*Real.log (236:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1537931928151510,1537931931979582⟩ cert236 = true := by decide
  have h := FixedTrigCertificate.sound cert236 FixedIntegerLogs.log236 hc
  exact h

def cert238 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1540307258507064,1540307262335140⟩ 3484

theorem trig238 : Contains FixedConstants.scale ⟨261003962459966,261005487787494⟩
    (Real.cos (1000*Real.log (238:ℝ))) ∧
    Contains FixedConstants.scale ⟨-105380810798400,-105376831785515⟩
      (Real.sin (1000*Real.log (238:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1540307258507064,1540307262335140⟩ cert238 = true := by decide
  have h := FixedTrigCertificate.sound cert238 FixedIntegerLogs.log238 hc
  exact h

def cert239 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1541487449943562,1541487451519834⟩ 3486

theorem trig239 : Contains FixedConstants.scale ⟨-221053150255647,-221052041128083⟩
    (Real.cos (1000*Real.log (239:ℝ))) ∧
    Contains FixedConstants.scale ⟨-174253316813827,-174251564535671⟩
      (Real.sin (1000*Real.log (239:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1541487449943562,1541487451519834⟩ cert239 = true := by decide
  have h := FixedTrigCertificate.sound cert239 FixedIntegerLogs.log239 hc
  exact h

end F8Direct.FixedTrigs
