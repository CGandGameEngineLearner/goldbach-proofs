import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs06

namespace F8Direct.FixedTrigs
open FixedPoint

def cert289 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1594957318713016,1594957321415192⟩ 3607

theorem trig289 : Contains FixedConstants.scale ⟨150547135962298,150550040166537⟩
    (Real.cos (1000*Real.log (289:ℝ))) ∧
    Contains FixedConstants.scale ⟨-237831161620202,-237829579955714⟩
      (Real.sin (1000*Real.log (289:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1594957318713016,1594957321415192⟩ cert289 = true := by decide
  have h := FixedTrigCertificate.sound cert289 FixedIntegerLogs.log289 hc
  exact h

def cert290 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1595929598829100,1595929602657176⟩ 3610

theorem trig290 : Contains FixedConstants.scale ⟨-216402386136844,-216399672147649⟩
    (Real.cos (1000*Real.log (290:ℝ))) ∧
    Contains FixedConstants.scale ⟨179994450499905,179998649478056⟩
      (Real.sin (1000*Real.log (290:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1595929598829100,1595929602657176⟩ cert290 = true := by decide
  have h := FixedTrigCertificate.sound cert290 FixedIntegerLogs.log290 hc
  exact h

def cert292 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1597864142366576,1597864146194648⟩ 3614

theorem trig292 : Contains FixedConstants.scale ⟨-279950768999738,-279950314114900⟩
    (Real.cos (1000*Real.log (292:ℝ))) ∧
    Contains FixedConstants.scale ⟨29253084561833,29256975851433⟩
      (Real.sin (1000*Real.log (292:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1597864142366576,1597864146194648⟩ cert292 = true := by decide
  have h := FixedTrigCertificate.sound cert292 FixedIntegerLogs.log292 hc
  exact h

def cert293 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1598826452042470,1598826453618742⟩ 3616

theorem trig293 : Contains FixedConstants.scale ⟨277268749468215,277269078603190⟩
    (Real.cos (1000*Real.log (293:ℝ))) ∧
    Contains FixedConstants.scale ⟨48477131702037,48478772153660⟩
      (Real.sin (1000*Real.log (293:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1598826452042470,1598826453618742⟩ cert293 = true := by decide
  have h := FixedTrigCertificate.sound cert293 FixedIntegerLogs.log293 hc
  exact h

def cert295 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1600741254623742,1600741257325918⟩ 3620

theorem trig295 : Contains FixedConstants.scale ⟨216609333617356,216611262781514⟩
    (Real.cos (1000*Real.log (295:ℝ))) ∧
    Contains FixedConstants.scale ⟨179743168226778,179746148012393⟩
      (Real.sin (1000*Real.log (295:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1600741254623742,1600741257325918⟩ cert295 = true := by decide
  have h := FixedTrigCertificate.sound cert295 FixedIntegerLogs.log295 hc
  exact h

def cert296 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1601693792399160,1601693797353134⟩ 3623

theorem trig296 : Contains FixedConstants.scale ⟨-167111769646810,-167106418974752⟩
    (Real.cos (1000*Real.log (296:ℝ))) ∧
    Contains FixedConstants.scale ⟨-226502626508378,-226499419851824⟩
      (Real.sin (1000*Real.log (296:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1601693792399160,1601693797353134⟩ cert296 = true := by decide
  have h := FixedTrigCertificate.sound cert296 FixedIntegerLogs.log296 hc
  exact h

def cert298 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1603589255076472,1603589257778644⟩ 3627

theorem trig298 : Contains FixedConstants.scale ⟨-51719851547823,-51717077673923⟩
    (Real.cos (1000*Real.log (298:ℝ))) ∧
    Contains FixedConstants.scale ⟨-276683061760326,-276682506126857⟩
      (Real.sin (1000*Real.log (298:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1603589255076472,1603589257778644⟩ cert298 = true := by decide
  have h := FixedTrigCertificate.sound cert298 FixedIntegerLogs.log298 hc
  exact h

def cert299 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1604532220678395,1604532223436867⟩ 3629

theorem trig299 : Contains FixedConstants.scale ⟨-6672708436950,-6669893409822⟩
    (Real.cos (1000*Real.log (299:ℝ))) ∧
    Contains FixedConstants.scale ⟨281395845768931,281395967449251⟩
      (Real.sin (1000*Real.log (299:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1604532220678395,1604532223436867⟩ cert299 = true := by decide
  have h := FixedTrigCertificate.sound cert299 FixedIntegerLogs.log299 hc
  exact h

def cert301 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1606408727499215,1606408730257687⟩ 3633

theorem trig301 : Contains FixedConstants.scale ⟨-111479225249391,-111476333611155⟩
    (Real.cos (1000*Real.log (301:ℝ))) ∧
    Contains FixedConstants.scale ⟨258458047502054,258459227159824⟩
      (Real.sin (1000*Real.log (301:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1606408727499215,1606408730257687⟩ cert301 = true := by decide
  have h := FixedTrigCertificate.sound cert301 FixedIntegerLogs.log301 hc
  exact h

def cert302 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1607342310367426,1607342313069598⟩ 3635

theorem trig302 : Contains FixedConstants.scale ⟨154811007369520,154813921191769⟩
    (Real.cos (1000*Real.log (302:ℝ))) ∧
    Contains FixedConstants.scale ⟨-235077959132641,-235076328671332⟩
      (Real.sin (1000*Real.log (302:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1607342310367426,1607342313069598⟩ cert302 = true := by decide
  have h := FixedTrigCertificate.sound cert302 FixedIntegerLogs.log302 hc
  exact h

def cert304 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1609200236062576,1609200242142448⟩ 3640

theorem trig304 : Contains FixedConstants.scale ⟨220461790361601,220465928111064⟩
    (Real.cos (1000*Real.log (304:ℝ))) ∧
    Contains FixedConstants.scale ⟨-175000015421573,-174993412738616⟩
      (Real.sin (1000*Real.log (304:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1609200236062576,1609200242142448⟩ cert304 = true := by decide
  have h := FixedTrigCertificate.sound cert304 FixedIntegerLogs.log304 hc
  exact h

def cert305 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1610124622742178,1610124625444354⟩ 3642

theorem trig305 : Contains FixedConstants.scale ⟨-243080232705218,-243078748146925⟩
    (Real.cos (1000*Real.log (305:ℝ))) ∧
    Contains FixedConstants.scale ⟨141915870643330,141918756649906⟩
      (Real.sin (1000*Real.log (305:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1610124622742178,1610124625444354⟩ cert305 = true := by decide
  have h := FixedTrigCertificate.sound cert305 FixedIntegerLogs.log305 hc
  exact h

def cert307 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1611964335584462,1611964337160734⟩ 3646

theorem trig307 : Contains FixedConstants.scale ⟨-270848356046484,-270847865228994⟩
    (Real.cos (1000*Real.log (307:ℝ))) ∧
    Contains FixedConstants.scale ⟨76611597478027,76613250085919⟩
      (Real.sin (1000*Real.log (307:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1611964335584462,1611964337160734⟩ cert307 = true := by decide
  have h := FixedTrigCertificate.sound cert307 FixedIntegerLogs.log307 hc
  exact h

def cert308 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1612879700464927,1612879705475199⟩ 3648

theorem trig308 : Contains FixedConstants.scale ⟨277641595690786,277642479770640⟩
    (Real.cos (1000*Real.log (308:ℝ))) ∧
    Contains FixedConstants.scale ⟨-46295755785000,-46290666391054⟩
      (Real.sin (1000*Real.log (308:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1612879700464927,1612879705475199⟩ cert308 = true := by decide
  have h := FixedTrigCertificate.sound cert308 FixedIntegerLogs.log308 hc
  exact h

def cert310 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1614701551912914,1614701555740990⟩ 3652

theorem trig310 : Contains FixedConstants.scale ⟨281393083162157,281393231759792⟩
    (Real.cos (1000*Real.log (310:ℝ))) ∧
    Contains FixedConstants.scale ⟨6784326466374,6788211210142⟩
      (Real.sin (1000*Real.log (310:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1614701551912914,1614701555740990⟩ cert310 = true := by decide
  have h := FixedTrigCertificate.sound cert310 FixedIntegerLogs.log310 hc
  exact h

def cert311 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1615608075486518,1615608077062790⟩ 3654

theorem trig311 : Contains FixedConstants.scale ⟨-279979439570075,-279979220707517⟩
    (Real.cos (1000*Real.log (311:ℝ))) ∧
    Contains FixedConstants.scale ⟨-28979037239082,-28977401874397⟩
      (Real.sin (1000*Real.log (311:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1615608075486518,1615608077062790⟩ cert311 = true := by decide
  have h := FixedTrigCertificate.sound cert311 FixedIntegerLogs.log311 hc
  exact h

def cert313 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1617412408438868,1617412410015140⟩ 3658

theorem trig313 : Contains FixedConstants.scale ⟨-274048354958083,-274047935759290⟩
    (Real.cos (1000*Real.log (313:ℝ))) ∧
    Contains FixedConstants.scale ⟨-64233031223258,-64231384692541⟩
      (Real.sin (1000*Real.log (313:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1617412408438868,1617412410015140⟩ cert313 = true := by decide
  have h := FixedTrigCertificate.sound cert313 FixedIntegerLogs.log313 hc
  exact h

def cert314 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1618310255452862,1618310258155034⟩ 3660

theorem trig314 : Contains FixedConstants.scale ⟨270634459067516,270635267740850⟩
    (Real.cos (1000*Real.log (314:ℝ))) ∧
    Contains FixedConstants.scale ⟨77360953404737,77363746922656⟩
      (Real.sin (1000*Real.log (314:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1618310255452862,1618310258155034⟩ cert314 = true := by decide
  have h := FixedTrigCertificate.sound cert314 FixedIntegerLogs.log314 hc
  exact h

def cert316 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1620097403602892,1620097407430964⟩ 3664

theorem trig316 : Contains FixedConstants.scale ⟨264938710733429,264940085744989⟩
    (Real.cos (1000*Real.log (316:ℝ))) ∧
    Contains FixedConstants.scale ⟨95052097884455,95056058410967⟩
      (Real.sin (1000*Real.log (316:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1620097403602892,1620097407430964⟩ cert316 = true := by decide
  have h := FixedTrigCertificate.sound cert316 FixedIntegerLogs.log316 hc
  exact h

def cert317 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1620986741887938,1620986743464210⟩ 3666

theorem trig317 : Contains FixedConstants.scale ⟨-263189141969484,-263188514342683⟩
    (Real.cos (1000*Real.log (317:ℝ))) ∧
    Contains FixedConstants.scale ⟨-99799647519793,-99797980213003⟩
      (Real.sin (1000*Real.log (317:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1620986741887938,1620986743464210⟩ cert317 = true := by decide
  have h := FixedTrigCertificate.sound cert317 FixedIntegerLogs.log317 hc
  exact h

def cert319 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1622757030017451,1622757032775923⟩ 3670

theorem trig319 : Contains FixedConstants.scale ⟨-262571273033653,-262570199958658⟩
    (Real.cos (1000*Real.log (319:ℝ))) ∧
    Contains FixedConstants.scale ⟨-101415298087801,-101412420435153⟩
      (Real.sin (1000*Real.log (319:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1622757030017451,1622757032775923⟩ cert319 = true := by decide
  have h := FixedTrigCertificate.sound cert319 FixedIntegerLogs.log319 hc
  exact h

def cert320 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1623638013779808,1623638022111480⟩ 3672

theorem trig320 : Contains FixedConstants.scale ⟨263737734709347,263740764577628⟩
    (Real.cos (1000*Real.log (320:ℝ))) ∧
    Contains FixedConstants.scale ⟨98330709251595,98339275212206⟩
      (Real.sin (1000*Real.log (320:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1623638013779808,1623638022111480⟩ cert320 = true := by decide
  have h := FixedTrigCertificate.sound cert320 FixedIntegerLogs.log320 hc
  exact h

def cert322 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1625391759851481,1625391763735853⟩ 3676

theorem trig322 : Contains FixedConstants.scale ⟨268546896678109,268548134815124⟩
    (Real.cos (1000*Real.log (322:ℝ))) ∧
    Contains FixedConstants.scale ⟨84321153544016,84325154418294⟩
      (Real.sin (1000*Real.log (322:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1625391759851481,1625391763735853⟩ cert322 = true := by decide
  have h := FixedTrigCertificate.sound cert322 FixedIntegerLogs.log322 hc
  exact h

def cert323 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1626264551765296,1626264554467472⟩ 3678

theorem trig323 : Contains FixedConstants.scale ⟨-271764941807426,-271764173659406⟩
    (Real.cos (1000*Real.log (323:ℝ))) ∧
    Contains FixedConstants.scale ⟨-73296603987239,-73293814151902⟩
      (Real.sin (1000*Real.log (323:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1626264551765296,1626264554467472⟩ cert323 = true := by decide
  have h := FixedTrigCertificate.sound cert323 FixedIntegerLogs.log323 hc
  exact h

def cert325 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1628002056575722,1628002060403802⟩ 3682

theorem trig325 : Contains FixedConstants.scale ⟨-278182601876795,-278181959474573⟩
    (Real.cos (1000*Real.log (325:ℝ))) ∧
    Contains FixedConstants.scale ⟨-42929577477576,-42925678127030⟩
      (Real.sin (1000*Real.log (325:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1628002056575722,1628002060403802⟩ cert325 = true := by decide
  have h := FixedTrigCertificate.sound cert325 FixedIntegerLogs.log325 hc
  exact h

def cert326 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1628866804291036,1628866806993210⟩ 3684

theorem trig326 : Contains FixedConstants.scale ⟨280489131508038,280489414011491⟩
    (Real.cos (1000*Real.log (326:ℝ))) ∧
    Contains FixedConstants.scale ⟨23534344778054,23537106406113⟩
      (Real.sin (1000*Real.log (326:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1628866804291036,1628866806993210⟩ cert326 = true := by decide
  have h := FixedTrigCertificate.sound cert326 FixedIntegerLogs.log326 hc
  exact h

def cert328 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1630588368022406,1630588372976378⟩ 3688

theorem trig328 : Contains FixedConstants.scale ⟨280500036056841,280500504744720⟩
    (Real.cos (1000*Real.log (328:ℝ))) ∧
    Contains FixedConstants.scale ⟨-23406798484202,-23401782491782⟩
      (Real.sin (1000*Real.log (328:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1630588368022406,1630588372976378⟩ cert328 = true := by decide
  have h := FixedTrigCertificate.sound cert328 FixedIntegerLogs.log328 hc
  exact h

def cert329 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1631445219026587,1631445221785061⟩ 3690

theorem trig329 : Contains FixedConstants.scale ⟨-276892562065018,-276892007325410⟩
    (Real.cos (1000*Real.log (329:ℝ))) ∧
    Contains FixedConstants.scale ⟨50583416703409,50586246509817⟩
      (Real.sin (1000*Real.log (329:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1631445219026587,1631445221785061⟩ cert329 = true := by decide
  have h := FixedTrigCertificate.sound cert329 FixedIntegerLogs.log329 hc
  exact h

def cert331 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1633151133788506,1633151135364778⟩ 3694

theorem trig331 : Contains FixedConstants.scale ⟨-258897718839956,-258897026856662⟩
    (Real.cos (1000*Real.log (331:ℝ))) ∧
    Contains FixedConstants.scale ⟨110454188551568,110455864190144⟩
      (Real.sin (1000*Real.log (331:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1633151133788506,1633151135364778⟩ cert331 = true := by decide
  have h := FixedTrigCertificate.sound cert331 FixedIntegerLogs.log331 hc
  exact h

def cert332 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1634000228258844,1634000232086916⟩ 3696

theorem trig332 : Contains FixedConstants.scale ⟨243105504744738,243107583676057⟩
    (Real.cos (1000*Real.log (332:ℝ))) ∧
    Contains FixedConstants.scale ⟨-141872997555929,-141868932646965⟩
      (Real.sin (1000*Real.log (332:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1634000228258844,1634000232086916⟩ cert332 = true := by decide
  have h := FixedTrigCertificate.sound cert332 FixedIntegerLogs.log332 hc
  exact h

def cert334 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1635690774304224,1635690777006396⟩ 3699

theorem trig334 : Contains FixedConstants.scale ⟨195007495431867,195010525562194⟩
    (Real.cos (1000*Real.log (334:ℝ))) ∧
    Contains FixedConstants.scale ⟨-202978033955296,-202975907498587⟩
      (Real.sin (1000*Real.log (334:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1635690774304224,1635690777006396⟩ cert334 = true := by decide
  have h := FixedTrigCertificate.sound cert334 FixedIntegerLogs.log334 hc
  exact h

def cert335 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1636532254682090,1636532257384266⟩ 3701

theorem trig335 : Contains FixedConstants.scale ⟨-162015848208802,-162012917108194⟩
    (Real.cos (1000*Real.log (335:ℝ))) ∧
    Contains FixedConstants.scale ⟨230171909727059,230173623990341⟩
      (Real.sin (1000*Real.log (335:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1636532254682090,1636532257384266⟩ cert335 = true := by decide
  have h := FixedTrigCertificate.sound cert335 FixedIntegerLogs.log335 hc
  exact h

end F8Direct.FixedTrigs
