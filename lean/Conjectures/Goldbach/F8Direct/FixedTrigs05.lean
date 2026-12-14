import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs05

namespace F8Direct.FixedTrigs
open FixedPoint

def cert241 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1543833088323842,1543833089900116⟩ 3492

theorem trig241 : Contains FixedConstants.scale ⟨256568733960389,256569458403506⟩
    (Real.cos (1000*Real.log (241:ℝ))) ∧
    Contains FixedConstants.scale ⟨-115761202074741,-115759521884567⟩
      (Real.sin (1000*Real.log (241:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1543833088323842,1543833089900116⟩ cert241 = true := by decide
  have h := FixedTrigCertificate.sound cert241 FixedIntegerLogs.log241 hc
  exact h

def cert242 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1544998616715295,1544998620599667⟩ 3494

theorem trig242 : Contains FixedConstants.scale ⟨-236157594461361,-236155302571160⟩
    (Real.cos (1000*Real.log (242:ℝ))) ∧
    Contains FixedConstants.scale ⟨-153163087651457,-153158929093719⟩
      (Real.sin (1000*Real.log (242:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1544998616715295,1544998620599667⟩ cert242 = true := by decide
  have h := FixedTrigCertificate.sound cert242 FixedIntegerLogs.log242 hc
  exact h

def cert244 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1547315296269946,1547315300098018⟩ 3500

theorem trig244 : Contains FixedConstants.scale ⟨229261947837308,229264374363701⟩
    (Real.cos (1000*Real.log (244:ℝ))) ∧
    Contains FixedConstants.scale ⟨-163301074022705,-163296940533035⟩
      (Real.sin (1000*Real.log (244:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1547315296269946,1547315300098018⟩ cert244 = true := by decide
  have h := FixedTrigCertificate.sound cert244 FixedIntegerLogs.log244 hc
  exact h

def cert245 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1548466524773344,1548466528601424⟩ 3502

theorem trig245 : Contains FixedConstants.scale ⟨-266335836714540,-266334519124502⟩
    (Real.cos (1000*Real.log (245:ℝ))) ∧
    Contains FixedConstants.scale ⟨-91071925474599,-91067971462560⟩
      (Real.sin (1000*Real.log (245:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1548466524773344,1548466528601424⟩ cert245 = true := by decide
  have h := FixedTrigCertificate.sound cert245 FixedIntegerLogs.log245 hc
  exact h

def cert247 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1550754952386258,1550754955088434⟩ 3507

theorem trig247 : Contains FixedConstants.scale ⟨160233998868335,160236925578226⟩
    (Real.cos (1000*Real.log (247:ℝ))) ∧
    Contains FixedConstants.scale ⟨-231415538119102,-231413844723641⟩
      (Real.sin (1000*Real.log (247:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1550754952386258,1550754955088434⟩ cert247 = true := by decide
  have h := FixedTrigCertificate.sound cert247 FixedIntegerLogs.log247 hc
  exact h

def cert248 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1551892225440682,1551892230394654⟩ 3510

theorem trig248 : Contains FixedConstants.scale ⟨-280855621186993,-280855236141807⟩
    (Real.cos (1000*Real.log (248:ℝ))) ∧
    Contains FixedConstants.scale ⟨18662720018323,18667733923902⟩
      (Real.sin (1000*Real.log (248:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1551892225440682,1551892230394654⟩ cert248 = true := by decide
  have h := FixedTrigCertificate.sound cert248 FixedIntegerLogs.log248 hc
  exact h

def cert250 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1554153080810825,1554153085708509⟩ 3515

theorem trig250 : Contains FixedConstants.scale ⟨31409062291538,31414026486893⟩
    (Real.cos (1000*Real.log (250:ℝ))) ∧
    Contains FixedConstants.scale ⟨-279717082667902,-279716478668570⟩
      (Real.sin (1000*Real.log (250:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1554153080810825,1554153085708509⟩ cert250 = true := by decide
  have h := FixedTrigCertificate.sound cert250 FixedIntegerLogs.log250 hc
  exact h

def cert251 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1555276736564828,1555276738141100⟩ 3518

theorem trig251 : Contains FixedConstants.scale ⟨-230946324369478,-230945308485731⟩
    (Real.cos (1000*Real.log (251:ℝ))) ∧
    Contains FixedConstants.scale ⟨160909645463145,160911377136635⟩
      (Real.sin (1000*Real.log (251:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1555276736564828,1555276738141100⟩ cert251 = true := by decide
  have h := FixedTrigCertificate.sound cert251 FixedIntegerLogs.log251 hc
  exact h

def cert253 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1557510676101849,1557510678860321⟩ 3523

theorem trig253 : Contains FixedConstants.scale ⟨-141316714183913,-141313770457918⟩
    (Real.cos (1000*Real.log (253:ℝ))) ∧
    Contains FixedConstants.scale ⟨-243430753664188,-243429246184832⟩
      (Real.sin (1000*Real.log (253:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1557510676101849,1557510678860321⟩ cert253 = true := by decide
  have h := FixedTrigCertificate.sound cert253 FixedIntegerLogs.log253 hc
  exact h

def cert254 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1558621032492094,1558621035194266⟩ 3525

theorem trig254 : Contains FixedConstants.scale ⟨-77034930011848,-77032136800336⟩
    (Real.cos (1000*Real.log (254:ℝ))) ∧
    Contains FixedConstants.scale ⟨270728238648094,270729044038611⟩
      (Real.sin (1000*Real.log (254:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1558621032492094,1558621035194266⟩ cert254 = true := by decide
  have h := FixedTrigCertificate.sound cert254 FixedIntegerLogs.log254 hc
  exact h

def cert256 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1560828687307576,1560828696765144⟩ 3530

theorem trig256 : Contains FixedConstants.scale ⟨-271546395752757,-271543819823058⟩
    (Real.cos (1000*Real.log (256:ℝ))) ∧
    Contains FixedConstants.scale ⟨-74108908296114,-74099282158884⟩
      (Real.sin (1000*Real.log (256:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1560828687307576,1560828696765144⟩ cert256 = true := by decide
  have h := FixedTrigCertificate.sound cert256 FixedIntegerLogs.log256 hc
  exact h

def cert257 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1561926060968424,1561926062544696⟩ 3533

theorem trig257 : Contains FixedConstants.scale ⟨146483139041562,146484851500625⟩
    (Real.cos (1000*Real.log (257:ℝ))) ∧
    Contains FixedConstants.scale ⟨240354697865497,240355617129618⟩
      (Real.sin (1000*Real.log (257:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1561926060968424,1561926062544696⟩ cert257 = true := by decide
  have h := FixedTrigCertificate.sound cert257 FixedIntegerLogs.log257 hc
  exact h

def cert259 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1564108047895928,1564108050598106⟩ 3538

theorem trig259 : Contains FixedConstants.scale ⟨-224190525717347,-224188713915607⟩
    (Real.cos (1000*Real.log (259:ℝ))) ∧
    Contains FixedConstants.scale ⟨170195989586457,170198941998794⟩
      (Real.sin (1000*Real.log (259:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1564108047895928,1564108050598106⟩ cert259 = true := by decide
  have h := FixedTrigCertificate.sound cert259 FixedIntegerLogs.log259 hc
  exact h

def cert260 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1565192730103490,1565192735057466⟩ 3540

theorem trig260 : Contains FixedConstants.scale ⟨280922855652700,280923222235868⟩
    (Real.cos (1000*Real.log (260:ℝ))) ∧
    Contains FixedConstants.scale ⟨17615912538713,17620926051221⟩
      (Real.sin (1000*Real.log (260:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1565192730103490,1565192735057466⟩ cert260 = true := by decide
  have h := FixedTrigCertificate.sound cert260 FixedIntegerLogs.log260 hc
  exact h

def cert262 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1567349638156998,1567349640859170⟩ 3545

theorem trig262 : Contains FixedConstants.scale ⟨36061643446049,36064409354528⟩
    (Real.cos (1000*Real.log (262:ℝ))) ∧
    Contains FixedConstants.scale ⟨279154989230747,279155392687093⟩
      (Real.sin (1000*Real.log (262:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1567349638156998,1567349640859170⟩ cert262 = true := by decide
  have h := FixedTrigCertificate.sound cert262 FixedIntegerLogs.log262 hc
  exact h

def cert263 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1568421925642308,1568421927218580⟩ 3547

theorem trig263 : Contains FixedConstants.scale ⟨144585417399423,144587127542467⟩
    (Real.cos (1000*Real.log (263:ℝ))) ∧
    Contains FixedConstants.scale ⟨-241501949078773,-241501042245474⟩
      (Real.sin (1000*Real.log (263:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1568421925642308,1568421927218580⟩ cert263 = true := by decide
  have h := FixedTrigCertificate.sound cert263 FixedIntegerLogs.log263 hc
  exact h

def cert265 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1570554321465142,1570554324167318⟩ 3552

theorem trig265 : Contains FixedConstants.scale ⟨271921864520595,271922626831347⟩
    (Real.cos (1000*Real.log (265:ℝ))) ∧
    Contains FixedConstants.scale ⟨72706616033636,72709405354947⟩
      (Real.sin (1000*Real.log (265:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1570554321465142,1570554324167318⟩ cert265 = true := by decide
  have h := FixedTrigCertificate.sound cert265 FixedIntegerLogs.log265 hc
  exact h

def cert266 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1571614491559344,1571614495387420⟩ 3555

theorem trig266 : Contains FixedConstants.scale ⟨-178003704273941,-177999513762921⟩
    (Real.cos (1000*Real.log (266:ℝ))) ∧
    Contains FixedConstants.scale ⟨-218046267071062,-218043588348283⟩
      (Real.sin (1000*Real.log (266:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1571614491559344,1571614495387420⟩ cert266 = true := by decide
  have h := FixedTrigCertificate.sound cert266 FixedIntegerLogs.log266 hc
  exact h

def cert268 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1573722928209858,1573722932037930⟩ 3559

theorem trig268 : Contains FixedConstants.scale ⟨140553729941038,140557791126526⟩
    (Real.cos (1000*Real.log (268:ℝ))) ∧
    Contains FixedConstants.scale ⟨-243870339918435,-243868281686423⟩
      (Real.sin (1000*Real.log (268:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1573722928209858,1573722932037930⟩ cert268 = true := by decide
  have h := FixedTrigCertificate.sound cert268 FixedIntegerLogs.log268 hc
  exact h

def cert269 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1574771254483154,1574771256059426⟩ 3562

theorem trig269 : Contains FixedConstants.scale ⟨-251571572979833,-251570783407099⟩
    (Real.cos (1000*Real.log (269:ℝ))) ∧
    Contains FixedConstants.scale ⟨126253282979140,126254973004261⟩
      (Real.sin (1000*Real.log (269:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1574771254483154,1574771256059426⟩ cert269 = true := by decide
  have h := FixedTrigCertificate.sound cert269 FixedIntegerLogs.log269 hc
  exact h

def cert271 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1576856263844326,1576856265420598⟩ 3566

theorem trig271 : Contains FixedConstants.scale ⟨-222515459965135,-222514364172640⟩
    (Real.cos (1000*Real.log (271:ℝ))) ∧
    Contains FixedConstants.scale ⟨-172382071309571,-172380322103472⟩
      (Real.sin (1000*Real.log (271:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1576856263844326,1576856265420598⟩ cert271 = true := by decide
  have h := FixedTrigCertificate.sound cert271 FixedIntegerLogs.log271 hc
  exact h

def cert272 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1577893003010296,1577893009090168⟩ 3569

theorem trig272 : Contains FixedConstants.scale ⟨101788869402564,101795145264741⟩
    (Real.cos (1000*Real.log (272:ℝ))) ∧
    Contains FixedConstants.scale ⟨262423216526761,262425522638446⟩
      (Real.sin (1000*Real.log (272:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1577893003010296,1577893009090168⟩ cert272 = true := by decide
  have h := FixedTrigCertificate.sound cert272 FixedIntegerLogs.log272 hc
  exact h

def cert274 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1579955101663444,1579955104365616⟩ 3573

theorem trig274 : Contains FixedConstants.scale ⟨-175417332342224,-175414365329009⟩
    (Real.cos (1000*Real.log (274:ℝ))) ∧
    Contains FixedConstants.scale ⟨220129576225397,220131451660962⟩
      (Real.sin (1000*Real.log (274:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1579955101663444,1579955104365616⟩ cert274 = true := by decide
  have h := FixedTrigCertificate.sound cert274 FixedIntegerLogs.log274 hc
  exact h

def cert275 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1580980511999176,1580980515827256⟩ 3576

theorem trig275 : Contains FixedConstants.scale ⟨259629610948746,259631185438650⟩
    (Real.cos (1000*Real.log (275:ℝ))) ∧
    Contains FixedConstants.scale ⟨-108722822627991,-108718837121845⟩
      (Real.sin (1000*Real.log (275:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1580980511999176,1580980515827256⟩ cert275 = true := by decide
  have h := FixedTrigCertificate.sound cert275 FixedIntegerLogs.log275 hc
  exact h

def cert277 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1583020195781286,1583020197357558⟩ 3580

theorem trig277 : Contains FixedConstants.scale ⟨237480149918344,237481099674542⟩
    (Real.cos (1000*Real.log (277:ℝ))) ∧
    Contains FixedConstants.scale ⟨151098828113409,151100546403676⟩
      (Real.sin (1000*Real.log (277:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1583020195781286,1583020197357558⟩ cert277 = true := by decide
  have h := FixedTrigCertificate.sound cert277 FixedIntegerLogs.log277 hc
  exact h

def cert278 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1584034520556402,1584034523258574⟩ 3583

theorem trig278 : Contains FixedConstants.scale ⟨-145230616776797,-145227723987916⟩
    (Real.cos (1000*Real.log (278:ℝ))) ∧
    Contains FixedConstants.scale ⟨-241116190953713,-241114669390631⟩
      (Real.sin (1000*Real.log (278:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1584034520556402,1584034523258574⟩ cert278 = true := by decide
  have h := FixedTrigCertificate.sound cert278 FixedIntegerLogs.log278 hc
  exact h

def cert280 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1586052269276576,1586052275356452⟩ 3587

theorem trig280 : Contains FixedConstants.scale ⟨94708236580405,94714492797588⟩
    (Real.cos (1000*Real.log (280:ℝ))) ∧
    Contains FixedConstants.scale ⟨-265063177182220,-265061034320828⟩
      (Real.sin (1000*Real.log (280:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1586052269276576,1586052275356452⟩ cert280 = true := by decide
  have h := FixedTrigCertificate.sound cert280 FixedIntegerLogs.log280 hc
  exact h

def cert281 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1587055748444018,1587055750020290⟩ 3589

theorem trig281 : Contains FixedConstants.scale ⟨-195267997009844,-195266205428513⟩
    (Real.cos (1000*Real.log (281:ℝ))) ∧
    Contains FixedConstants.scale ⟨202728062693473,202729328602275⟩
      (Real.sin (1000*Real.log (281:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1587055748444018,1587055750020290⟩ cert281 = true := by decide
  have h := FixedTrigCertificate.sound cert281 FixedIntegerLogs.log281 hc
  exact h

def cert283 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1589052033242260,1589052034818532⟩ 3594

theorem trig283 : Contains FixedConstants.scale ⟨-281471630825043,-281471566807684⟩
    (Real.cos (1000*Real.log (283:ℝ))) ∧
    Contains FixedConstants.scale ⟨-1379791778074,-1378159202974⟩
      (Real.sin (1000*Real.log (283:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1589052033242260,1589052034818532⟩ cert283 = true := by decide
  have h := FixedTrigCertificate.sound cert283 FixedIntegerLogs.log283 hc
  exact h

def cert284 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1590044890206506,1590044894034578⟩ 3596

theorem trig284 : Contains FixedConstants.scale ⟨260268689109841,260270240927081⟩
    (Real.cos (1000*Real.log (284:ℝ))) ∧
    Contains FixedConstants.scale ⟨107179947973377,107183930451701⟩
      (Real.sin (1000*Real.log (284:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1590044890206506,1590044894034578⟩ cert284 = true := by decide
  have h := FixedTrigCertificate.sound cert284 FixedIntegerLogs.log284 hc
  exact h

def cert286 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1592020161291841,1592020165176213⟩ 3601

theorem trig286 : Contains FixedConstants.scale ⟨121354631765364,121358702358200⟩
    (Real.cos (1000*Real.log (286:ℝ))) ∧
    Contains FixedConstants.scale ⟨253969029190470,253970817181375⟩
      (Real.sin (1000*Real.log (286:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1592020161291841,1592020165176213⟩ cert286 = true := by decide
  have h := FixedTrigCertificate.sound cert286 FixedIntegerLogs.log286 hc
  exact h

def cert287 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1593002623519174,1593002626221350⟩ 3603

theorem trig287 : Contains FixedConstants.scale ⟨-27247566886947,-27244804179087⟩
    (Real.cos (1000*Real.log (287:ℝ))) ∧
    Contains FixedConstants.scale ⟨-280153345599941,-280153027329551⟩
      (Real.sin (1000*Real.log (287:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1593002623519174,1593002626221350⟩ cert287 = true := by decide
  have h := FixedTrigCertificate.sound cert287 FixedIntegerLogs.log287 hc
  exact h

end F8Direct.FixedTrigs
