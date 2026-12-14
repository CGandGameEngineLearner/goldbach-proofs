import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs02

namespace F8Direct.FixedTrigs
open FixedPoint

def cert97 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1287666665368161,1287666666888137⟩ 2912

theorem trig97 : Contains FixedConstants.scale ⟨239658095331121,239658990983997⟩
    (Real.cos (1000*Real.log (97:ℝ))) ∧
    Contains FixedConstants.scale ⟨147620124111946,147621778781100⟩
      (Real.sin (1000*Real.log (97:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1287666665368161,1287666666888137⟩ cert97 = true := by decide
  have h := FixedTrigCertificate.sound cert97 FixedIntegerLogs.log97 hc
  exact h

def cert98 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1290553612387665,1290553616159445⟩ 2919

theorem trig98 : Contains FixedConstants.scale ⟨-52331306409257,-52327456311936⟩
    (Real.cos (1000*Real.log (98:ℝ))) ∧
    Contains FixedConstants.scale ⟨-276568271854103,-276567510236371⟩
      (Real.sin (1000*Real.log (98:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1290553612387665,1290553616159445⟩ cert98 = true := by decide
  have h := FixedTrigCertificate.sound cert98 FixedIntegerLogs.log98 hc
  exact h

def cert100 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1296240168425146,1296240173266530⟩ 2932

theorem trig100 : Contains FixedConstants.scale ⟨258742763561687,258744779041068⟩
    (Real.cos (1000*Real.log (100:ℝ))) ∧
    Contains FixedConstants.scale ⟨-110816879703627,-110811848818377⟩
      (Real.sin (1000*Real.log (100:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1296240168425146,1296240173266530⟩ cert100 = true := by decide
  have h := FixedTrigCertificate.sound cert100 FixedIntegerLogs.log100 hc
  exact h

def cert101 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1299040939230455,1299040940750431⟩ 2938

theorem trig101 : Contains FixedConstants.scale ⟨-279420172687222,-279419932613612⟩
    (Real.cos (1000*Real.log (101:ℝ))) ∧
    Contains FixedConstants.scale ⟨-33950704429984,-33949124451407⟩
      (Real.sin (1000*Real.log (101:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1299040939230455,1299040940750431⟩ cert101 = true := by decide
  have h := FixedTrigCertificate.sound cert101 FixedIntegerLogs.log101 hc
  exact h

def cert103 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1304560233257805,1304560234777783⟩ 2951

theorem trig103 : Contains FixedConstants.scale ⟨-179381096269839,-179379396124506⟩
    (Real.cos (1000*Real.log (103:ℝ))) ∧
    Contains FixedConstants.scale ⟨-216912726306508,-216911619082986⟩
      (Real.sin (1000*Real.log (103:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1304560233257805,1304560234777783⟩ cert103 = true := by decide
  have h := FixedTrigCertificate.sound cert103 FixedIntegerLogs.log103 hc
  exact h

def cert104 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1307279817717811,1307279822615487⟩ 2957

theorem trig104 : Contains FixedConstants.scale ⟨123401506669685,123406630511281⟩
    (Real.cos (1000*Real.log (104:ℝ))) ∧
    Contains FixedConstants.scale ⟨252980279381951,252982558696947⟩
      (Real.sin (1000*Real.log (104:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1307279817717811,1307279822615487⟩ cert104 = true := by decide
  have h := FixedTrigCertificate.sound cert104 FixedIntegerLogs.log104 hc
  exact h

def cert106 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1312641409079463,1312641411725339⟩ 2969

theorem trig106 : Contains FixedConstants.scale ⟨71053921093563,71056652079442⟩
    (Real.cos (1000*Real.log (106:ℝ))) ∧
    Contains FixedConstants.scale ⟨272358421059282,272359152590585⟩
      (Real.sin (1000*Real.log (106:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1312641409079463,1312641411725339⟩ cert106 = true := by decide
  have h := FixedTrigCertificate.sound cert106 FixedIntegerLogs.log106 hc
  exact h

def cert107 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1315284386588703,1315284388108679⟩ 2975

theorem trig107 : Contains FixedConstants.scale ⟨-80553323764867,-80551726062351⟩
    (Real.cos (1000*Real.log (107:ℝ))) ∧
    Contains FixedConstants.scale ⟨-269702776051406,-269702278592839⟩
      (Real.sin (1000*Real.log (107:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1315284386588703,1315284388108679⟩ cert107 = true := by decide
  have h := FixedTrigCertificate.sound cert107 FixedIntegerLogs.log107 hc
  exact h

def cert109 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1320497035127689,1320497036647665⟩ 2987

theorem trig109 : Contains FixedConstants.scale ⟨-163718531454372,-163716855669521⟩
    (Real.cos (1000*Real.log (109:ℝ))) ∧
    Contains FixedConstants.scale ⟨-228964863358760,-228963863154791⟩
      (Real.sin (1000*Real.log (109:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1320497035127689,1320497036647665⟩ cert109 = true := by decide
  have h := FixedTrigCertificate.sound cert109 FixedIntegerLogs.log109 hc
  exact h

def cert110 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1323067599613497,1323067603385277⟩ 2992

theorem trig110 : Contains FixedConstants.scale ⟨222748470254083,222751008751132⟩
    (Real.cos (1000*Real.log (110:ℝ))) ∧
    Contains FixedConstants.scale ⟨172075594039358,172079700032666⟩
      (Real.sin (1000*Real.log (110:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1323067599613497,1323067603385277⟩ cert110 = true := by decide
  have h := FixedTrigCertificate.sound cert110 FixedIntegerLogs.log110 hc
  exact h

def cert112 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1328139356890897,1328139362914473⟩ 3004

theorem trig112 : Contains FixedConstants.scale ⟨277258512198165,277259612348101⟩
    (Real.cos (1000*Real.log (112:ℝ))) ∧
    Contains FixedConstants.scale ⟨-48537320174607,-48531210107843⟩
      (Real.sin (1000*Real.log (112:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1328139356890897,1328139362914473⟩ cert112 = true := by decide
  have h := FixedTrigCertificate.sound cert112 FixedIntegerLogs.log112 hc
  exact h

def cert113 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1330641375409949,1330641376929925⟩ 3010

theorem trig113 : Contains FixedConstants.scale ⟨-213620928221563,-213619793315491⟩
    (Real.cos (1000*Real.log (113:ℝ))) ∧
    Contains FixedConstants.scale ⟨183287185163339,183288892066245⟩
      (Real.sin (1000*Real.log (113:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1330641375409949,1330641376929925⟩ cert113 = true := by decide
  have h := FixedTrigCertificate.sound cert113 FixedIntegerLogs.log113 hc
  exact h

def cert115 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1335579659000051,1335579661645931⟩ 3021

theorem trig115 : Contains FixedConstants.scale ⟨120799537314360,120802327115177⟩
    (Real.cos (1000*Real.log (115:ℝ))) ∧
    Contains FixedConstants.scale ⟨254234113712227,254235343780038⟩
      (Real.sin (1000*Real.log (115:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1335579659000051,1335579661645931⟩ cert115 = true := by decide
  have h := FixedTrigCertificate.sound cert115 FixedIntegerLogs.log115 hc
  exact h

def cert116 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1338016686443421,1338016690215197⟩ 3026

theorem trig116 : Contains FixedConstants.scale ⟨-263382017044345,-263380600936335⟩
    (Real.cos (1000*Real.log (116:ℝ))) ∧
    Contains FixedConstants.scale ⟨-99291675602574,-99287765297842⟩
      (Real.sin (1000*Real.log (116:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1338016686443421,1338016690215197⟩ cert116 = true := by decide
  have h := FixedTrigCertificate.sound cert116 FixedIntegerLogs.log116 hc
  exact h

def cert118 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1342828342238063,1342828344883939⟩ 3037

theorem trig118 : Contains FixedConstants.scale ⟨-49335468076546,-49332752195037⟩
    (Real.cos (1000*Real.log (118:ℝ))) ∧
    Contains FixedConstants.scale ⟨277117598341153,277118120788031⟩
      (Real.sin (1000*Real.log (118:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1342828342238063,1342828344883939⟩ cert118 = true := by decide
  have h := FixedTrigCertificate.sound cert118 FixedIntegerLogs.log118 hc
  exact h

def cert119 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1345203672593617,1345203675239497⟩ 3042

theorem trig119 : Contains FixedConstants.scale ⟨-203817220435989,-203815148571270⟩
    (Real.cos (1000*Real.log (119:ℝ))) ∧
    Contains FixedConstants.scale ⟨-194133210085335,-194130244982663⟩
      (Real.sin (1000*Real.log (119:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1345203672593617,1345203675239497⟩ cert119 = true := by decide
  have h := FixedTrigCertificate.sound cert119 FixedIntegerLogs.log119 hc
  exact h

def cert121 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1349895030801848,1349895033504024⟩ 3053

theorem trig121 : Contains FixedConstants.scale ⟨-41886340940275,-41883572409662⟩
    (Real.cos (1000*Real.log (121:ℝ))) ∧
    Contains FixedConstants.scale ⟨278340950831485,278341410724195⟩
      (Real.sin (1000*Real.log (121:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1349895030801848,1349895033504024⟩ cert121 = true := by decide
  have h := FixedTrigCertificate.sound cert121 FixedIntegerLogs.log121 hc
  exact h

def cert122 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1352211710356499,1352211713002375⟩ 3058

theorem trig122 : Contains FixedConstants.scale ⟨-243443887026303,-243442439028574⟩
    (Real.cos (1000*Real.log (122:ℝ))) ∧
    Contains FixedConstants.scale ⟨-141293978004184,-141291152182654⟩
      (Real.sin (1000*Real.log (122:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1352211710356499,1352211713002375⟩ cert122 = true := by decide
  have h := FixedTrigCertificate.sound cert122 FixedIntegerLogs.log122 hc
  exact h

def cert124 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1356788639527235,1356788643299011⟩ 3069

theorem trig124 : Contains FixedConstants.scale ⟨133053500580477,133057482903042⟩
    (Real.cos (1000*Real.log (124:ℝ))) ∧
    Contains FixedConstants.scale ⟨248040166086523,248042079762131⟩
      (Real.sin (1000*Real.log (124:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1356788639527235,1356788643299011⟩ cert124 = true := by decide
  have h := FixedTrigCertificate.sound cert124 FixedIntegerLogs.log124 hc
  exact h

def cert125 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1359049494897378,1359049498612866⟩ 3074

theorem trig125 : Contains FixedConstants.scale ⟨-267698177640035,-267696954013349⟩
    (Real.cos (1000*Real.log (125:ℝ))) ∧
    Contains FixedConstants.scale ⟨86981850627680,86985683836600⟩
      (Real.sin (1000*Real.log (125:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1359049494897378,1359049498612866⟩ cert125 = true := by decide
  have h := FixedTrigCertificate.sound cert125 FixedIntegerLogs.log125 hc
  exact h

def cert127 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1363517446578647,1363517448098623⟩ 3084

theorem trig127 : Contains FixedConstants.scale ⟨278365059759800,278365342205560⟩
    (Real.cos (1000*Real.log (127:ℝ))) ∧
    Contains FixedConstants.scale ⟨-41725812160467,-41724230273737⟩
      (Real.sin (1000*Real.log (127:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1363517446578647,1363517448098623⟩ cert127 = true := by decide
  have h := FixedTrigCertificate.sound cert127 FixedIntegerLogs.log127 hc
  exact h

def cert128 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1365725101394129,1365725109669501⟩ 3089

theorem trig128 : Contains FixedConstants.scale ⟨44725849801318,44734216641966⟩
    (Real.cos (1000*Real.log (128:ℝ))) ∧
    Contains FixedConstants.scale ⟨277897470249500,277898847210144⟩
      (Real.sin (1000*Real.log (128:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1365725101394129,1365725109669501⟩ cert128 = true := by decide
  have h := FixedTrigCertificate.sound cert128 FixedIntegerLogs.log128 hc
  exact h

def cert130 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1370089144190043,1370089147961823⟩ 3099

theorem trig130 : Contains FixedConstants.scale ⟨-100044562805633,-100040651178169⟩
    (Real.cos (1000*Real.log (130:ℝ))) ∧
    Contains FixedConstants.scale ⟨-263096968267225,-263095541367562⟩
      (Real.sin (1000*Real.log (130:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1370089144190043,1370089147961823⟩ cert130 = true := by decide
  have h := FixedTrigCertificate.sound cert130 FixedIntegerLogs.log130 hc
  exact h

def cert131 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1372246052243551,1372246053763527⟩ 3104

theorem trig131 : Contains FixedConstants.scale ⟨239303065409605,239303964715720⟩
    (Real.cos (1000*Real.log (131:ℝ))) ∧
    Contains FixedConstants.scale ⟨-148196611350803,-148194955987862⟩
      (Real.sin (1000*Real.log (131:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1372246052243551,1372246053763527⟩ cert131 = true := by decide
  have h := FixedTrigCertificate.sound cert131 FixedIntegerLogs.log131 hc
  exact h

def cert133 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1376510905645897,1376510908291777⟩ 3113

theorem trig133 : Contains FixedConstants.scale ⟨-125002764155848,-124999967608140⟩
    (Real.cos (1000*Real.log (133:ℝ))) ∧
    Contains FixedConstants.scale ⟨252195360314818,252196634297973⟩
      (Real.sin (1000*Real.log (133:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1376510905645897,1376510908291777⟩ cert133 = true := by decide
  have h := FixedTrigCertificate.sound cert133 FixedIntegerLogs.log133 hc
  exact h

def cert134 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1378619342296411,1378619344942287⟩ 3118

theorem trig134 : Contains FixedConstants.scale ⟨-280155976449404,-280155663893194⟩
    (Real.cos (1000*Real.log (134:ℝ))) ∧
    Contains FixedConstants.scale ⟨-27220444556109,-27217738245002⟩
      (Real.sin (1000*Real.log (134:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1378619342296411,1378619344942287⟩ cert134 = true := by decide
  have h := FixedTrigCertificate.sound cert134 FixedIntegerLogs.log134 hc
  exact h

def cert136 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1382789417096849,1382789421994525⟩ 3127

theorem trig136 : Contains FixedConstants.scale ⟨196903949379974,196909408260091⟩
    (Real.cos (1000*Real.log (136:ℝ))) ∧
    Contains FixedConstants.scale ⟨-201138510123003,-201134655447364⟩
      (Real.sin (1000*Real.log (136:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1382789417096849,1382789421994525⟩ cert136 = true := by decide
  have h := FixedTrigCertificate.sound cert136 FixedIntegerLogs.log136 hc
  exact h

def cert137 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1384851515749997,1384851517269973⟩ 3132

theorem trig137 : Contains FixedConstants.scale ⟨272943747457796,272944178933167⟩
    (Real.cos (1000*Real.log (137:ℝ))) ∧
    Contains FixedConstants.scale ⟨68772421794587,68774013548389⟩
      (Real.sin (1000*Real.log (137:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1384851515749997,1384851517269973⟩ cert137 = true := by decide
  have h := FixedTrigCertificate.sound cert137 FixedIntegerLogs.log137 hc
  exact h

def cert139 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1388930934642955,1388930936162931⟩ 3141

theorem trig139 : Contains FixedConstants.scale ⟨-159553417340118,-159551747369699⟩
    (Real.cos (1000*Real.log (139:ℝ))) ∧
    Contains FixedConstants.scale ⟨231885555098083,231886527774643⟩
      (Real.sin (1000*Real.log (139:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1388930934642955,1388930936162931⟩ cert139 = true := by decide
  have h := FixedTrigCertificate.sound cert139 FixedIntegerLogs.log139 hc
  exact h

def cert140 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1390948683363129,1390948688260809⟩ 3146

theorem trig140 : Contains FixedConstants.scale ⟨-280510384443977,-280509922515578⟩
    (Real.cos (1000*Real.log (140:ℝ))) ∧
    Contains FixedConstants.scale ⟨23283058707114,23288018284799⟩
      (Real.sin (1000*Real.log (140:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1390948683363129,1390948688260809⟩ cert140 = true := by decide
  have h := FixedTrigCertificate.sound cert140 FixedIntegerLogs.log140 hc
  exact h

def cert142 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1394941304293059,1394941306938935⟩ 3155

theorem trig142 : Contains FixedConstants.scale ⟨-9950390676194,-9947687952419⟩
    (Real.cos (1000*Real.log (142:ℝ))) ∧
    Contains FixedConstants.scale ⟨-281299166863230,-281299017027326⟩
      (Real.sin (1000*Real.log (142:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1394941304293059,1394941306938935⟩ cert142 = true := by decide
  have h := FixedTrigCertificate.sound cert142 FixedIntegerLogs.log142 hc
  exact h

def cert143 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1396916575378394,1396916578080570⟩ 3159

theorem trig143 : Contains FixedConstants.scale ⟨181121605935240,181124589916773⟩
    (Real.cos (1000*Real.log (143:ℝ))) ∧
    Contains FixedConstants.scale ⟨-215459987635170,-215458041173457⟩
      (Real.sin (1000*Real.log (143:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1396916575378394,1396916578080570⟩ cert143 = true := by decide
  have h := FixedTrigCertificate.sound cert143 FixedIntegerLogs.log143 hc
  exact h

end F8Direct.FixedTrigs
