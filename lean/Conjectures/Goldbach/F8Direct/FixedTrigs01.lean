import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs01

namespace F8Direct.FixedTrigs
open FixedPoint

def cert49 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1095450026474218,1095450029063802⟩ 2478

theorem trig49 : Contains FixedConstants.scale ⟨-230226496957319,-230224852624716⟩
    (Real.cos (1000*Real.log (49:ℝ))) ∧
    Contains FixedConstants.scale ⟨161937785048031,161940596183614⟩
      (Real.sin (1000*Real.log (49:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1095450026474218,1095450029063802⟩ cert49 = true := by decide
  have h := FixedTrigCertificate.sound cert49 FixedIntegerLogs.log49 hc
  exact h

def cert50 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1101136582511699,1101136586170887⟩ 2490

theorem trig50 : Contains FixedConstants.scale ⟨-207833013749968,-207830246842034⟩
    (Real.cos (1000*Real.log (50:ℝ))) ∧
    Contains FixedConstants.scale ⟨-189828733666532,-189824674811693⟩
      (Real.sin (1000*Real.log (50:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1101136582511699,1101136586170887⟩ cert50 = true := by decide
  have h := FixedTrigCertificate.sound cert50 FixedIntegerLogs.log50 hc
  exact h

def cert52 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1112176231804364,1112176235519844⟩ 2515

theorem trig52 : Contains FixedConstants.scale ⟨179374851417077,179378925972909⟩
    (Real.cos (1000*Real.log (52:ℝ))) ∧
    Contains FixedConstants.scale ⟨-216916261784050,-216913636627036⟩
      (Real.sin (1000*Real.log (52:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1112176231804364,1112176235519844⟩ cert52 = true := by decide
  have h := FixedTrigCertificate.sound cert52 FixedIntegerLogs.log52 hc
  exact h

def cert53 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1117537823166016,1117537824629696⟩ 2528

theorem trig53 : Contains FixedConstants.scale ⟨218654086541110,218655140493036⟩
    (Real.cos (1000*Real.log (53:ℝ))) ∧
    Contains FixedConstants.scale ⟨-177252963926445,-177251328094842⟩
      (Real.sin (1000*Real.log (53:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1117537823166016,1117537824629696⟩ cert53 = true := by decide
  have h := FixedTrigCertificate.sound cert53 FixedIntegerLogs.log53 hc
  exact h

def cert55 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1127964013700050,1127964016289634⟩ 2551

theorem trig55 : Contains FixedConstants.scale ⟨64649682545724,64652351669722⟩
    (Real.cos (1000*Real.log (55:ℝ))) ∧
    Contains FixedConstants.scale ⟨-273949974145201,-273949317694471⟩
      (Real.sin (1000*Real.log (55:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1127964013700050,1127964016289634⟩ cert55 = true := by decide
  have h := FixedTrigCertificate.sound cert55 FixedIntegerLogs.log55 hc
  exact h

def cert56 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1133035770977450,1133035775818830⟩ 2563

theorem trig56 : Contains FixedConstants.scale ⟨-158771470410145,-158766277684484⟩
    (Real.cos (1000*Real.log (56:ℝ))) ∧
    Contains FixedConstants.scale ⟨-232424815910496,-232421857161004⟩
      (Real.sin (1000*Real.log (56:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1133035770977450,1133035775818830⟩ cert56 = true := by decide
  have h := FixedTrigCertificate.sound cert56 FixedIntegerLogs.log56 hc
  exact h

def cert58 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1142913100529974,1142913103119554⟩ 2585

theorem trig58 : Contains FixedConstants.scale ⟨18420486831483,18423134559503⟩
    (Real.cos (1000*Real.log (58:ℝ))) ∧
    Contains FixedConstants.scale ⟨280871386857214,280871612754857⟩
      (Real.sin (1000*Real.log (58:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1142913100529974,1142913103119554⟩ cert58 = true := by decide
  have h := FixedTrigCertificate.sound cert58 FixedIntegerLogs.log58 hc
  exact h

def cert59 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1147724756324616,1147724757788296⟩ 2596

theorem trig59 : Contains FixedConstants.scale ⟨272736888277511,272737310234010⟩
    (Real.cos (1000*Real.log (59:ℝ))) ∧
    Contains FixedConstants.scale ⟨-69589827133314,-69588291884649⟩
      (Real.sin (1000*Real.log (59:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1147724756324616,1147724757788296⟩ cert59 = true := by decide
  have h := FixedTrigCertificate.sound cert59 FixedIntegerLogs.log59 hc
  exact h

def cert61 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1157108124443052,1157108125906732⟩ 2617

theorem trig61 : Contains FixedConstants.scale ⟨-28066903737381,-28065381326393⟩
    (Real.cos (1000*Real.log (61:ℝ))) ∧
    Contains FixedConstants.scale ⟨280072129008304,280072331491349⟩
      (Real.sin (1000*Real.log (61:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1157108124443052,1157108125906732⟩ cert61 = true := by decide
  have h := FixedTrigCertificate.sound cert61 FixedIntegerLogs.log61 hc
  exact h

def cert62 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1161685053613788,1161685056203368⟩ 2627

theorem trig62 : Contains FixedConstants.scale ⟨170888433808248,170891267352804⟩
    (Real.cos (1000*Real.log (62:ℝ))) ∧
    Contains FixedConstants.scale ⟨-223663167851993,-223661421174320⟩
      (Real.sin (1000*Real.log (62:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1161685053613788,1161685056203368⟩ cert62 = true := by decide
  have h := FixedTrigCertificate.sound cert62 FixedIntegerLogs.log62 hc
  exact h

def cert64 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1170621515480682,1170621522573858⟩ 2648

theorem trig64 : Contains FixedConstants.scale ⟨234575238899267,234579450244792⟩
    (Real.cos (1000*Real.log (64:ℝ))) ∧
    Contains FixedConstants.scale ⟨-155572518465389,-155564956591663⟩
      (Real.sin (1000*Real.log (64:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1170621515480682,1170621522573858⟩ cert64 = true := by decide
  have h := FixedTrigCertificate.sound cert64 FixedIntegerLogs.log64 hc
  exact h

def cert65 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1174985558276596,1174985560866180⟩ 2657

theorem trig65 : Contains FixedConstants.scale ⟨-198242881888849,-198239964296649⟩
    (Real.cos (1000*Real.log (65:ℝ))) ∧
    Contains FixedConstants.scale ⟨199820137792138,199822219761666⟩
      (Real.sin (1000*Real.log (65:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1174985558276596,1174985560866180⟩ cert65 = true := by decide
  have h := FixedTrigCertificate.sound cert65 FixedIntegerLogs.log65 hc
  exact h

def cert67 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1183515756382964,1183515757846644⟩ 2677

theorem trig67 : Contains FixedConstants.scale ⟨90982174882324,90983721430922⟩
    (Real.cos (1000*Real.log (67:ℝ))) ∧
    Contains FixedConstants.scale ⟨266364641674108,266365179751796⟩
      (Real.sin (1000*Real.log (67:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1183515756382964,1183515757846644⟩ cert67 = true := by decide
  have h := FixedTrigCertificate.sound cert67 FixedIntegerLogs.log67 hc
  exact h

def cert68 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1187685831183402,1187685834898882⟩ 2686

theorem trig68 : Contains FixedConstants.scale ⟨-264528970748532,-264527618546673⟩
    (Real.cos (1000*Real.log (68:ℝ))) ∧
    Contains FixedConstants.scale ⟨-96194147182992,-96190299621073⟩
      (Real.sin (1000*Real.log (68:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1187685831183402,1187685834898882⟩ cert68 = true := by decide
  have h := FixedTrigCertificate.sound cert68 FixedIntegerLogs.log68 hc
  exact h

def cert70 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1195845097449682,1195845101165166⟩ 2705

theorem trig70 : Contains FixedConstants.scale ⟨137118220646806,137122154838428⟩
    (Real.cos (1000*Real.log (70:ℝ))) ∧
    Contains FixedConstants.scale ⟨245816472237835,245818419405313⟩
      (Real.sin (1000*Real.log (70:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1195845097449682,1195845101165166⟩ cert70 = true := by decide
  have h := FixedTrigCertificate.sound cert70 FixedIntegerLogs.log70 hc
  exact h

def cert71 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1199837718379612,1199837719843292⟩ 2714

theorem trig71 : Contains FixedConstants.scale ⟨-252047307734541,-252046576079471⟩
    (Real.cos (1000*Real.log (71:ℝ))) ∧
    Contains FixedConstants.scale ⟨125300856245824,125302428701041⟩
      (Real.sin (1000*Real.log (71:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1199837718379612,1199837719843292⟩ cert71 = true := by decide
  have h := FixedTrigCertificate.sound cert71 FixedIntegerLogs.log71 hc
  exact h

def cert73 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1207656970539682,1207656972003362⟩ 2731

theorem trig73 : Contains FixedConstants.scale ⟨162323314717932,162324928619831⟩
    (Real.cos (1000*Real.log (73:ℝ))) ∧
    Contains FixedConstants.scale ⟨-229954913487515,-229953957150851⟩
      (Real.sin (1000*Real.log (73:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1207656970539682,1207656972003362⟩ cert73 = true := by decide
  have h := FixedTrigCertificate.sound cert73 FixedIntegerLogs.log73 hc
  exact h

def cert74 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1211486620572266,1211486623161848⟩ 2740

theorem trig74 : Contains FixedConstants.scale ⟨280502171582724,280502443221736⟩
    (Real.cos (1000*Real.log (74:ℝ))) ∧
    Contains FixedConstants.scale ⟨23378539866596,23381188730582⟩
      (Real.sin (1000*Real.log (74:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1211486620572266,1211486623161848⟩ cert74 = true := by decide
  have h := FixedTrigCertificate.sound cert74 FixedIntegerLogs.log74 hc
  exact h

def cert76 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1218993064235682,1218993067951162⟩ 2757

theorem trig76 : Contains FixedConstants.scale ⟨-13470188971695,-13466415776289⟩
    (Real.cos (1000*Real.log (76:ℝ))) ∧
    Contains FixedConstants.scale ⟨281152452437302,281152686582363⟩
      (Real.sin (1000*Real.log (76:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1218993064235682,1218993067951162⟩ cert76 = true := by decide
  have h := FixedTrigCertificate.sound cert76 FixedIntegerLogs.log76 hc
  exact h

def cert77 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1222672528638033,1222672531283913⟩ 2765

theorem trig77 : Contains FixedConstants.scale ⟨-147982515433855,-147979676033737⟩
    (Real.cos (1000*Real.log (77:ℝ))) ∧
    Contains FixedConstants.scale ⟨239435573064212,239437094443811⟩
      (Real.sin (1000*Real.log (77:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1222672528638033,1222672531283913⟩ cert77 = true := by decide
  have h := FixedTrigCertificate.sound cert77 FixedIntegerLogs.log77 hc
  exact h

def cert79 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1229890231775998,1229890233239678⟩ 2782

theorem trig79 : Contains FixedConstants.scale ⟨-245994971153991,-245994171861781⟩
    (Real.cos (1000*Real.log (79:ℝ))) ∧
    Contains FixedConstants.scale ⟨136801376833997,136802960461815⟩
      (Real.sin (1000*Real.log (79:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1229890231775998,1229890233239678⟩ cert79 = true := by decide
  have h := FixedTrigCertificate.sound cert79 FixedIntegerLogs.log79 hc
  exact h

def cert80 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1233430841952914,1233430847920194⟩ 2790

theorem trig80 : Contains FixedConstants.scale ⟨-247675019094915,-247672007803686⟩
    (Real.cos (1000*Real.log (80:ℝ))) ∧
    Contains FixedConstants.scale ⟨133735390584726,133741660971101⟩
      (Real.sin (1000*Real.log (80:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1233430841952914,1233430847920194⟩ cert80 = true := by decide
  have h := FixedTrigCertificate.sound cert80 FixedIntegerLogs.log80 hc
  exact h

def cert82 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1240381196195512,1240381198785092⟩ 2805

theorem trig82 : Contains FixedConstants.scale ⟨-167090781737881,-167087957973983⟩
    (Real.cos (1000*Real.log (82:ℝ))) ∧
    Contains FixedConstants.scale ⟨226514722844676,226516425695561⟩
      (Real.sin (1000*Real.log (82:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1240381196195512,1240381198785092⟩ cert82 = true := by decide
  have h := FixedTrigCertificate.sound cert82 FixedIntegerLogs.log82 hc
  exact h

def cert83 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1243793056431950,1243793057895630⟩ 2813

theorem trig83 : Contains FixedConstants.scale ⟨-53309211560910,-53307682711755⟩
    (Real.cos (1000*Real.log (83:ℝ))) ∧
    Contains FixedConstants.scale ⟨276380678301729,276381013488348⟩
      (Real.sin (1000*Real.log (83:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1243793056431950,1243793057895630⟩ cert83 = true := by decide
  have h := FixedTrigCertificate.sound cert83 FixedIntegerLogs.log83 hc
  exact h

def cert85 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1250495157655634,1250495160245218⟩ 2828

theorem trig85 : Contains FixedConstants.scale ⟨254754885423471,254756079296718⟩
    (Real.cos (1000*Real.log (85:ℝ))) ∧
    Contains FixedConstants.scale ⟨119697451769680,119700181727601⟩
      (Real.sin (1000*Real.log (85:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1250495157655634,1250495160245218⟩ cert85 = true := by decide
  have h := FixedTrigCertificate.sound cert85 FixedIntegerLogs.log85 hc
  exact h

def cert86 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1253787300175553,1253787302821429⟩ 2836

theorem trig86 : Contains FixedConstants.scale ⟨255722881094464,255724078100783⟩
    (Real.cos (1000*Real.log (86:ℝ))) ∧
    Contains FixedConstants.scale ⟨-117617992054872,-117615207167949⟩
      (Real.sin (1000*Real.log (86:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1253787300175553,1253787302821429⟩ cert86 = true := by decide
  have h := FixedTrigCertificate.sound cert86 FixedIntegerLogs.log86 hc
  exact h

def cert88 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1260258273141265,1260258278038941⟩ 2850

theorem trig88 : Contains FixedConstants.scale ⟨-237387271298551,-237384435834442⟩
    (Real.cos (1000*Real.log (88:ℝ))) ∧
    Contains FixedConstants.scale ⟨-151251144888642,-151245923969855⟩
      (Real.sin (1000*Real.log (88:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1260258273141265,1260258278038941⟩ cert88 = true := by decide
  have h := FixedTrigCertificate.sound cert88 FixedIntegerLogs.log88 hc
  exact h

def cert89 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1263438816877705,1263438818397681⟩ 2858

theorem trig89 : Contains FixedConstants.scale ⟨-215369296723533,-215368176448082⟩
    (Real.cos (1000*Real.log (89:ℝ))) ∧
    Contains FixedConstants.scale ⟨181229583978550,181231287285303⟩
      (Real.sin (1000*Real.log (89:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1263438816877705,1263438818397681⟩ cert89 = true := by decide
  have h := FixedTrigCertificate.sound cert89 FixedIntegerLogs.log89 hc
  exact h

def cert91 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1269694073214579,1269694075860459⟩ 2872

theorem trig91 : Contains FixedConstants.scale ⟨251265833890642,251267127415974⟩
    (Real.cos (1000*Real.log (91:ℝ))) ∧
    Contains FixedConstants.scale ⟨-126860842636769,-126858043004073⟩
      (Real.sin (1000*Real.log (91:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1269694073214579,1269694075860459⟩ cert91 = true := by decide
  have h := FixedTrigCertificate.sound cert91 FixedIntegerLogs.log91 hc
  exact h

def cert92 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1272770332527819,1272770336299595⟩ 2879

theorem trig92 : Contains FixedConstants.scale ⟨-143278864913168,-143274854976980⟩
    (Real.cos (1000*Real.log (92:ℝ))) ∧
    Contains FixedConstants.scale ⟨-242281666180406,-242279595120826⟩
      (Real.sin (1000*Real.log (92:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1272770332527819,1272770336299595⟩ cert92 = true := by decide
  have h := FixedTrigCertificate.sound cert92 FixedIntegerLogs.log92 hc
  exact h

def cert94 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1278823791702925,1278823794348803⟩ 2892

theorem trig94 : Contains FixedConstants.scale ⟨239697588654389,239699105335346⟩
    (Real.cos (1000*Real.log (94:ℝ))) ∧
    Contains FixedConstants.scale ⟨147554892237678,147557730744751⟩
      (Real.sin (1000*Real.log (94:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1278823791702925,1278823794348803⟩ cert94 = true := by decide
  have h := FixedTrigCertificate.sound cert94 FixedIntegerLogs.log94 hc
  exact h

def cert95 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1281802390707914,1281802393297498⟩ 2899

theorem trig95 : Contains FixedConstants.scale ⟨38813895278053,38816549426328⟩
    (Real.cos (1000*Real.log (95:ℝ))) ∧
    Contains FixedConstants.scale ⟨-278786040888072,-278785626348919⟩
      (Real.sin (1000*Real.log (95:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1281802390707914,1281802393297498⟩ cert95 = true := by decide
  have h := FixedTrigCertificate.sound cert95 FixedIntegerLogs.log95 hc
  exact h

end F8Direct.FixedTrigs
