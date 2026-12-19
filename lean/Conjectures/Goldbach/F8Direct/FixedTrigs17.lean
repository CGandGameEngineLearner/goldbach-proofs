import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs17

namespace F8Direct.FixedTrigs
open FixedPoint

def cert817 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1887469606670894,1887469609485662⟩ 4269

theorem trig817 : Contains FixedConstants.scale ⟨25416026528515,25418901431056⟩
    (Real.cos (1000*Real.log (817:ℝ))) ∧
    Contains FixedConstants.scale ⟨280324861378772,280325172197007⟩
      (Real.sin (1000*Real.log (817:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1887469606670894,1887469609485662⟩ cert817 = true := by decide
  have h := FixedTrigCertificate.sound cert817 FixedIntegerLogs.log817 hc
  exact h

def cert818 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1887813918583246,1887813921398010⟩ 4270

theorem trig818 : Contains FixedConstants.scale ⟨-254907397911881,-254906108682884⟩
    (Real.cos (1000*Real.log (818:ℝ))) ∧
    Contains FixedConstants.scale ⟨119374855248256,119377817167100⟩
      (Real.sin (1000*Real.log (818:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1887813918583246,1887813921398010⟩ cert818 = true := by decide
  have h := FixedTrigCertificate.sound cert818 FixedIntegerLogs.log818 hc
  exact h

def cert820 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1888501280408085,1888501285418357⟩ 4271

theorem trig820 : Contains FixedConstants.scale ⟨118161488638157,118166713411825⟩
    (Real.cos (1000*Real.log (820:ℝ))) ∧
    Contains FixedConstants.scale ⟨-255472066394627,-255469839293700⟩
      (Real.sin (1000*Real.log (820:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1888501280408085,1888501285418357⟩ cert820 = true := by decide
  have h := FixedTrigCertificate.sound cert820 FixedIntegerLogs.log820 hc
  exact h

def cert821 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1888844335098800,1888844336787664⟩ 4272

theorem trig821 : Contains FixedConstants.scale ⟨280547414448957,280547607882203⟩
    (Real.cos (1000*Real.log (821:ℝ))) ∧
    Contains FixedConstants.scale ⟨22830168787830,22831915805543⟩
      (Real.sin (1000*Real.log (821:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1888844335098800,1888844336787664⟩ cert821 = true := by decide
  have h := FixedTrigCertificate.sound cert821 FixedIntegerLogs.log821 hc
  exact h

def cert823 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1889529189394588,1889529191083452⟩ 4274

theorem trig823 : Contains FixedConstants.scale ⟨-227886982039887,-227885865863359⟩
    (Real.cos (1000*Real.log (823:ℝ))) ∧
    Contains FixedConstants.scale ⟨165213902713516,165215760837456⟩
      (Real.sin (1000*Real.log (823:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1889529189394588,1889529191083452⟩ cert823 = true := by decide
  have h := FixedTrigCertificate.sound cert823 FixedIntegerLogs.log823 hc
  exact h

def cert824 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1889870990998146,1889870996064712⟩ 4274

theorem trig824 : Contains FixedConstants.scale ⟨-234354729263573,-234351697764215⟩
    (Real.cos (1000*Real.log (824:ℝ))) ∧
    Contains FixedConstants.scale ⟨-155908879979520,-155903461068566⟩
      (Real.sin (1000*Real.log (824:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1889870990998146,1889870996064712⟩ cert824 = true := by decide
  have h := FixedTrigCertificate.sound cert824 FixedIntegerLogs.log824 hc
  exact h

def cert826 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1890553355475172,1890553359415840⟩ 4276

theorem trig826 : Contains FixedConstants.scale ⟨279087889848170,279088459691223⟩
    (Real.cos (1000*Real.log (826:ℝ))) ∧
    Contains FixedConstants.scale ⟨-36580046851668,-36576038722813⟩
      (Real.sin (1000*Real.log (826:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1890553355475172,1890553359415840⟩ cert826 = true := by decide
  have h := FixedTrigCertificate.sound cert826 FixedIntegerLogs.log826 hc
  exact h

def cert827 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1890893919227882,1890893920916746⟩ 4277

theorem trig827 : Contains FixedConstants.scale ⟨132765118665135,132766932563018⟩
    (Real.cos (1000*Real.log (827:ℝ))) ∧
    Contains FixedConstants.scale ⟨248195739465919,248196625457154⟩
      (Real.sin (1000*Real.log (827:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1890893919227882,1890893920916746⟩ cert827 = true := by decide
  have h := FixedTrigCertificate.sound cert827 FixedIntegerLogs.log827 hc
  exact h

def cert829 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1891573810806540,1891573812495404⟩ 4278

theorem trig829 : Contains FixedConstants.scale ⟨-264073822589378,-264073169306527⟩
    (Real.cos (1000*Real.log (829:ℝ))) ∧
    Contains FixedConstants.scale ⟨-97434720399044,-97432939849625⟩
      (Real.sin (1000*Real.log (829:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1891573810806540,1891573812495404⟩ cert829 = true := by decide
  have h := FixedTrigCertificate.sound cert829 FixedIntegerLogs.log829 hc
  exact h

def cert830 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1891913140644523,1891913144528895⟩ 4279

theorem trig830 : Contains FixedConstants.scale ⟨-3318115059619,-3314174300619⟩
    (Real.cos (1000*Real.log (830:ℝ))) ∧
    Contains FixedConstants.scale ⟨-281455492787118,-281455390728036⟩
      (Real.sin (1000*Real.log (830:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1891913140644523,1891913144528895⟩ cert830 = true := by decide
  have h := FixedTrigCertificate.sound cert830 FixedIntegerLogs.log830 hc
  exact h

def cert832 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1892590575458152,1892590583902416⟩ 4281

theorem trig832 : Contains FixedConstants.scale ⟨191165323714026,191174630996313⟩
    (Real.cos (1000*Real.log (832:ℝ))) ∧
    Contains FixedConstants.scale ⟨206593535223086,206599901738568⟩
      (Real.sin (1000*Real.log (832:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1892590575458152,1892590583902416⟩ cert832 = true := by decide
  have h := FixedTrigCertificate.sound cert832 FixedIntegerLogs.log832 hc
  exact h

def cert833 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1892928685830726,1892928689771398⟩ 4281

theorem trig833 : Contains FixedConstants.scale ⟨-123590255475691,-123586121386436⟩
    (Real.cos (1000*Real.log (833:ℝ))) ∧
    Contains FixedConstants.scale ⟨252890598702409,252892446510815⟩
      (Real.sin (1000*Real.log (833:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1892928685830726,1892928689771398⟩ cert833 = true := by decide
  have h := FixedTrigCertificate.sound cert833 FixedIntegerLogs.log833 hc
  exact h

def cert835 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1893603686689903,1893603689448375⟩ 4283

theorem trig835 : Contains FixedConstants.scale ⟨-80204636577853,-80201783264938⟩
    (Real.cos (1000*Real.log (835:ℝ))) ∧
    Contains FixedConstants.scale ⟨-269807038216337,-269806184864576⟩
      (Real.sin (1000*Real.log (835:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1893603686689903,1893603689448375⟩ cert835 = true := by decide
  have h := FixedTrigCertificate.sound cert835 FixedIntegerLogs.log835 hc
  exact h

def cert836 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1893940579636606,1893940584703174⟩ 4284

theorem trig836 : Contains FixedConstants.scale ⟨221868438725431,221871855201806⟩
    (Real.cos (1000*Real.log (836:ℝ))) ∧
    Contains FixedConstants.scale ⟨-173213030731962,-173207528612736⟩
      (Real.sin (1000*Real.log (836:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1893940579636606,1893940584703174⟩ cert836 = true := by decide
  have h := FixedTrigCertificate.sound cert836 FixedIntegerLogs.log836 hc
  exact h

def cert838 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1894613161658596,1894613164473360⟩ 4285

theorem trig838 : Contains FixedConstants.scale ⟨-43689205166874,-43686322698585⟩
    (Real.cos (1000*Real.log (838:ℝ))) ∧
    Contains FixedConstants.scale ⟨278063669269110,278064164218387⟩
      (Real.sin (1000*Real.log (838:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1894613161658596,1894613164473360⟩ cert838 = true := by decide
  have h := FixedTrigCertificate.sound cert838 FixedIntegerLogs.log838 hc
  exact h

def cert839 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1894948850963434,1894948852652298⟩ 4286

theorem trig839 : Contains FixedConstants.scale ⟨-274545805575617,-274545373758349⟩
    (Real.cos (1000*Real.log (839:ℝ))) ∧
    Contains FixedConstants.scale ⟨62070705795210,62072464906938⟩
      (Real.sin (1000*Real.log (839:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1894948850963434,1894948852652298⟩ cert839 = true := by decide
  have h := FixedTrigCertificate.sound cert839 FixedIntegerLogs.log839 hc
  exact h

def cert841 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1895619029233054,1895619032047822⟩ 4287

theorem trig841 : Contains FixedConstants.scale ⟨156086888819802,156089924800211⟩
    (Real.cos (1000*Real.log (841:ℝ))) ∧
    Contains FixedConstants.scale ⟨-234232732167758,-234231020782545⟩
      (Real.sin (1000*Real.log (841:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1895619029233054,1895619032047822⟩ cert841 = true := by decide
  have h := FixedTrigCertificate.sound cert841 FixedIntegerLogs.log841 hc
  exact h

def cert842 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1895953521223358,1895953524038122⟩ 4288

theorem trig842 : Contains FixedConstants.scale ⟨275559922501509,275560556853597⟩
    (Real.cos (1000*Real.log (842:ℝ))) ∧
    Contains FixedConstants.scale ⟨57398178432643,57401069320892⟩
      (Real.sin (1000*Real.log (842:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1895953521223358,1895953524038122⟩ cert842 = true := by decide
  have h := FixedTrigCertificate.sound cert842 FixedIntegerLogs.log842 hc
  exact h

def cert844 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1896621314512692,1896621318453356⟩ 4290

theorem trig844 : Contains FixedConstants.scale ⟨-237920287657472,-237918009198984⟩
    (Real.cos (1000*Real.log (844:ℝ))) ∧
    Contains FixedConstants.scale ⟨150406144743329,150410353777780⟩
      (Real.sin (1000*Real.log (844:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1896621314512692,1896621318453356⟩ cert844 = true := by decide
  have h := FixedTrigCertificate.sound cert844 FixedIntegerLogs.log844 hc
  exact h

def cert845 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1896954618254066,1896954622194738⟩ 4290

theorem trig845 : Contains FixedConstants.scale ⟨-229024625793542,-229022123755948⟩
    (Real.cos (1000*Real.log (845:ℝ))) ∧
    Contains FixedConstants.scale ⟨-163637259954680,-163633005296437⟩
      (Real.sin (1000*Real.log (845:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1896954618254066,1896954622194738⟩ cert845 = true := by decide
  have h := FixedTrigCertificate.sound cert845 FixedIntegerLogs.log845 hc
  exact h

def cert847 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1897620044038957,1897620048035925⟩ 4292

theorem trig847 : Contains FixedConstants.scale ⟨278006557111952,278007241491424⟩
    (Real.cos (1000*Real.log (847:ℝ))) ∧
    Contains FixedConstants.scale ⟨-44051171646731,-44047101911775⟩
      (Real.sin (1000*Real.log (847:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1897620044038957,1897620048035925⟩ cert847 = true := by decide
  have h := FixedTrigCertificate.sound cert847 FixedIntegerLogs.log847 hc
  exact h

def cert848 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1897952166819804,1897952173012268⟩ 4293

theorem trig848 : Contains FixedConstants.scale ⟨146638708663672,146645272043416⟩
    (Real.cos (1000*Real.log (848:ℝ))) ∧
    Contains FixedConstants.scale ⟨240257071143597,240260521730127⟩
      (Real.sin (1000*Real.log (848:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1897952166819804,1897952173012268⟩ cert848 = true := by decide
  have h := FixedTrigCertificate.sound cert848 FixedIntegerLogs.log848 hc
  exact h

def cert850 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1898615241868207,1898615246878483⟩ 4294

theorem trig850 : Contains FixedConstants.scale ⟨-273612587165565,-273611343814022⟩
    (Real.cos (1000*Real.log (850:ℝ))) ∧
    Contains FixedConstants.scale ⟨-66068091291082,-66062977713276⟩
      (Real.sin (1000*Real.log (850:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1898615241868207,1898615246878483⟩ cert850 = true := by decide
  have h := FixedTrigCertificate.sound cert850 FixedIntegerLogs.log850 hc
  exact h

def cert851 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1898946195359744,1898946198174514⟩ 4295

theorem trig851 : Contains FixedConstants.scale ⟨-44316094357267,-44313211550040⟩
    (Real.cos (1000*Real.log (851:ℝ))) ∧
    Contains FixedConstants.scale ⟨-277964949928787,-277964448631549⟩
      (Real.sin (1000*Real.log (851:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1898946195359744,1898946198174514⟩ cert851 = true := by decide
  have h := FixedTrigCertificate.sound cert851 FixedIntegerLogs.log851 hc
  exact h

def cert853 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1899606935605382,1899606937294248⟩ 4296

theorem trig853 : Contains FixedConstants.scale ⟨229326434325017,229327535656214⟩
    (Real.cos (1000*Real.log (853:ℝ))) ∧
    Contains FixedConstants.scale ⟨163208437374818,163210292303583⟩
      (Real.sin (1000*Real.log (853:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1899606935605382,1899606937294248⟩ cert853 = true := by decide
  have h := FixedTrigCertificate.sound cert853 FixedIntegerLogs.log853 hc
  exact h

def cert854 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1899936723593608,1899936727534276⟩ 4297

theorem trig854 : Contains FixedConstants.scale ⟨-61257193446597,-61253164796860⟩
    (Real.cos (1000*Real.log (854:ℝ))) ∧
    Contains FixedConstants.scale ⟨274728434226403,274729355021442⟩
      (Real.sin (1000*Real.log (854:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1899936723593608,1899936727534276⟩ cert854 = true := by decide
  have h := FixedTrigCertificate.sound cert854 FixedIntegerLogs.log854 hc
  exact h

def cert856 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1900595144329044,1900595149395608⟩ 4299

theorem trig856 : Contains FixedConstants.scale ⟨-154971067563766,-154965652740291⟩
    (Real.cos (1000*Real.log (856:ℝ))) ∧
    Contains FixedConstants.scale ⟨-234975908537651,-234972897320400⟩
      (Real.sin (1000*Real.log (856:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1900595144329044,1900595149395608⟩ cert856 = true := by decide
  have h := FixedTrigCertificate.sound cert856 FixedIntegerLogs.log856 hc
  exact h

def cert857 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1900923780003514,1900923781692380⟩ 4299

theorem trig857 : Contains FixedConstants.scale ⟨155314306213226,155316149199997⟩
    (Real.cos (1000*Real.log (857:ℝ))) ∧
    Contains FixedConstants.scale ⟨-234745793897715,-234744750122853⟩
      (Real.sin (1000*Real.log (857:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1900923780003514,1900923781692380⟩ cert857 = true := by decide
  have h := FixedTrigCertificate.sound cert857 FixedIntegerLogs.log857 hc
  exact h

def cert859 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1901579899127436,1901579900816300⟩ 4301

theorem trig859 : Contains FixedConstants.scale ⟨63094157703602,63095917288443⟩
    (Real.cos (1000*Real.log (859:ℝ))) ∧
    Contains FixedConstants.scale ⟨274311973082610,274312411198533⟩
      (Real.sin (1000*Real.log (859:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1901579899127436,1901579900816300⟩ cert859 = true := by decide
  have h := FixedTrigCertificate.sound cert859 FixedIntegerLogs.log859 hc
  exact h

def cert860 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1901907384388126,1901907389454694⟩ 4302

theorem trig860 : Contains FixedConstants.scale ⟨-226874601013921,-226871334075168⟩
    (Real.cos (1000*Real.log (860:ℝ))) ∧
    Contains FixedConstants.scale ⟨166601045672481,166606514189198⟩
      (Real.sin (1000*Real.log (860:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1901907384388126,1901907389454694⟩ cert860 = true := by decide
  have h := FixedTrigCertificate.sound cert860 FixedIntegerLogs.log860 hc
  exact h

def cert862 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1902561218477834,1902561221292598⟩ 4303

theorem trig862 : Contains FixedConstants.scale ⟨33324653506268,33327531179312⟩
    (Real.cos (1000*Real.log (862:ℝ))) ∧
    Contains FixedConstants.scale ⟨-279495336598101,-279494946256484⟩
      (Real.sin (1000*Real.log (862:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1902561218477834,1902561221292598⟩ cert862 = true := by decide
  have h := FixedTrigCertificate.sound cert862 FixedIntegerLogs.log862 hc
  exact h

def cert863 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1902887566876428,1902887568565292⟩ 4304

theorem trig863 : Contains FixedConstants.scale ⟨269503139222738,269503689858031⟩
    (Real.cos (1000*Real.log (863:ℝ))) ∧
    Contains FixedConstants.scale ⟨-81217090368639,-81215320988947⟩
      (Real.sin (1000*Real.log (863:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1902887566876428,1902887568565292⟩ cert863 = true := by decide
  have h := FixedTrigCertificate.sound cert863 FixedIntegerLogs.log863 hc
  exact h

end F8Direct.FixedTrigs
