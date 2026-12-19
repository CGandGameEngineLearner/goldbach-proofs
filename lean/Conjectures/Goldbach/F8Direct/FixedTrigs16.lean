import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs16

namespace F8Direct.FixedTrigs
open FixedPoint

def cert769 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1870426825031564,1870426826720430⟩ 4230

theorem trig769 : Contains FixedConstants.scale ⟨-228676219478011,-228675111412003⟩
    (Real.cos (1000*Real.log (769:ℝ))) ∧
    Contains FixedConstants.scale ⟨-164121624226635,-164119767853473⟩
      (Real.sin (1000*Real.log (769:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1870426825031564,1870426826720430⟩ cert769 = true := by decide
  have h := FixedTrigCertificate.sound cert769 FixedIntegerLogs.log769 hc
  exact h

def cert770 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1870792612850606,1870792617917178⟩ 4231

theorem trig770 : Contains FixedConstants.scale ⟨96846615095065,96851842795231⟩
    (Real.cos (1000*Real.log (770:ℝ))) ∧
    Contains FixedConstants.scale ⟨-264289376642746,-264287540606902⟩
      (Real.sin (1000*Real.log (770:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1870792612850606,1870792617917178⟩ cert770 = true := by decide
  have h := FixedTrigCertificate.sound cert770 FixedIntegerLogs.log770 hc
  exact h

def cert772 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1871522769391538,1871522773332204⟩ 4233

theorem trig772 : Contains FixedConstants.scale ⟨54897720145732,54901742466073⟩
    (Real.cos (1000*Real.log (772:ℝ))) ∧
    Contains FixedConstants.scale ⟨276068746719724,276069576576260⟩
      (Real.sin (1000*Real.log (772:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1871522769391538,1871522773332204⟩ cert772 = true := by decide
  have h := FixedTrigCertificate.sound cert772 FixedIntegerLogs.log772 hc
  exact h

def cert773 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1871887139470190,1871887141159056⟩ 4234

theorem trig773 : Contains FixedConstants.scale ⟨-250622422103565,-250621567540443⟩
    (Real.cos (1000*Real.log (773:ℝ))) ∧
    Contains FixedConstants.scale ⟨128127071683336,128128880420361⟩
      (Real.sin (1000*Real.log (773:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1871887139470190,1871887141159056⟩ cert773 = true := by decide
  have h := FixedTrigCertificate.sound cert773 FixedIntegerLogs.log773 hc
  exact h

def cert775 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1872614464298593,1872614468182969⟩ 4235

theorem trig775 : Contains FixedConstants.scale ⟨144855644098531,144859776745610⟩
    (Real.cos (1000*Real.log (775:ℝ))) ∧
    Contains FixedConstants.scale ⟨-241339857471421,-241337700840364⟩
      (Real.sin (1000*Real.log (775:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1872614464298593,1872614468182969⟩ cert775 = true := by decide
  have h := FixedTrigCertificate.sound cert775 FixedIntegerLogs.log775 hc
  exact h

def cert776 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1872977423108502,1872977428175066⟩ 4236

theorem trig776 : Contains FixedConstants.scale ⟨272065951716742,272067321686779⟩
    (Real.cos (1000*Real.log (776:ℝ))) ∧
    Contains FixedConstants.scale ⟨72163244818080,72168424637848⟩
      (Real.sin (1000*Real.log (776:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1872977423108502,1872977428175066⟩ cert776 = true := by decide
  have h := FixedTrigCertificate.sound cert776 FixedIntegerLogs.log776 hc
  exact h

def cert778 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1873701941948964,1873701944763728⟩ 4238

theorem trig778 : Contains FixedConstants.scale ⟨-268203365298264,-268202441164322⟩
    (Real.cos (1000*Real.log (778:ℝ))) ∧
    Contains FixedConstants.scale ⟨85411452162766,85414368028910⟩
      (Real.sin (1000*Real.log (778:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1873701941948964,1873701944763728⟩ cert778 = true := by decide
  have h := FixedTrigCertificate.sound cert778 FixedIntegerLogs.log778 hc
  exact h

def cert779 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1874063502690853,1874063505449325⟩ 4239

theorem trig779 : Contains FixedConstants.scale ⟨-157673561998342,-157670581798257⟩
    (Real.cos (1000*Real.log (779:ℝ))) ∧
    Contains FixedConstants.scale ⟨-233169629567147,-233167932559719⟩
      (Real.sin (1000*Real.log (779:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1874063502690853,1874063505449325⟩ cert779 = true := by decide
  have h := FixedTrigCertificate.sound cert779 FixedIntegerLogs.log779 hc
  exact h

def cert781 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1874785233780536,1874785236595304⟩ 4240

theorem trig781 : Contains FixedConstants.scale ⟨259394657834516,259395836525428⟩
    (Real.cos (1000*Real.log (781:ℝ))) ∧
    Contains FixedConstants.scale ⟨109279212532945,109282158775682⟩
      (Real.sin (1000*Real.log (781:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1874785233780536,1874785236595304⟩ cert781 = true := by decide
  have h := FixedTrigCertificate.sound cert781 FixedIntegerLogs.log781 hc
  exact h

def cert782 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1875145405970880,1875145409911548⟩ 4241

theorem trig782 : Contains FixedConstants.scale ⟨-30207520653868,-30203516091839⟩
    (Real.cos (1000*Real.log (782:ℝ))) ∧
    Contains FixedConstants.scale ⟨279849343120836,279849823111308⟩
      (Real.sin (1000*Real.log (782:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1875145405970880,1875145409911548⟩ cert782 = true := by decide
  have h := FixedTrigCertificate.sound cert782 FixedIntegerLogs.log782 hc
  exact h

def cert784 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1875864370128006,1875864377446374⟩ 4243

theorem trig784 : Contains FixedConstants.scale ⟨-129931743438346,-129924084739032⟩
    (Real.cos (1000*Real.log (784:ℝ))) ∧
    Contains FixedConstants.scale ⟨-249695395652273,-249691827528403⟩
      (Real.sin (1000*Real.log (784:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1875864370128006,1875864377446374⟩ cert784 = true := by decide
  have h := FixedTrigCertificate.sound cert784 FixedIntegerLogs.log784 hc
  exact h

def cert785 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1876223167838541,1876223170597013⟩ 4244

theorem trig785 : Contains FixedConstants.scale ⟨200914561281159,200916760011995⟩
    (Real.cos (1000*Real.log (785:ℝ))) ∧
    Contains FixedConstants.scale ⟨-197133643890756,-197130543898670⟩
      (Real.sin (1000*Real.log (785:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1876223167838541,1876223170597013⟩ cert785 = true := by decide
  have h := FixedTrigCertificate.sound cert785 FixedIntegerLogs.log785 hc
  exact h

def cert787 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1876939390074116,1876939391762980⟩ 4245

theorem trig787 : Contains FixedConstants.scale ⟨-55325644448580,-55323888248526⟩
    (Real.cos (1000*Real.log (787:ℝ))) ∧
    Contains FixedConstants.scale ⟨275984102787274,275984493210911⟩
      (Real.sin (1000*Real.log (787:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1876939390074116,1876939391762980⟩ cert787 = true := by decide
  have h := FixedTrigCertificate.sound cert787 FixedIntegerLogs.log787 hc
  exact h

def cert788 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1877296817538090,1877296821478754⟩ 4246

theorem trig788 : Contains FixedConstants.scale ⟨-279980150173018,-279979687541092⟩
    (Real.cos (1000*Real.log (788:ℝ))) ∧
    Contains FixedConstants.scale ⟨28970528933860,28974532881845⟩
      (Real.sin (1000*Real.log (788:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1877296817538090,1877296821478754⟩ cert788 = true := by decide
  have h := FixedTrigCertificate.sound cert788 FixedIntegerLogs.log788 hc
  exact h

def cert790 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1878010315988571,1878010319872943⟩ 4248

theorem trig790 : Contains FixedConstants.scale ⟨213485861181065,213488676746785⟩
    (Real.cos (1000*Real.log (790:ℝ))) ∧
    Contains FixedConstants.scale ⟨-183445179533080,-183440904330864⟩
      (Real.sin (1000*Real.log (790:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1878010315988571,1878010319872943⟩ cert790 = true := by decide
  have h := FixedTrigCertificate.sound cert790 FixedIntegerLogs.log790 hc
  exact h

def cert791 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1878366388647058,1878366391461826⟩ 4248

theorem trig791 : Contains FixedConstants.scale ⟨239199453431801,239201072819370⟩
    (Real.cos (1000*Real.log (791:ℝ))) ∧
    Contains FixedConstants.scale ⟨148360874217609,148363892120028⟩
      (Real.sin (1000*Real.log (791:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1878366388647058,1878366391461826⟩ cert791 = true := by decide
  have h := FixedTrigCertificate.sound cert791 FixedIntegerLogs.log791 hc
  exact h

def cert793 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1879077184420522,1879077187235290⟩ 4250

theorem trig793 : Contains FixedConstants.scale ⟨-280948695017258,-280948466550462⟩
    (Real.cos (1000*Real.log (793:ℝ))) ∧
    Contains FixedConstants.scale ⟨17204884167395,17207756988058⟩
      (Real.sin (1000*Real.log (793:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1879077184420522,1879077187235290⟩ cert793 = true := by decide
  have h := FixedTrigCertificate.sound cert793 FixedIntegerLogs.log793 hc
  exact h

def cert794 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1879431910336132,1879431913150896⟩ 4251

theorem trig794 : Contains FixedConstants.scale ⟨-102239430495232,-102236494161309⟩
    (Real.cos (1000*Real.log (794:ℝ))) ∧
    Contains FixedConstants.scale ⟨-262251502853958,-262250400187400⟩
      (Real.sin (1000*Real.log (794:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1879431910336132,1879431913150896⟩ cert794 = true := by decide
  have h := FixedTrigCertificate.sound cert794 FixedIntegerLogs.log794 hc
  exact h

def cert796 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1880140023295588,1880140027236254⟩ 4252

theorem trig796 : Contains FixedConstants.scale ⟨236484974987726,236487290767954⟩
    (Real.cos (1000*Real.log (796:ℝ))) ∧
    Contains FixedConstants.scale ⟨152649362881550,152653579210678⟩
      (Real.sin (1000*Real.log (796:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1880140023295588,1880140027236254⟩ cert796 = true := by decide
  have h := FixedTrigCertificate.sound cert796 FixedIntegerLogs.log796 hc
  exact h

def cert797 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1880493414269174,1880493415958038⟩ 4253

theorem trig797 : Contains FixedConstants.scale ⟨-71791482122153,-71789718176776⟩
    (Real.cos (1000*Real.log (797:ℝ))) ∧
    Contains FixedConstants.scale ⟨272165645106501,272166136966961⟩
      (Real.sin (1000*Real.log (797:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1880493414269174,1880493415958038⟩ cert797 = true := by decide
  have h := FixedTrigCertificate.sound cert797 FixedIntegerLogs.log797 hc
  exact h

def cert799 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1881198865145986,1881198867960756⟩ 4255

theorem trig799 : Contains FixedConstants.scale ⟨-103732798235674,-103729859863831⟩
    (Real.cos (1000*Real.log (799:ℝ))) ∧
    Contains FixedConstants.scale ⟨-261664416031770,-261663297312184⟩
      (Real.sin (1000*Real.log (799:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1881198865145986,1881198867960756⟩ cert799 = true := by decide
  have h := FixedTrigCertificate.sound cert799 FixedIntegerLogs.log799 hc
  exact h

def cert800 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1881550926165487,1881550934553459⟩ 4256

theorem trig800 : Contains FixedConstants.scale ⟨215744631838609,215750542080410⟩
    (Real.cos (1000*Real.log (800:ℝ))) ∧
    Contains FixedConstants.scale ⟨-180783834196154,-180774693180441⟩
      (Real.sin (1000*Real.log (800:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1881550926165487,1881550934553459⟩ cert800 = true := by decide
  have h := FixedTrigCertificate.sound cert800 FixedIntegerLogs.log800 hc
  exact h

def cert802 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1882253738247302,1882253741062068⟩ 4257

theorem trig802 : Contains FixedConstants.scale ⟨-63799914086124,-63797018433554⟩
    (Real.cos (1000*Real.log (802:ℝ))) ∧
    Contains FixedConstants.scale ⟨274149095098308,274149794979946⟩
      (Real.sin (1000*Real.log (802:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1882253738247302,1882253741062068⟩ cert802 = true := by decide
  have h := FixedTrigCertificate.sound cert802 FixedIntegerLogs.log802 hc
  exact h

def cert803 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1882604485940606,1882604488755374⟩ 4258

theorem trig803 : Contains FixedConstants.scale ⟨-280177870721128,-280177544080005⟩
    (Real.cos (1000*Real.log (803:ℝ))) ∧
    Contains FixedConstants.scale ⟨26991427805558,26994303200269⟩
      (Real.sin (1000*Real.log (803:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1882604485940606,1882604488755374⟩ cert803 = true := by decide
  have h := FixedTrigCertificate.sound cert803 FixedIntegerLogs.log803 hc
  exact h

def cert805 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1883304672237160,1883304676177832⟩ 4260

theorem trig805 : Contains FixedConstants.scale ⟨205936263744215,205939278438246⟩
    (Real.cos (1000*Real.log (805:ℝ))) ∧
    Contains FixedConstants.scale ⟨-191881835310331,-191877458294446⟩
      (Real.sin (1000*Real.log (805:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1883304672237160,1883304676177832⟩ cert805 = true := by decide
  have h := FixedTrigCertificate.sound cert805 FixedIntegerLogs.log805 hc
  exact h

def cert806 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1883654113591258,1883654117531926⟩ 4260

theorem trig806 : Contains FixedConstants.scale ⟨248169207105557,248171200121401⟩
    (Real.cos (1000*Real.log (806:ℝ))) ∧
    Contains FixedConstants.scale ⟨132812500963471,132816658442953⟩
      (Real.sin (1000*Real.log (806:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1883654113591258,1883654117531926⟩ cert806 = true := by decide
  have h := FixedTrigCertificate.sound cert806 FixedIntegerLogs.log806 hc
  exact h

def cert808 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1884351696970796,1884351702037360⟩ 4262

theorem trig808 : Contains FixedConstants.scale ⟨-277327592626687,-277326665456268⟩
    (Real.cos (1000*Real.log (808:ℝ))) ∧
    Contains FixedConstants.scale ⟨48141231551427,48146379397968⟩
      (Real.sin (1000*Real.log (808:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1884351696970796,1884351702037360⟩ cert808 = true := by decide
  have h := FixedTrigCertificate.sound cert808 FixedIntegerLogs.log808 hc
  exact h

def cert809 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1884699843387654,1884699845076518⟩ 4263

theorem trig809 : Contains FixedConstants.scale ⟨-136383556921162,-136381738814755⟩
    (Real.cos (1000*Real.log (809:ℝ))) ∧
    Contains FixedConstants.scale ⟨-246227862276742,-246226951557227⟩
      (Real.sin (1000*Real.log (809:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1884699843387654,1884699845076518⟩ cert809 = true := by decide
  have h := FixedTrigCertificate.sound cert809 FixedIntegerLogs.log809 hc
  exact h

def cert811 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1885394843683240,1885394845372104⟩ 4264

theorem trig811 : Contains FixedConstants.scale ⟨260068257810691,260068977057459⟩
    (Real.cos (1000*Real.log (811:ℝ))) ∧
    Contains FixedConstants.scale ⟨107667470202907,107669259066416⟩
      (Real.sin (1000*Real.log (811:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1885394843683240,1885394845372104⟩ cert811 = true := by decide
  have h := FixedTrigCertificate.sound cert811 FixedIntegerLogs.log811 hc
  exact h

def cert812 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1885741699680530,1885741704747098⟩ 4265

theorem trig812 : Contains FixedConstants.scale ⟨-15196612834500,-15191487506078⟩
    (Real.cos (1000*Real.log (812:ℝ))) ∧
    Contains FixedConstants.scale ⟨281064424319256,281064754241267⟩
      (Real.sin (1000*Real.log (812:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1885741699680530,1885741704747098⟩ cert812 = true := by decide
  have h := FixedTrigCertificate.sound cert812 FixedIntegerLogs.log812 hc
  exact h

def cert814 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1886434135973190,1886434139913860⟩ 4267

theorem trig814 : Contains FixedConstants.scale ⟨-165276284340915,-165272023571815⟩
    (Real.cos (1000*Real.log (814:ℝ))) ∧
    Contains FixedConstants.scale ⟨-227844669507270,-227842139136988⟩
      (Real.sin (1000*Real.log (814:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1886434135973190,1886434139913860⟩ cert814 = true := by decide
  have h := FixedTrigCertificate.sound cert814 FixedIntegerLogs.log814 hc
  exact h

def cert815 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1886779716676715,1886779719435189⟩ 4267

theorem trig815 : Contains FixedConstants.scale ⟨158974625319717,158977608711060⟩
    (Real.cos (1000*Real.log (815:ℝ))) ∧
    Contains FixedConstants.scale ⟨-232282489092405,-232280776599721⟩
      (Real.sin (1000*Real.log (815:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1886779716676715,1886779719435189⟩ cert815 = true := by decide
  have h := FixedTrigCertificate.sound cert815 FixedIntegerLogs.log815 hc
  exact h

end F8Direct.FixedTrigs
