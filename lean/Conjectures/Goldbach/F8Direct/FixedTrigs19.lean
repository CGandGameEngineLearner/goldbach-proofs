import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs19

namespace F8Direct.FixedTrigs
open FixedPoint

def cert913 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1918740571832874,1918740574647642⟩ 4340

theorem trig913 : Contains FixedConstants.scale ⟨244243770494523,244245291267890⟩
    (Real.cos (1000*Real.log (913:ℝ))) ∧
    Contains FixedConstants.scale ⟨-139904222154315,-139901222421645⟩
      (Real.sin (1000*Real.log (913:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1918740571832874,1918740574647642⟩ cert913 = true := by decide
  have h := FixedTrigCertificate.sound cert913 FixedIntegerLogs.log913 hc
  exact h

def cert914 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1919048699903650,1919048702718414⟩ 4340

theorem trig914 : Contains FixedConstants.scale ⟨236285295319995,236286969224523⟩
    (Real.cos (1000*Real.log (914:ℝ))) ∧
    Contains FixedConstants.scale ⟨152959351201714,152962379681266⟩
      (Real.sin (1000*Real.log (914:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1919048699903650,1919048702718414⟩ cert914 = true := by decide
  have h := FixedTrigCertificate.sound cert914 FixedIntegerLogs.log914 hc
  exact h

def cert916 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1919663945436386,1919663949377050⟩ 4342

theorem trig916 : Contains FixedConstants.scale ⟨-261262124873904,-261260565968705⟩
    (Real.cos (1000*Real.log (916:ℝ))) ∧
    Contains FixedConstants.scale ⟨104738928707710,104743021847179⟩
      (Real.sin (1000*Real.log (916:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1919663945436386,1919663949377050⟩ cert916 = true := by decide
  have h := FixedTrigCertificate.sound cert916 FixedIntegerLogs.log916 hc
  exact h

def cert917 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1919971065480660,1919971068295428⟩ 4342

theorem trig917 : Contains FixedConstants.scale ⟨-213493706956295,-213491651268582⟩
    (Real.cos (1000*Real.log (917:ℝ))) ∧
    Contains FixedConstants.scale ⟨-183438302255943,-183435188795595⟩
      (Real.sin (1000*Real.log (917:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1919971065480660,1919971068295428⟩ cert917 = true := by decide
  have h := FixedTrigCertificate.sound cert917 FixedIntegerLogs.log917 hc
  exact h

def cert919 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1920584301529552,1920584303218416⟩ 4344

theorem trig919 : Contains FixedConstants.scale ⟨272505672695098,272506156482910⟩
    (Real.cos (1000*Real.log (919:ℝ))) ∧
    Contains FixedConstants.scale ⟨-70489810031370,-70488046777958⟩
      (Real.sin (1000*Real.log (919:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1920584301529552,1920584303218416⟩ cert919 = true := by decide
  have h := FixedTrigCertificate.sound cert919 FixedIntegerLogs.log919 hc
  exact h

def cert920 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1920890416740392,1920890422932860⟩ 4345

theorem trig920 : Contains FixedConstants.scale ⟨189035958230824,189042782001008⟩
    (Real.cos (1000*Real.log (920:ℝ))) ∧
    Contains FixedConstants.scale ⟨208545719631076,208550339598949⟩
      (Real.sin (1000*Real.log (920:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1920890416740392,1920890422932860⟩ cert920 = true := by decide
  have h := FixedTrigCertificate.sound cert920 FixedIntegerLogs.log920 hc
  exact h

def cert922 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1921501656401226,1921501659215990⟩ 4346

theorem trig922 : Contains FixedConstants.scale ⟨-278890883754239,-278890445740797⟩
    (Real.cos (1000*Real.log (922:ℝ))) ∧
    Contains FixedConstants.scale ⟨38053252753140,38056132449885⟩
      (Real.sin (1000*Real.log (922:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1921501656401226,1921501659215990⟩ cert922 = true := by decide
  have h := FixedTrigCertificate.sound cert922 FixedIntegerLogs.log922 hc
  exact h

def cert923 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1921806778357082,1921806781171850⟩ 4347

theorem trig923 : Contains FixedConstants.scale ⟨-164097287076481,-164094230728074⟩
    (Real.cos (1000*Real.log (923:ℝ))) ∧
    Contains FixedConstants.scale ⟨-228694465250690,-228692656317826⟩
      (Real.sin (1000*Real.log (923:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1921806778357082,1921806781171850⟩ cert923 = true := by decide
  have h := FixedTrigCertificate.sound cert923 FixedIntegerLogs.log923 hc
  exact h

def cert925 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1922416031257071,1922416035141449⟩ 4348

theorem trig925 : Contains FixedConstants.scale ⟨281359046085790,281359213829139⟩
    (Real.cos (1000*Real.log (925:ℝ))) ∧
    Contains FixedConstants.scale ⟨-8076777107813,-8072835899685⟩
      (Real.sin (1000*Real.log (925:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1922416031257071,1922416035141449⟩ cert925 = true := by decide
  have h := FixedTrigCertificate.sound cert925 FixedIntegerLogs.log925 hc
  exact h

def cert926 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1922720164696846,1922720167511610⟩ 4349

theorem trig926 : Contains FixedConstants.scale ⟨139611190639980,139614189774001⟩
    (Real.cos (1000*Real.log (926:ℝ))) ∧
    Contains FixedConstants.scale ⟨244409673349023,244411190775626⟩
      (Real.sin (1000*Real.log (926:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1922720164696846,1922720167511610⟩ cert926 = true := by decide
  have h := FixedTrigCertificate.sound cert926 FixedIntegerLogs.log926 hc
  exact h

def cert928 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1923327444183762,1923327451502126⟩ 4350

theorem trig928 : Contains FixedConstants.scale ⟨-280830244809008,-280829692978581⟩
    (Real.cos (1000*Real.log (928:ℝ))) ∧
    Contains FixedConstants.scale ⟨-19048140028185,-19040759773514⟩
      (Real.sin (1000*Real.log (928:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1923327444183762,1923327451502126⟩ cert928 = true := by decide
  have h := FixedTrigCertificate.sound cert928 FixedIntegerLogs.log928 hc
  exact h

def cert929 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1923630597245060,1923630598933924⟩ 4351

theorem trig929 : Contains FixedConstants.scale ⟨-116335529933555,-116333733206109⟩
    (Real.cos (1000*Real.log (929:ℝ))) ∧
    Contains FixedConstants.scale ⟨-256309607511649,-256308831560204⟩
      (Real.sin (1000*Real.log (929:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1923630597245060,1923630598933924⟩ cert929 = true := by decide
  have h := FixedTrigCertificate.sound cert929 FixedIntegerLogs.log929 hc
  exact h

def cert931 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1924235918883006,1924235922823678⟩ 4352

theorem trig931 : Contains FixedConstants.scale ⟨278158039414402,278158701246325⟩
    (Real.cos (1000*Real.log (931:ℝ))) ∧
    Contains FixedConstants.scale ⟨43080281593037,43084294088614⟩
      (Real.sin (1000*Real.log (931:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1924235918883006,1924235922823678⟩ cert931 = true := by decide
  have h := FixedTrigCertificate.sound cert931 FixedIntegerLogs.log931 hc
  exact h

def cert932 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1924538092800074,1924538096740738⟩ 4353

theorem trig932 : Contains FixedConstants.scale ⟨94819833043694,94823908001800⟩
    (Real.cos (1000*Real.log (932:ℝ))) ∧
    Contains FixedConstants.scale ⟨265021888925539,265023299269600⟩
      (Real.sin (1000*Real.log (932:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1924538092800074,1924538096740738⟩ cert932 = true := by decide
  have h := FixedTrigCertificate.sound cert932 FixedIntegerLogs.log932 hc
  exact h

def cert934 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1925141469749938,1925141472564702⟩ 4354

theorem trig934 : Contains FixedConstants.scale ⟨-274112320428583,-274111618896009⟩
    (Real.cos (1000*Real.log (934:ℝ))) ∧
    Contains FixedConstants.scale ⟨-63960736504340,-63957840727060⟩
      (Real.sin (1000*Real.log (934:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1925141469749938,1925141472564702⟩ cert934 = true := by decide
  have h := FixedTrigCertificate.sound cert934 FixedIntegerLogs.log934 hc
  exact h

def cert935 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1925442673056558,1925442676997230⟩ 4355

theorem trig935 : Contains FixedConstants.scale ⟨-75479995658161,-75475950106967⟩
    (Real.cos (1000*Real.log (935:ℝ))) ∧
    Contains FixedConstants.scale ⟨-271167002936167,-271165876834930⟩
      (Real.sin (1000*Real.log (935:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1925442673056558,1925442676997230⟩ cert935 = true := by decide
  have h := FixedTrigCertificate.sound cert935 FixedIntegerLogs.log935 hc
  exact h

def cert937 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1926044116655798,1926044118344662⟩ 4356

theorem trig937 : Contains FixedConstants.scale ⟨269357881809866,269358435457121⟩
    (Real.cos (1000*Real.log (937:ℝ))) ∧
    Contains FixedConstants.scale ⟨81695779055277,81697548732275⟩
      (Real.sin (1000*Real.log (937:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1926044116655798,1926044118344662⟩ cert937 = true := by decide
  have h := FixedTrigCertificate.sound cert937 FixedIntegerLogs.log937 hc
  exact h

def cert938 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1926344355533520,1926344359474188⟩ 4357

theorem trig938 : Contains FixedConstants.scale ⟨58577012853772,58581038749047⟩
    (Real.cos (1000*Real.log (938:ℝ))) ∧
    Contains FixedConstants.scale ⟨275311491402439,275312373851004⟩
      (Real.sin (1000*Real.log (938:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1926344355533520,1926344359474188⟩ cert938 = true := by decide
  have h := FixedTrigCertificate.sound cert938 FixedIntegerLogs.log938 hc
  exact h

def cert940 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1926943875915498,1926943880982068⟩ 4358

theorem trig940 : Contains FixedConstants.scale ⟨-264460682910251,-264458855860661⟩
    (Real.cos (1000*Real.log (940:ℝ))) ∧
    Contains FixedConstants.scale ⟨-96383072364884,-96377845728836⟩
      (Real.sin (1000*Real.log (940:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1926943875915498,1926943880982068⟩ cert940 = true := by decide
  have h := FixedTrigCertificate.sound cert940 FixedIntegerLogs.log940 hc
  exact h

def cert941 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1927243159903324,1927243161592188⟩ 4359

theorem trig941 : Contains FixedConstants.scale ⟨-44302718274165,-44300966073039⟩
    (Real.cos (1000*Real.log (941:ℝ))) ∧
    Contains FixedConstants.scale ⟨-277966902953817,-277966579734854⟩
      (Real.sin (1000*Real.log (941:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1927243159903324,1927243161592188⟩ cert941 = true := by decide
  have h := FixedTrigCertificate.sound cert941 FixedIntegerLogs.log941 hc
  exact h

def cert943 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1927840770982990,1927840773797758⟩ 4360

theorem trig943 : Contains FixedConstants.scale ⟨259875847850264,259877014077454⟩
    (Real.cos (1000*Real.log (943:ℝ))) ∧
    Contains FixedConstants.scale ⟨108129943805269,108132888375258⟩
      (Real.sin (1000*Real.log (943:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1927840770982990,1927840773797758⟩ cert943 = true := by decide
  have h := FixedTrigCertificate.sound cert943 FixedIntegerLogs.log943 hc
  exact h

def cert944 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1928139099978404,1928139106170868⟩ 4361

theorem trig944 : Contains FixedConstants.scale ⟨32746735350508,32752998156524⟩
    (Real.cos (1000*Real.log (944:ℝ))) ∧
    Contains FixedConstants.scale ⟨279562857175496,279563635605489⟩
      (Real.sin (1000*Real.log (944:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1928139099978404,1928139106170868⟩ cert944 = true := by decide
  have h := FixedTrigCertificate.sound cert944 FixedIntegerLogs.log944 hc
  exact h

def cert946 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1928734815576477,1928734819573441⟩ 4362

theorem trig946 : Contains FixedConstants.scale ⟨-255970181556825,-255968410435204⟩
    (Real.cos (1000*Real.log (946:ℝ))) ∧
    Contains FixedConstants.scale ⟨-117082753109740,-117078576119316⟩
      (Real.sin (1000*Real.log (946:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1928734815576477,1928734819573441⟩ cert946 = true := by decide
  have h := FixedTrigCertificate.sound cert946 FixedIntegerLogs.log946 hc
  exact h

def cert947 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1929032201795054,1929032203483918⟩ 4363

theorem trig947 : Contains FixedConstants.scale ⟨-23976154508847,-23974407299796⟩
    (Real.cos (1000*Real.log (947:ℝ))) ∧
    Contains FixedConstants.scale ⟨-280452143154601,-280451942831990⟩
      (Real.sin (1000*Real.log (947:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1929032201795054,1929032203483918⟩ cert947 = true := by decide
  have h := FixedTrigCertificate.sound cert947 FixedIntegerLogs.log947 hc
  exact h

def cert949 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1929626030517152,1929626033331920⟩ 4364

theorem trig949 : Contains FixedConstants.scale ⟨253006754393004,253008087698041⟩
    (Real.cos (1000*Real.log (949:ℝ))) ∧
    Contains FixedConstants.scale ⟨123349265285071,123352233885050⟩
      (Real.sin (1000*Real.log (949:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1929626030517152,1929626033331920⟩ cert949 = true := by decide
  have h := FixedTrigCertificate.sound cert949 FixedIntegerLogs.log949 hc
  exact h

def cert950 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1929922474920487,1929922479930763⟩ 4365

theorem trig950 : Contains FixedConstants.scale ⟨17994479763915,17999549756208⟩
    (Real.cos (1000*Real.log (950:ℝ))) ∧
    Contains FixedConstants.scale ⟨280898850313735,280899227175791⟩
      (Real.sin (1000*Real.log (950:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1929922474920487,1929922479930763⟩ cert950 = true := by decide
  have h := FixedTrigCertificate.sound cert950 FixedIntegerLogs.log950 hc
  exact h

def cert952 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1930514430333958,1930514436526426⟩ 4366

theorem trig952 : Contains FixedConstants.scale ⟨-251175547610513,-251172591167920⟩
    (Real.cos (1000*Real.log (952:ℝ))) ∧
    Contains FixedConstants.scale ⟨-127045552180759,-127039074608556⟩
      (Real.sin (1000*Real.log (952:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1930514430333958,1930514436526426⟩ cert952 = true := by decide
  have h := FixedTrigCertificate.sound cert952 FixedIntegerLogs.log952 hc
  exact h

def cert953 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1930809944399480,1930809946088344⟩ 4367

theorem trig953 : Contains FixedConstants.scale ⟨-14815225395761,-14813479454047⟩
    (Real.cos (1000*Real.log (953:ℝ))) ∧
    Contains FixedConstants.scale ⟨-281084930751885,-281084785528824⟩
      (Real.sin (1000*Real.log (953:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1930809944399480,1930809946088344⟩ cert953 = true := by decide
  have h := FixedTrigCertificate.sound cert953 FixedIntegerLogs.log953 hc
  exact h

def cert955 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1931400038344006,1931400041158774⟩ 4368

theorem trig955 : Contains FixedConstants.scale ⟨250571832866359,250573220690578⟩
    (Real.cos (1000*Real.log (955:ℝ))) ∧
    Contains FixedConstants.scale ⟨128223202310592,128226179506973⟩
      (Real.sin (1000*Real.log (955:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1931400038344006,1931400041158774⟩ cert955 = true := by decide
  have h := FixedTrigCertificate.sound cert955 FixedIntegerLogs.log955 hc
  exact h

def cert956 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1931694621770456,1931694625711120⟩ 4369

theorem trig956 : Contains FixedConstants.scale ⟨14414113173497,14418111859215⟩
    (Real.cos (1000*Real.log (956:ℝ))) ∧
    Contains FixedConstants.scale ⟨281105435070403,281105693280165⟩
      (Real.sin (1000*Real.log (956:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1931694621770456,1931694625711120⟩ cert956 = true := by decide
  have h := FixedTrigCertificate.sound cert956 FixedIntegerLogs.log956 hc
  exact h

def cert958 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1932282867012940,1932282869827704⟩ 4370

theorem trig958 : Contains FixedConstants.scale ⟨-251230900425281,-251229527123408⟩
    (Real.cos (1000*Real.log (958:ℝ))) ∧
    Contains FixedConstants.scale ⟨-126932737404982,-126929762538797⟩
      (Real.sin (1000*Real.log (958:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1932282867012940,1932282869827704⟩ cert958 = true := by decide
  have h := FixedTrigCertificate.sound cert958 FixedIntegerLogs.log958 hc
  exact h

def cert959 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1932576528987106,1932576531801874⟩ 4371

theorem trig959 : Contains FixedConstants.scale ⟨-16786959322616,-16784086586825⟩
    (Real.cos (1000*Real.log (959:ℝ))) ∧
    Contains FixedConstants.scale ⟨-280974147814659,-280973923563559⟩
      (Real.sin (1000*Real.log (959:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1932576528987106,1932576531801874⟩ cert959 = true := by decide
  have h := FixedTrigCertificate.sound cert959 FixedIntegerLogs.log959 hc
  exact h

end F8Direct.FixedTrigs
