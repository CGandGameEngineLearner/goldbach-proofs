import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs18

namespace F8Direct.FixedTrigs
open FixedPoint

def cert865 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1903539129074310,1903539131889080⟩ 4305

theorem trig865 : Contains FixedConstants.scale ⟨-122767885060823,-122764917458979⟩
    (Real.cos (1000*Real.log (865:ℝ))) ∧
    Contains FixedConstants.scale ⟨253290815428370,253292142233144⟩
      (Real.sin (1000*Real.log (865:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1903539129074310,1903539131889080⟩ cert865 = true := by decide
  have h := FixedTrigCertificate.sound cert865 FixedIntegerLogs.log865 hc
  exact h

def cert866 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1903864345697562,1903864348512326⟩ 4306

theorem trig866 : Contains FixedConstants.scale ⟨-281293434700897,-281293277284407⟩
    (Real.cos (1000*Real.log (866:ℝ))) ∧
    Contains FixedConstants.scale ⟨-10111351098868,-10108479432208⟩
      (Real.sin (1000*Real.log (866:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1903864345697562,1903864348512326⟩ cert866 = true := by decide
  have h := FixedTrigCertificate.sound cert866 FixedIntegerLogs.log866 hc
  exact h

def cert868 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1904513652764344,1904513657830912⟩ 4307

theorem trig868 : Contains FixedConstants.scale ⟨196332502509849,196338143762563⟩
    (Real.cos (1000*Real.log (868:ℝ))) ∧
    Contains FixedConstants.scale ⟨-201696323405256,-201692352189167⟩
      (Real.sin (1000*Real.log (868:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1904513652764344,1904513657830912⟩ cert868 = true := by decide
  have h := FixedTrigCertificate.sound cert868 FixedIntegerLogs.log868 hc
  exact h

def cert869 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1904837747176922,1904837749991690⟩ 4308

theorem trig869 : Contains FixedConstants.scale ⟨264162462614018,264163511297293⟩
    (Real.cos (1000*Real.log (869:ℝ))) ∧
    Contains FixedConstants.scale ⟨97189475225388,97192404962465⟩
      (Real.sin (1000*Real.log (869:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1904837747176922,1904837749991690⟩ cert869 = true := by decide
  have h := FixedTrigCertificate.sound cert869 FixedIntegerLogs.log869 hc
  exact h

def cert871 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1905484816360434,1905484819175202⟩ 4310

theorem trig871 : Contains FixedConstants.scale ⟨-248329945967564,-248328509674430⟩
    (Real.cos (1000*Real.log (871:ℝ))) ∧
    Contains FixedConstants.scale ⟨132515514460127,132518499613236⟩
      (Real.sin (1000*Real.log (871:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1905484816360434,1905484819175202⟩ cert871 = true := by decide
  have h := FixedTrigCertificate.sound cert871 FixedIntegerLogs.log871 hc
  exact h

def cert872 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1905807792868030,1905807797934594⟩ 4310

theorem trig872 : Contains FixedConstants.scale ⟨-222837556860260,-222834168811129⟩
    (Real.cos (1000*Real.log (872:ℝ))) ∧
    Contains FixedConstants.scale ⟨-171968852851012,-171963357249558⟩
      (Real.sin (1000*Real.log (872:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1905807792868030,1905807797934594⟩ cert872 = true := by decide
  have h := FixedTrigCertificate.sound cert872 FixedIntegerLogs.log872 hc
  exact h

def cert874 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1906452639023160,1906452642963828⟩ 4312

theorem trig874 : Contains FixedConstants.scale ⟨276227656520827,276228474887241⟩
    (Real.cos (1000*Real.log (874:ℝ))) ∧
    Contains FixedConstants.scale ⟨-54096541266995,-54092519693708⟩
      (Real.sin (1000*Real.log (874:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1906452639023160,1906452642963828⟩ cert874 = true := by decide
  have h := FixedTrigCertificate.sound cert874 FixedIntegerLogs.log874 hc
  exact h

def cert875 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1906774508134487,1906774513144767⟩ 4313

theorem trig875 : Contains FixedConstants.scale ⟨163697870724507,163703265242402⟩
    (Real.cos (1000*Real.log (875:ℝ))) ∧
    Contains FixedConstants.scale ⟨228975024021573,228978191335992⟩
      (Real.sin (1000*Real.log (875:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1906774508134487,1906774513144767⟩ cert875 = true := by decide
  have h := FixedTrigCertificate.sound cert875 FixedIntegerLogs.log875 hc
  exact h

def cert877 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1907417147006900,1907417148695764⟩ 4314

theorem trig877 : Contains FixedConstants.scale ⟨-280294048410976,-280293837350691⟩
    (Real.cos (1000*Real.log (877:ℝ))) ∧
    Contains FixedConstants.scale ⟨-25758748245738,-25757000719847⟩
      (Real.sin (1000*Real.log (877:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1907417147006900,1907417148695764⟩ cert877 = true := by decide
  have h := FixedTrigCertificate.sound cert877 FixedIntegerLogs.log877 hc
  exact h

def cert878 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1907737915682896,1907737918497660⟩ 4315

theorem trig878 : Contains FixedConstants.scale ⟨-93752038870216,-93749113406603⟩
    (Real.cos (1000*Real.log (878:ℝ))) ∧
    Contains FixedConstants.scale ⟨-265403957398414,-265402945295958⟩
      (Real.sin (1000*Real.log (878:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1907737915682896,1907737918497660⟩ cert878 = true := by decide
  have h := FixedTrigCertificate.sound cert878 FixedIntegerLogs.log878 hc
  exact h

def cert880 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1908378357353838,1908378364672206⟩ 4316

theorem trig880 : Contains FixedConstants.scale ⟨262935013313566,262937740660255⟩
    (Real.cos (1000*Real.log (880:ℝ))) ∧
    Contains FixedConstants.scale ⟨100458284230367,100465822444572⟩
      (Real.sin (1000*Real.log (880:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1908378357353838,1908378364672206⟩ cert880 = true := by decide
  have h := FixedTrigCertificate.sound cert880 FixedIntegerLogs.log880 hc
  exact h

def cert881 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1908698036483344,1908698038172208⟩ 4317

theorem trig881 : Contains FixedConstants.scale ⟨19719100392047,19720846937393⟩
    (Real.cos (1000*Real.log (881:ℝ))) ∧
    Contains FixedConstants.scale ⟨280783254656906,280783429369903⟩
      (Real.sin (1000*Real.log (881:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1908698036483344,1908698038172208⟩ cert881 = true := by decide
  have h := FixedTrigCertificate.sound cert881 FixedIntegerLogs.log881 hc
  exact h

def cert883 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1909336302010148,1909336303699012⟩ 4318

theorem trig883 : Contains FixedConstants.scale ⟨-227992438719439,-227991323623696⟩
    (Real.cos (1000*Real.log (883:ℝ))) ∧
    Contains FixedConstants.scale ⟨-165070202210681,-165068344321100⟩
      (Real.sin (1000*Real.log (883:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1909336302010148,1909336303699012⟩ cert883 = true := by decide
  have h := FixedTrigCertificate.sound cert883 FixedIntegerLogs.log883 hc
  exact h

def cert884 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1909654891160872,1909654896227440⟩ 4319

theorem trig884 : Contains FixedConstants.scale ⟨52528112973587,52533265650145⟩
    (Real.cos (1000*Real.log (884:ℝ))) ∧
    Contains FixedConstants.scale ⟨-276530229402430,-276529221971181⟩
      (Real.sin (1000*Real.log (884:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1909654891160872,1909654896227440⟩ cert884 = true := by decide
  have h := FixedTrigCertificate.sound cert884 FixedIntegerLogs.log884 hc
  exact h

def cert886 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1910290994199772,1910290997014536⟩ 4321

theorem trig886 : Contains FixedConstants.scale ⟨180029778762613,180032881261257⟩
    (Real.cos (1000*Real.log (886:ℝ))) ∧
    Contains FixedConstants.scale ⟨216371089864672,216373100802587⟩
      (Real.sin (1000*Real.log (886:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1910290994199772,1910290997014536⟩ cert886 = true := by decide
  have h := FixedTrigCertificate.sound cert886 FixedIntegerLogs.log886 hc
  exact h

def cert887 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1910608507460476,1910608509149340⟩ 4321

theorem trig887 : Contains FixedConstants.scale ⟨-118375904890075,-118374106195849⟩
    (Real.cos (1000*Real.log (887:ℝ))) ∧
    Contains FixedConstants.scale ⟨255372901827021,255373691253760⟩
      (Real.sin (1000*Real.log (887:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1910608507460476,1910608509149340⟩ cert887 = true := by decide
  have h := FixedTrigCertificate.sound cert887 FixedIntegerLogs.log887 hc
  exact h

def cert889 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1911242459815756,1911242462630524⟩ 4323

theorem trig889 : Contains FixedConstants.scale ⟨-123771244330806,-123768275009699⟩
    (Real.cos (1000*Real.log (889:ℝ))) ∧
    Contains FixedConstants.scale ⟨-252803376880564,-252802038909297⟩
      (Real.sin (1000*Real.log (889:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1911242459815756,1911242462630524⟩ cert889 = true := by decide
  have h := FixedTrigCertificate.sound cert889 FixedIntegerLogs.log889 hc
  exact h

def cert890 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1911558901090278,1911558905030946⟩ 4323

theorem trig890 : Contains FixedConstants.scale ⟨174556347718131,174560645226914⟩
    (Real.cos (1000*Real.log (890:ℝ))) ∧
    Contains FixedConstants.scale ⟨-220812339542653,-220809645701611⟩
      (Real.sin (1000*Real.log (890:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1911558901090278,1911558905030946⟩ cert890 = true := by decide
  have h := FixedTrigCertificate.sound cert890 FixedIntegerLogs.log890 hc
  exact h

def cert892 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1912190719476032,1912190723416696⟩ 4325

theorem trig892 : Contains FixedConstants.scale ⟨63614442874734,63618474060906⟩
    (Real.cos (1000*Real.log (892:ℝ))) ∧
    Contains FixedConstants.scale ⟨274191259803165,274192214501247⟩
      (Real.sin (1000*Real.log (892:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1912190719476032,1912190723416696⟩ cert892 = true := by decide
  have h := FixedTrigCertificate.sound cert892 FixedIntegerLogs.log892 hc
  exact h

def cert893 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1912506098198266,1912506101013036⟩ 4326

theorem trig893 : Contains FixedConstants.scale ⟨-219163717000473,-219161750241390⟩
    (Real.cos (1000*Real.log (893:ℝ))) ∧
    Contains FixedConstants.scale ⟨176621950306038,176625042254346⟩
      (Real.sin (1000*Real.log (893:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1912506098198266,1912506101013036⟩ cert893 = true := by decide
  have h := FixedTrigCertificate.sound cert893 FixedIntegerLogs.log893 hc
  exact h

def cert895 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1913135796401680,1913135799216448⟩ 4327

theorem trig895 : Contains FixedConstants.scale ⟨-3375609878172,-3372738745594⟩
    (Real.cos (1000*Real.log (895:ℝ))) ∧
    Contains FixedConstants.scale ⟨-281454797083943,-281454707046150⟩
      (Real.sin (1000*Real.log (895:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1913135796401680,1913135799216448⟩ cert895 = true := by decide
  have h := FixedTrigCertificate.sound cert895 FixedIntegerLogs.log895 hc
  exact h

def cert896 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1913450114631238,1913450124201402⟩ 4328

theorem trig896 : Contains FixedConstants.scale ⟨251448490568458,251453008001349⟩
    (Real.cos (1000*Real.log (896:ℝ))) ∧
    Contains FixedConstants.scale ⟨-126498795328468,-126488818581310⟩
      (Real.sin (1000*Real.log (896:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1913450114631238,1913450124201402⟩ cert896 = true := by decide
  have h := FixedTrigCertificate.sound cert896 FixedIntegerLogs.log896 hc
  exact h

def cert898 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1914077710190256,1914077713005020⟩ 4329

theorem trig898 : Contains FixedConstants.scale ⟨-53925832398097,-53922943871678⟩
    (Real.cos (1000*Real.log (898:ℝ))) ∧
    Contains FixedConstants.scale ⟨276261031316830,276261630215214⟩
      (Real.sin (1000*Real.log (898:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1914077710190256,1914077713005020⟩ cert898 = true := by decide
  have h := FixedTrigCertificate.sound cert898 FixedIntegerLogs.log898 hc
  exact h

def cert899 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1914390982316868,1914390985131636⟩ 4330

theorem trig899 : Contains FixedConstants.scale ⟨-271645324449545,-271644522059726⟩
    (Real.cos (1000*Real.log (899:ℝ))) ∧
    Contains FixedConstants.scale ⟨73735907405214,73738811545954⟩
      (Real.sin (1000*Real.log (899:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1914390982316868,1914390985131636⟩ cert899 = true := by decide
  have h := FixedTrigCertificate.sound cert899 FixedIntegerLogs.log899 hc
  exact h

def cert901 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1915016482522524,1915016485337292⟩ 4331

theorem trig901 : Contains FixedConstants.scale ⟨106065340846669,106068282467352⟩
    (Real.cos (1000*Real.log (901:ℝ))) ∧
    Contains FixedConstants.scale ⟨-260726470124678,-260725326230203⟩
      (Real.sin (1000*Real.log (901:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1915016482522524,1915016485337292⟩ cert901 = true := by decide
  have h := FixedTrigCertificate.sound cert901 FixedIntegerLogs.log901 hc
  exact h

def cert902 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1915328711596436,1915328715537104⟩ 4332

theorem trig902 : Contains FixedConstants.scale ⟨280679984592930,280680337098624⟩
    (Real.cos (1000*Real.log (902:ℝ))) ∧
    Contains FixedConstants.scale ⟨-21139876721616,-21135876044498⟩
      (Real.sin (1000*Real.log (902:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1915328711596436,1915328715537104⟩ cert902 = true := by decide
  have h := FixedTrigCertificate.sound cert902 FixedIntegerLogs.log902 hc
  exact h

def cert904 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1915952133150290,1915952138216854⟩ 4333

theorem trig904 : Contains FixedConstants.scale ⟨-151629251142716,-151623850551514⟩
    (Real.cos (1000*Real.log (904:ℝ))) ∧
    Contains FixedConstants.scale ⟨237143110094600,237146049477851⟩
      (Real.sin (1000*Real.log (904:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1915952133150290,1915952138216854⟩ cert904 = true := by decide
  have h := FixedTrigCertificate.sound cert904 FixedIntegerLogs.log904 hc
  exact h

def cert905 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1916263328316952,1916263331131720⟩ 4334

theorem trig905 : Contains FixedConstants.scale ⟨-279964126398111,-279963778314468⟩
    (Real.cos (1000*Real.log (905:ℝ))) ∧
    Contains FixedConstants.scale ⟨-29127850352415,-29124974243244⟩
      (Real.sin (1000*Real.log (905:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1916263328316952,1916263331131720⟩ cert905 = true := by decide
  have h := FixedTrigCertificate.sound cert905 FixedIntegerLogs.log905 hc
  exact h

def cert907 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1916884686691750,1916884688380614⟩ 4335

theorem trig907 : Contains FixedConstants.scale ⟨189871832174982,189873735913356⟩
    (Real.cos (1000*Real.log (907:ℝ))) ∧
    Contains FixedConstants.scale ⟨-207790186998000,-207788879267721⟩
      (Real.sin (1000*Real.log (907:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1916884686691750,1916884688380614⟩ cert907 = true := by decide
  have h := FixedTrigCertificate.sound cert907 FixedIntegerLogs.log907 hc
  exact h

def cert908 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1917194850860828,1917194854801492⟩ 4336

theorem trig908 : Contains FixedConstants.scale ⟨271163482551610,271164608775676⟩
    (Real.cos (1000*Real.log (908:ℝ))) ∧
    Contains FixedConstants.scale ⟨75484551194493,75488596748974⟩
      (Real.sin (1000*Real.log (908:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1917194850860828,1917194854801492⟩ cert908 = true := by decide
  have h := FixedTrigCertificate.sound cert908 FixedIntegerLogs.log908 hc
  exact h

def cert910 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1917814157427152,1917814162493724⟩ 4338

theorem trig910 : Contains FixedConstants.scale ⟨-220651306970544,-220647854850782⟩
    (Real.cos (1000*Real.log (910:ℝ))) ∧
    Contains FixedConstants.scale ⟨174759728212920,174765238587526⟩
      (Real.sin (1000*Real.log (910:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1917814157427152,1917814162493724⟩ cert910 = true := by decide
  have h := FixedTrigCertificate.sound cert910 FixedIntegerLogs.log910 hc
  exact h

def cert911 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1918123302449356,1918123304138220⟩ 4338

theorem trig911 : Contains FixedConstants.scale ⟨-256035222273498,-256034442347145⟩
    (Real.cos (1000*Real.log (911:ℝ))) ∧
    Contains FixedConstants.scale ⟨-116938177420734,-116936380117059⟩
      (Real.sin (1000*Real.log (911:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1918123302449356,1918123304138220⟩ cert911 = true := by decide
  have h := FixedTrigCertificate.sound cert911 FixedIntegerLogs.log911 hc
  exact h

end F8Direct.FixedTrigs
