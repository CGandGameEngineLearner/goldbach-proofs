import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs14

namespace F8Direct.FixedTrigs
open FixedPoint

def cert673 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1832893364185349,1832893365817917⟩ 4146

theorem trig673 : Contains FixedConstants.scale ⟨-200847686770494,-200846361929166⟩
    (Real.cos (1000*Real.log (673:ℝ))) ∧
    Contains FixedConstants.scale ⟨197201094296278,197202952123232⟩
      (Real.sin (1000*Real.log (673:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1832893364185349,1832893365817917⟩ cert673 = true := by decide
  have h := FixedTrigCertificate.sound cert673 FixedIntegerLogs.log673 hc
  exact h

def cert674 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1833311292395095,1833311295153563⟩ 4146

theorem trig674 : Contains FixedConstants.scale ⟨-213728545690922,-213726533541218⟩
    (Real.cos (1000*Real.log (674:ℝ))) ∧
    Contains FixedConstants.scale ⟨-183164574485235,-183161523051585⟩
      (Real.sin (1000*Real.log (674:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1833311292395095,1833311295153563⟩ cert674 = true := by decide
  have h := FixedTrigCertificate.sound cert674 FixedIntegerLogs.log674 hc
  exact h

def cert676 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1834145291781834,1834145296848402⟩ 4148

theorem trig676 : Contains FixedConstants.scale ⟨242869682686324,242872424408088⟩
    (Real.cos (1000*Real.log (676:ℝ))) ∧
    Contains FixedConstants.scale ⟨142271047196714,142276410534991⟩
      (Real.sin (1000*Real.log (676:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1834145291781834,1834145296848402⟩ cert676 = true := by decide
  have h := FixedTrigCertificate.sound cert676 FixedIntegerLogs.log676 hc
  exact h

def cert677 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1834561368928495,1834561370561063⟩ 4149

theorem trig677 : Contains FixedConstants.scale ⟨-119207459902903,-119205718501803⟩
    (Real.cos (1000*Real.log (677:ℝ))) ∧
    Contains FixedConstants.scale ⟨254985794106323,254986564418002⟩
      (Real.sin (1000*Real.log (677:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1834561368928495,1834561370561063⟩ cert677 = true := by decide
  have h := FixedTrigCertificate.sound cert677 FixedIntegerLogs.log677 hc
  exact h

def cert679 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1835391678605270,1835391681420038⟩ 4151

theorem trig679 : Contains FixedConstants.scale ⟨68429093016733,68431992459003⟩
    (Real.cos (1000*Real.log (679:ℝ))) ∧
    Contains FixedConstants.scale ⟨-273030451477151,-273029703937975⟩
      (Real.sin (1000*Real.log (679:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1835391678605270,1835391681420038⟩ cert679 = true := by decide
  have h := FixedTrigCertificate.sound cert679 FixedIntegerLogs.log679 hc
  exact h

def cert680 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1835805915395975,1835805921532147⟩ 4152

theorem trig680 : Contains FixedConstants.scale ⟨278461437440832,278462392375362⟩
    (Real.cos (1000*Real.log (680:ℝ))) ∧
    Contains FixedConstants.scale ⟨41071513304662,41077727731429⟩
      (Real.sin (1000*Real.log (680:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1835805915395975,1835805921532147⟩ cert680 = true := by decide
  have h := FixedTrigCertificate.sound cert680 FixedIntegerLogs.log680 hc
  exact h

def cert682 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1836632569014712,1836632572955380⟩ 4154

theorem trig682 : Contains FixedConstants.scale ⟨-280997172249647,-280996886278058⟩
    (Real.cos (1000*Real.log (682:ℝ))) ∧
    Contains FixedConstants.scale ⟨16394099184083,16398098380601⟩
      (Real.sin (1000*Real.log (682:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1836632569014712,1836632572955380⟩ cert682 = true := by decide
  have h := FixedTrigCertificate.sound cert682 FixedIntegerLogs.log682 hc
  exact h

def cert683 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1837044987785438,1837044989474302⟩ 4155

theorem trig683 : Contains FixedConstants.scale ⟨-45922285928773,-45920533198162⟩
    (Real.cos (1000*Real.log (683:ℝ))) ∧
    Contains FixedConstants.scale ⟨-277703941546342,-277703608482532⟩
      (Real.sin (1000*Real.log (683:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1837044987785438,1837044989474302⟩ cert683 = true := by decide
  have h := FixedTrigCertificate.sound cert683 FixedIntegerLogs.log683 hc
  exact h

def cert685 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1837868014049123,1837868016807595⟩ 4157

theorem trig685 : Contains FixedConstants.scale ⟨104793339449843,104796221617200⟩
    (Real.cos (1000*Real.log (685:ℝ))) ∧
    Contains FixedConstants.scale ⟨261239213851332,261240322544711⟩
      (Real.sin (1000*Real.log (685:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1837868014049123,1837868016807595⟩ cert685 = true := by decide
  have h := FixedTrigCertificate.sound cert685 FixedIntegerLogs.log685 hc
  exact h

def cert686 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1838278625624774,1838278630691346⟩ 4158

theorem trig686 : Contains FixedConstants.scale ⟨-247890854996451,-247888297939708⟩
    (Real.cos (1000*Real.log (686:ℝ))) ∧
    Contains FixedConstants.scale ⟨133334952656026,133340283697328⟩
      (Real.sin (1000*Real.log (686:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1838278625624774,1838278630691346⟩ cert686 = true := by decide
  have h := FixedTrigCertificate.sound cert686 FixedIntegerLogs.log686 hc
  exact h

def cert688 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1839098057915894,1839098064108358⟩ 4160

theorem trig688 : Contains FixedConstants.scale ⟨210890240845231,210894783170572⟩
    (Real.cos (1000*Real.log (688:ℝ))) ∧
    Contains FixedConstants.scale ⟨-186423659039525,-186416855117750⟩
      (Real.sin (1000*Real.log (688:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1839098057915894,1839098064108358⟩ cert688 = true := by decide
  have h := FixedTrigCertificate.sound cert688 FixedIntegerLogs.log688 hc
  exact h

def cert689 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1839506883143486,1839506885958254⟩ 4160

theorem trig689 : Contains FixedConstants.scale ⟨210018565466533,210020674071442⟩
    (Real.cos (1000*Real.log (689:ℝ))) ∧
    Contains FixedConstants.scale ⟨187401540308606,187404667073696⟩
      (Real.sin (1000*Real.log (689:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1839506883143486,1839506885958254⟩ cert689 = true := by decide
  have h := FixedTrigCertificate.sound cert689 FixedIntegerLogs.log689 hc
  exact h

def cert691 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1840322753800324,1840322755489188⟩ 4162

theorem trig691 : Contains FixedConstants.scale ⟨-248947116186455,-248946239800633⟩
    (Real.cos (1000*Real.log (691:ℝ))) ∧
    Contains FixedConstants.scale ⟨-131354299932082,-131352487634212⟩
      (Real.sin (1000*Real.log (691:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1840322753800324,1840322755489188⟩ cert691 = true := by decide
  have h := FixedTrigCertificate.sound cert691 FixedIntegerLogs.log691 hc
  exact h

def cert692 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1840729802602078,1840729806542744⟩ 4163

theorem trig692 : Contains FixedConstants.scale ⟨99377492369295,99381575410424⟩
    (Real.cos (1000*Real.log (692:ℝ))) ∧
    Contains FixedConstants.scale ⟨-263348172718151,-263346694377009⟩
      (Real.sin (1000*Real.log (692:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1840729802602078,1840729806542744⟩ cert692 = true := by decide
  have h := FixedTrigCertificate.sound cert692 FixedIntegerLogs.log692 hc
  exact h

def cert694 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1841542141321844,1841542144136610⟩ 4165

theorem trig694 : Contains FixedConstants.scale ⟨-29574662093556,-29571785829866⟩
    (Real.cos (1000*Real.log (694:ℝ))) ∧
    Contains FixedConstants.scale ⟨279916930971970,279917283548039⟩
      (Real.sin (1000*Real.log (694:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1841542141321844,1841542144136610⟩ cert694 = true := by decide
  have h := FixedTrigCertificate.sound cert694 FixedIntegerLogs.log694 hc
  exact h

def cert695 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1841947432942081,1841947435700553⟩ 4166

theorem trig695 : Contains FixedConstants.scale ⟨-281382437359289,-281382310304238⟩
    (Real.cos (1000*Real.log (695:ℝ))) ∧
    Contains FixedConstants.scale ⟨7218163723261,7220978794873⟩
      (Real.sin (1000*Real.log (695:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1841947432942081,1841947435700553⟩ cert695 = true := by decide
  have h := FixedTrigCertificate.sound cert695 FixedIntegerLogs.log695 hc
  exact h

def cert697 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1842756269638573,1842756272397045⟩ 4168

theorem trig697 : Contains FixedConstants.scale ⟨269423270080147,269424136498734⟩
    (Real.cos (1000*Real.log (697:ℝ))) ∧
    Contains FixedConstants.scale ⟨-81481674095487,-81478819503119⟩
      (Real.sin (1000*Real.log (697:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1842756269638573,1842756272397045⟩ cert697 = true := by decide
  have h := FixedTrigCertificate.sound cert697 FixedIntegerLogs.log697 hc
  exact h

def cert698 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1843159818050638,1843159820865402⟩ 4169

theorem trig698 : Contains FixedConstants.scale ⟨117537669840428,117540628771019⟩
    (Real.cos (1000*Real.log (698:ℝ))) ∧
    Contains FixedConstants.scale ⟨255758453140239,255759722106309⟩
      (Real.sin (1000*Real.log (698:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1843159818050638,1843159820865402⟩ cert698 = true := by decide
  have h := FixedTrigCertificate.sound cert698 FixedIntegerLogs.log698 hc
  exact h

def cert700 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1843965181662255,1843965187798431⟩ 4171

theorem trig700 : Contains FixedConstants.scale ⟨-183722343278221,-183715620364412⟩
    (Real.cos (1000*Real.log (700:ℝ))) ∧
    Contains FixedConstants.scale ⟨-213252063549403,-213247640447787⟩
      (Real.sin (1000*Real.log (700:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1843965181662255,1843965187798431⟩ cert700 = true := by decide
  have h := FixedTrigCertificate.sound cert700 FixedIntegerLogs.log700 hc
  exact h

def cert701 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1844367004064328,1844367005753192⟩ 4171

theorem trig701 : Contains FixedConstants.scale ⟨184838024981742,184839918361461⟩
    (Real.cos (1000*Real.log (701:ℝ))) ∧
    Contains FixedConstants.scale ⟨-212280444882050,-212279177784557⟩
      (Real.sin (1000*Real.log (701:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1844367004064328,1844367005753192⟩ cert701 = true := by decide
  have h := FixedTrigCertificate.sound cert701 FixedIntegerLogs.log701 hc
  exact h

def cert703 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1845168927067607,1845168929826081⟩ 4173

theorem trig703 : Contains FixedConstants.scale ⟨-115756777335322,-115753879238213⟩
    (Real.cos (1000*Real.log (703:ℝ))) ∧
    Contains FixedConstants.scale ⟨256570754502971,256571980000292⟩
      (Real.sin (1000*Real.log (703:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1845168927067607,1845168929826081⟩ cert703 = true := by decide
  have h := FixedTrigCertificate.sound cert703 FixedIntegerLogs.log703 hc
  exact h

def cert704 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1845569030881606,1845569039325870⟩ 4174

theorem trig704 : Contains FixedConstants.scale ⟨-270938884858609,-270936510676155⟩
    (Real.cos (1000*Real.log (704:ℝ))) ∧
    Contains FixedConstants.scale ⟨-76299299573252,-76290692574890⟩
      (Real.sin (1000*Real.log (704:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1845569030881606,1845569039325870⟩ cert704 = true := by decide
  have h := FixedTrigCertificate.sound cert704 FixedIntegerLogs.log704 hc
  exact h

def cert706 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1846367544802868,1846367547617632⟩ 4176

theorem trig706 : Contains FixedConstants.scale ⟨281346360463590,281346501829772⟩
    (Real.cos (1000*Real.log (706:ℝ))) ∧
    Contains FixedConstants.scale ⟨-8507209860719,-8504338371094⟩
      (Real.sin (1000*Real.log (706:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1846367544802868,1846367547617632⟩ cert706 = true := by decide
  have h := FixedTrigCertificate.sound cert706 FixedIntegerLogs.log706 hc
  exact h

def cert707 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1846765952467564,1846765955282332⟩ 4177

theorem trig707 : Contains FixedConstants.scale ⟨51938447551779,51941334803408⟩
    (Real.cos (1000*Real.log (707:ℝ))) ∧
    Contains FixedConstants.scale ⟨276641013095407,276641591788538⟩
      (Real.sin (1000*Real.log (707:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1846765952467564,1846765955282332⟩ cert707 = true := by decide
  have h := FixedTrigCertificate.sound cert707 FixedIntegerLogs.log707 hc
  exact h

def cert709 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1847561080622622,1847561082311486⟩ 4179

theorem trig709 : Contains FixedConstants.scale ⟨-135520689645710,-135518872558292⟩
    (Real.cos (1000*Real.log (709:ℝ))) ∧
    Contains FixedConstants.scale ⟨-246703819795275,-246702914993739⟩
      (Real.sin (1000*Real.log (709:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1847561080622622,1847561082311486⟩ cert709 = true := by decide
  have h := FixedTrigCertificate.sound cert709 FixedIntegerLogs.log709 hc
  exact h

def cert710 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1847957802592185,1847957806476557⟩ 4180

theorem trig710 : Contains FixedConstants.scale ⟨221725836414643,221728472064760⟩
    (Real.cos (1000*Real.log (710:ℝ))) ∧
    Contains FixedConstants.scale ⟨-173395403670566,-173391171499480⟩
      (Real.sin (1000*Real.log (710:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1847957802592185,1847957806476557⟩ cert710 = true := by decide
  have h := FixedTrigCertificate.sound cert710 FixedIntegerLogs.log710 hc
  exact h

def cert712 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1848749574618046,1848749579684610⟩ 4181

theorem trig712 : Contains FixedConstants.scale ⟨-153897107466188,-153891697271650⟩
    (Real.cos (1000*Real.log (712:ℝ))) ∧
    Contains FixedConstants.scale ⟨235677685337594,235680673396098⟩
      (Real.sin (1000*Real.log (712:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1848749574618046,1848749579684610⟩ cert712 = true := by decide
  have h := FixedTrigCertificate.sound cert712 FixedIntegerLogs.log712 hc
  exact h

def cert713 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1849144628401266,1849144631216034⟩ 4182

theorem trig713 : Contains FixedConstants.scale ⟨-258014398787962,-258013185018987⟩
    (Real.cos (1000*Real.log (713:ℝ))) ∧
    Contains FixedConstants.scale ⟨-112505011941238,-112502060887216⟩
      (Real.sin (1000*Real.log (713:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1849144628401266,1849144631216034⟩ cert713 = true := by decide
  have h := FixedTrigCertificate.sound cert713 FixedIntegerLogs.log713 hc
  exact h

def cert715 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1849933073677520,1849933077618192⟩ 4184

theorem trig715 : Contains FixedConstants.scale ⟨280771400393208,280771735338846⟩
    (Real.cos (1000*Real.log (715:ℝ))) ∧
    Contains FixedConstants.scale ⟨19884909850436,19888910104310⟩
      (Real.sin (1000*Real.log (715:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1849933073677520,1849933077618192⟩ cert715 = true := by decide
  have h := FixedTrigCertificate.sound cert715 FixedIntegerLogs.log715 hc
  exact h

def cert716 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1850326469929448,1850326473870112⟩ 4185

theorem trig716 : Contains FixedConstants.scale ⟨28787678213645,28791682073332⟩
    (Real.cos (1000*Real.log (716:ℝ))) ∧
    Contains FixedConstants.scale ⟨279998550017501,279999010075916⟩
      (Real.sin (1000*Real.log (716:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1850326469929448,1850326473870112⟩ cert716 = true := by decide
  have h := FixedTrigCertificate.sound cert716 FixedIntegerLogs.log716 hc
  exact h

def cert718 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1851111617379326,1851111620194090⟩ 4187

theorem trig718 : Contains FixedConstants.scale ⟨-123610941803474,-123607972762862⟩
    (Real.cos (1000*Real.log (718:ℝ))) ∧
    Contains FixedConstants.scale ⟨-252881795497228,-252880459313444⟩
      (Real.sin (1000*Real.log (718:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1851111617379326,1851111620194090⟩ cert718 = true := by decide
  have h := FixedTrigCertificate.sound cert718 FixedIntegerLogs.log718 hc
  exact h

def cert719 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1851503371626214,1851503373315078⟩ 4188

theorem trig719 : Contains FixedConstants.scale ⟨226830687545216,226831814484497⟩
    (Real.cos (1000*Real.log (719:ℝ))) ∧
    Contains FixedConstants.scale ⟨-166661502833085,-166659642361240⟩
      (Real.sin (1000*Real.log (719:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1851503371626214,1851503373315078⟩ cert719 = true := by decide
  have h := FixedTrigCertificate.sound cert719 FixedIntegerLogs.log719 hc
  exact h

end F8Direct.FixedTrigs
