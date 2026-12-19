import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs12

namespace F8Direct.FixedTrigs
open FixedPoint

def cert577 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1789573503073505,1789573504706073⟩ 4048

theorem trig577 : Contains FixedConstants.scale ⟨207619651658215,207620919134144⟩
    (Real.cos (1000*Real.log (577:ℝ))) ∧
    Contains FixedConstants.scale ⟨-190058758021718,-190056915486170⟩
      (Real.sin (1000*Real.log (577:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1789573503073505,1789573504706073⟩ cert577 = true := by decide
  have h := FixedTrigCertificate.sound cert577 FixedIntegerLogs.log577 hc
  exact h

def cert578 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1790060904626463,1790060908510835⟩ 4049

theorem trig578 : Contains FixedConstants.scale ⟨154360887583635,154365050085392⟩
    (Real.cos (1000*Real.log (578:ℝ))) ∧
    Contains FixedConstants.scale ⟨235371392510832,235373704234914⟩
      (Real.sin (1000*Real.log (578:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1790060904626463,1790060908510835⟩ cert578 = true := by decide
  have h := FixedTrigCertificate.sound cert578 FixedIntegerLogs.log578 hc
  exact h

def cert580 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1791033184742547,1791033189752819⟩ 4051

theorem trig580 : Contains FixedConstants.scale ⟨-74488228252454,-74483101574127⟩
    (Real.cos (1000*Real.log (580:ℝ))) ∧
    Contains FixedConstants.scale ⟨-271441389153098,-271439991005745⟩
      (Real.sin (1000*Real.log (580:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1791033184742547,1791033189752819⟩ cert580 = true := by decide
  have h := FixedTrigCertificate.sound cert580 FixedIntegerLogs.log580 hc
  exact h

def cert581 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1791518069669059,1791518072427531⟩ 4052

theorem trig581 : Contains FixedConstants.scale ⟨279584471911912,279584848077901⟩
    (Real.cos (1000*Real.log (581:ℝ))) ∧
    Contains FixedConstants.scale ⟨-32567963993607,-32565143038425⟩
      (Real.sin (1000*Real.log (581:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1791518069669059,1791518072427531⟩ cert581 = true := by decide
  have h := FixedTrigCertificate.sound cert581 FixedIntegerLogs.log581 hc
  exact h

def cert583 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1792485338566940,1792485341381708⟩ 4054

theorem trig583 : Contains FixedConstants.scale ⟨-276984048853332,-276983489057737⟩
    (Real.cos (1000*Real.log (583:ℝ))) ∧
    Contains FixedConstants.scale ⟨-50082919141531,-50080033041691⟩
      (Real.sin (1000*Real.log (583:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1792485338566940,1792485341381708⟩ cert583 = true := by decide
  have h := FixedTrigCertificate.sound cert583 FixedIntegerLogs.log583 hc
  exact h

def cert584 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1792967728280023,1792967733290291⟩ 4055

theorem trig584 : Contains FixedConstants.scale ⟨89041565347137,89046718876466⟩
    (Real.cos (1000*Real.log (584:ℝ))) ∧
    Contains FixedConstants.scale ⟨-267020128324219,-267018459287169⟩
      (Real.sin (1000*Real.log (584:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1792967728280023,1792967733290291⟩ cert584 = true := by decide
  have h := FixedTrigCertificate.sound cert584 FixedIntegerLogs.log584 hc
  exact h

def cert586 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1793930037955917,1793930040714385⟩ 4057

theorem trig586 : Contains FixedConstants.scale ⟨-158723156220144,-158720173461031⟩
    (Real.cos (1000*Real.log (586:ℝ))) ∧
    Contains FixedConstants.scale ⟨232454723487662,232456432950631⟩
      (Real.sin (1000*Real.log (586:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1793930037955917,1793930040714385⟩ cert586 = true := by decide
  have h := FixedTrigCertificate.sound cert586 FixedIntegerLogs.log586 hc
  exact h

def cert587 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1794409961869081,1794409963501649⟩ 4058

theorem trig587 : Contains FixedConstants.scale ⟨-209123166718081,-209121912255833⟩
    (Real.cos (1000*Real.log (587:ℝ))) ∧
    Contains FixedConstants.scale ⟨-188404548885344,-188402709711576⟩
      (Real.sin (1000*Real.log (587:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1794409961869081,1794409963501649⟩ cert587 = true := by decide
  have h := FixedTrigCertificate.sound cert587 FixedIntegerLogs.log587 hc
  exact h

def cert589 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1795367360109129,1795367362867601⟩ 4061

theorem trig589 : Contains FixedConstants.scale ⟨153711490294065,153714461077861⟩
    (Real.cos (1000*Real.log (589:ℝ))) ∧
    Contains FixedConstants.scale ⟨235796723101313,235798373458364⟩
      (Real.sin (1000*Real.log (589:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1795367360109129,1795367362867601⟩ cert589 = true := by decide
  have h := FixedTrigCertificate.sound cert589 FixedIntegerLogs.log589 hc
  exact h

def cert590 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1795844840537189,1795844844421561⟩ 4062

theorem trig590 : Contains FixedConstants.scale ⟨-253191334181643,-253189521391933⟩
    (Real.cos (1000*Real.log (590:ℝ))) ∧
    Contains FixedConstants.scale ⟨122972634197006,122976708574435⟩
      (Real.sin (1000*Real.log (590:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1795844840537189,1795844844421561⟩ cert590 = true := by decide
  have h := FixedTrigCertificate.sound cert590 FixedIntegerLogs.log590 hc
  exact h

def cert592 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1796797378312607,1796797384448777⟩ 4064

theorem trig592 : Contains FixedConstants.scale ⟨275311825437109,275313168109118⟩
    (Real.cos (1000*Real.log (592:ℝ))) ∧
    Contains FixedConstants.scale ⟨-58579493051727,-58573255540654⟩
      (Real.sin (1000*Real.log (592:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1796797378312607,1796797384448777⟩ cert592 = true := by decide
  have h := FixedTrigCertificate.sound cert592 FixedIntegerLogs.log592 hc
  exact h

def cert593 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1797272443929011,1797272445561579⟩ 4065

theorem trig593 : Contains FixedConstants.scale ⟨26045966400348,26047657603032⟩
    (Real.cos (1000*Real.log (593:ℝ))) ∧
    Contains FixedConstants.scale ⟨280267136708995,280267344293380⟩
      (Real.sin (1000*Real.log (593:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1797272443929011,1797272445561579⟩ cert593 = true := by decide
  have h := FixedTrigCertificate.sound cert593 FixedIntegerLogs.log593 hc
  exact h

def cert595 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1798220170892743,1798220174777119⟩ 4067

theorem trig595 : Contains FixedConstants.scale ⟨37252628691369,37256580782284⟩
    (Real.cos (1000*Real.log (595:ℝ))) ∧
    Contains FixedConstants.scale ⟨-278998954304231,-278998382379160⟩
      (Real.sin (1000*Real.log (595:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1798220170892743,1798220174777119⟩ cert595 = true := by decide
  have h := FixedTrigCertificate.sound cert595 FixedIntegerLogs.log595 hc
  exact h

def cert596 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1798692840989919,1798692844874287⟩ 4068

theorem trig596 : Contains FixedConstants.scale ⟨273325703156490,273326696407810⟩
    (Real.cos (1000*Real.log (596:ℝ))) ∧
    Contains FixedConstants.scale ⟨67236028472448,67240006914003⟩
      (Real.sin (1000*Real.log (596:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1798692840989919,1798692844874287⟩ cert596 = true := by decide
  have h := FixedTrigCertificate.sound cert596 FixedIntegerLogs.log596 hc
  exact h

def cert598 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1799635806591842,1799635810532510⟩ 4070

theorem trig598 : Contains FixedConstants.scale ⟨-253490484580083,-253488655949142⟩
    (Real.cos (1000*Real.log (598:ℝ))) ∧
    Contains FixedConstants.scale ⟨-122358921900833,-122354790763619⟩
      (Real.sin (1000*Real.log (598:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1799635806591842,1799635810532510⟩ cert598 = true := by decide
  have h := FixedTrigCertificate.sound cert598 FixedIntegerLogs.log598 hc
  exact h

def cert599 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1800106108566211,1800106110198779⟩ 4071

theorem trig599 : Contains FixedConstants.scale ⟨147062904992471,147064677343601⟩
    (Real.cos (1000*Real.log (599:ℝ))) ∧
    Contains FixedConstants.scale ⟨-240001318550537,-240000364519644⟩
      (Real.sin (1000*Real.log (599:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1800106108566211,1800106110198779⟩ cert599 = true := by decide
  have h := FixedTrigCertificate.sound cert599 FixedIntegerLogs.log599 hc
  exact h

def cert601 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1801044359357333,1801044360989901⟩ 4073

theorem trig601 : Contains FixedConstants.scale ⟨-190106734487042,-190104891853015⟩
    (Real.cos (1000*Real.log (601:ℝ))) ∧
    Contains FixedConstants.scale ⟨207575723164577,207576991019389⟩
      (Real.sin (1000*Real.log (601:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1801044359357333,1801044360989901⟩ cert601 = true := by decide
  have h := FixedTrigCertificate.sound cert601 FixedIntegerLogs.log601 hc
  exact h

def cert602 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1801512313412662,1801512317353330⟩ 4075

theorem trig602 : Contains FixedConstants.scale ⟨-189295091552176,-189290727431421⟩
    (Real.cos (1000*Real.log (602:ℝ))) ∧
    Contains FixedConstants.scale ⟨-208319409263905,-208316443995035⟩
      (Real.sin (1000*Real.log (602:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1801512313412662,1801512317353330⟩ cert602 = true := by decide
  have h := FixedTrigCertificate.sound cert602 FixedIntegerLogs.log602 hc
  exact h

def cert604 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1802445896280873,1802445900165241⟩ 4077

theorem trig604 : Contains FixedConstants.scale ⟨150091764859255,150095913573974⟩
    (Real.cos (1000*Real.log (604:ℝ))) ∧
    Contains FixedConstants.scale ⟨238116501536137,238118743110721⟩
      (Real.sin (1000*Real.log (604:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1802445896280873,1802445900165241⟩ cert604 = true := by decide
  have h := FixedTrigCertificate.sound cert604 FixedIntegerLogs.log604 hc
  exact h

def cert605 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1802911529100974,1802911533041646⟩ 4078

theorem trig605 : Contains FixedConstants.scale ⟨-249802557904072,-249800613897811⟩
    (Real.cos (1000*Real.log (605:ℝ))) ∧
    Contains FixedConstants.scale ⟨129718125040420,129722274415612⟩
      (Real.sin (1000*Real.log (605:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1802911529100974,1802911533041646⟩ cert605 = true := by decide
  have h := FixedTrigCertificate.sound cert605 FixedIntegerLogs.log605 hc
  exact h

def cert607 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1803840491391153,1803840493023721⟩ 4080

theorem trig607 : Contains FixedConstants.scale ⟨267166039478348,267166618573922⟩
    (Real.cos (1000*Real.log (607:ℝ))) ∧
    Contains FixedConstants.scale ⟨-88602862658002,-88601145748311⟩
      (Real.sin (1000*Real.log (607:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1803840491391153,1803840493023721⟩ cert607 = true := by decide
  have h := FixedTrigCertificate.sound cert607 FixedIntegerLogs.log607 hc
  exact h

def cert608 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1804303821976023,1804303829238091⟩ 4081

theorem trig608 : Contains FixedConstants.scale ⟨68250098196030,68257489387255⟩
    (Real.cos (1000*Real.log (608:ℝ))) ∧
    Contains FixedConstants.scale ⟨273073398641365,273075233636282⟩
      (Real.sin (1000*Real.log (608:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1804303821976023,1804303829238091⟩ cert608 = true := by decide
  have h := FixedTrigCertificate.sound cert608 FixedIntegerLogs.log608 hc
  exact h

def cert610 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1805228208655625,1805228212539997⟩ 4083

theorem trig610 : Contains FixedConstants.scale ⟨-28787309565064,-28783362098034⟩
    (Real.cos (1000*Real.log (610:ℝ))) ∧
    Contains FixedConstants.scale ⟨-279999453813401,-279998999582976⟩
      (Real.sin (1000*Real.log (610:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1805228208655625,1805228212539997⟩ cert610 = true := by decide
  have h := FixedTrigCertificate.sound cert610 FixedIntegerLogs.log610 hc
  exact h

def cert611 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1805689265766948,1805689268581718⟩ 4084

theorem trig611 : Contains FixedConstants.scale ⟨281300146319103,281300301805195⟩
    (Real.cos (1000*Real.log (611:ℝ))) ∧
    Contains FixedConstants.scale ⟨-9918413936626,-9915542286977⟩
      (Real.sin (1000*Real.log (611:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1805689265766948,1805689268581718⟩ cert611 = true := by decide
  have h := FixedTrigCertificate.sound cert611 FixedIntegerLogs.log611 hc
  exact h

def cert613 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1806609120041249,1806609121673817⟩ 4086

theorem trig613 : Contains FixedConstants.scale ⟨-280306733683329,-280306528588306⟩
    (Real.cos (1000*Real.log (613:ℝ))) ∧
    Contains FixedConstants.scale ⟨-25620272857535,-25618581731169⟩
      (Real.sin (1000*Real.log (613:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1806609120041249,1806609121673817⟩ cert613 = true := by decide
  have h := FixedTrigCertificate.sound cert613 FixedIntegerLogs.log613 hc
  exact h

def cert614 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1807067921497909,1807067924256377⟩ 4087

theorem trig614 : Contains FixedConstants.scale ⟨42156450447049,42159275615121⟩
    (Real.cos (1000*Real.log (614:ℝ))) ∧
    Contains FixedConstants.scale ⟨-278300212320957,-278299741315560⟩
      (Real.sin (1000*Real.log (614:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1807067921497909,1807067924256377⟩ cert614 = true := by decide
  have h := FixedTrigCertificate.sound cert614 FixedIntegerLogs.log614 hc
  exact h

def cert616 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1807983286378374,1807983292570842⟩ 4089

theorem trig616 : Contains FixedConstants.scale ⟨-72577947361467,-72571628167858⟩
    (Real.cos (1000*Real.log (616:ℝ))) ∧
    Contains FixedConstants.scale ⟨271956996947214,271958668155700⟩
      (Real.sin (1000*Real.log (616:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1807983286378374,1807983292570842⟩ cert616 = true := by decide
  have h := FixedTrigCertificate.sound cert616 FixedIntegerLogs.log616 hc
  exact h

def cert617 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1808439858050897,1808439859683465⟩ 4090

theorem trig617 : Contains FixedConstants.scale ⟨-267881996889859,-267881431142379⟩
    (Real.cos (1000*Real.log (617:ℝ))) ∧
    Contains FixedConstants.scale ⟨-86415843770130,-86414128280946⟩
      (Real.sin (1000*Real.log (617:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1808439858050897,1808439859683465⟩ cert617 = true := by decide
  have h := FixedTrigCertificate.sound cert617 FixedIntegerLogs.log617 hc
  exact h

def cert619 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1809350781100653,1809350782733221⟩ 4092

theorem trig619 : Contains FixedConstants.scale ⟨258514670232458,258515390549738⟩
    (Real.cos (1000*Real.log (619:ℝ))) ∧
    Contains FixedConstants.scale ⟨111346075271808,111347809517144⟩
      (Real.sin (1000*Real.log (619:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1809350781100653,1809350782733221⟩ cert619 = true := by decide
  have h := FixedTrigCertificate.sound cert619 FixedIntegerLogs.log619 hc
  exact h

def cert620 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1809805137826361,1809805142836633⟩ 4093

theorem trig620 : Contains FixedConstants.scale ⟨-122463031780838,-122457794308417⟩
    (Real.cos (1000*Real.log (620:ℝ))) ∧
    Contains FixedConstants.scale ⟨253438402525531,253440714264380⟩
      (Real.sin (1000*Real.log (620:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1809805137826361,1809805142836633⟩ cert620 = true := by decide
  have h := FixedTrigCertificate.sound cert620 FixedIntegerLogs.log620 hc
  exact h

def cert622 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1810711661399965,1810711664158433⟩ 4095

theorem trig622 : Contains FixedConstants.scale ⟨142083263990854,142086209290876⟩
    (Real.cos (1000*Real.log (622:ℝ))) ∧
    Contains FixedConstants.scale ⟨-242982424479305,-242980908264823⟩
      (Real.sin (1000*Real.log (622:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1810711661399965,1810711664158433⟩ cert622 = true := by decide
  have h := FixedTrigCertificate.sound cert622 FixedIntegerLogs.log622 hc
  exact h

def cert623 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1811163830114814,1811163832929582⟩ 4096

theorem trig623 : Contains FixedConstants.scale ⟨237765256684339,237766903110058⟩
    (Real.cos (1000*Real.log (623:ℝ))) ∧
    Contains FixedConstants.scale ⟨150648592625608,150651615727730⟩
      (Real.sin (1000*Real.log (623:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1811163830114814,1811163832929582⟩ cert623 = true := by decide
  have h := FixedTrigCertificate.sound cert623 FixedIntegerLogs.log623 hc
  exact h

end F8Direct.FixedTrigs
