import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs11

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log577 : Contains FixedConstants.scale ⟨1789573503073505,1789573504706073⟩
    (Real.log (577:ℝ)) := by
  exact FixedPrimeLogs.log577

theorem log578 : Contains FixedConstants.scale ⟨1790060904626463,1790060908510835⟩
    (Real.log (578:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 289)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1594957318713016,1594957321415192⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log289

theorem log580 : Contains FixedConstants.scale ⟨1791033184742547,1791033189752819⟩
    (Real.log (580:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 290)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1595929598829100,1595929602657176⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log290

theorem log581 : Contains FixedConstants.scale ⟨1791518069669059,1791518072427531⟩
    (Real.log (581:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 83)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1243793056431950,1243793057895630⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log83

theorem log583 : Contains FixedConstants.scale ⟨1792485338566940,1792485341381708⟩
    (Real.log (583:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 53)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1117537823166016,1117537824629696⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log53

theorem log584 : Contains FixedConstants.scale ⟨1792967728280023,1792967733290291⟩
    (Real.log (584:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 292)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1597864142366576,1597864146194648⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log292

theorem log586 : Contains FixedConstants.scale ⟨1793930037955917,1793930040714385⟩
    (Real.log (586:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 293)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1598826452042470,1598826453618742⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log293

theorem log587 : Contains FixedConstants.scale ⟨1794409961869081,1794409963501649⟩
    (Real.log (587:ℝ)) := by
  exact FixedPrimeLogs.log587

theorem log589 : Contains FixedConstants.scale ⟨1795367360109129,1795367362867601⟩
    (Real.log (589:ℝ)) := by
  exact FixedLogProducts.product_step (n := 19) (m := 31)
      (a := ⟨828785892408788,828785893759876⟩) (b := ⟨966581467700341,966581469107725⟩)
      (by decide) (by decide) FixedPrimeLogs.log19
      log31

theorem log590 : Contains FixedConstants.scale ⟨1795844840537189,1795844844421561⟩
    (Real.log (590:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 295)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1600741254623742,1600741257325918⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log295

theorem log592 : Contains FixedConstants.scale ⟨1796797378312607,1796797384448777⟩
    (Real.log (592:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 296)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1601693792399160,1601693797353134⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log296

theorem log593 : Contains FixedConstants.scale ⟨1797272443929011,1797272445561579⟩
    (Real.log (593:ℝ)) := by
  exact FixedPrimeLogs.log593

theorem log595 : Contains FixedConstants.scale ⟨1798220170892743,1798220174777119⟩
    (Real.log (595:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 119)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1345203672593617,1345203675239497⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log119

theorem log596 : Contains FixedConstants.scale ⟨1798692840989919,1798692844874287⟩
    (Real.log (596:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 298)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1603589255076472,1603589257778644⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log298

theorem log598 : Contains FixedConstants.scale ⟨1799635806591842,1799635810532510⟩
    (Real.log (598:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 299)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1604532220678395,1604532223436867⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log299

theorem log599 : Contains FixedConstants.scale ⟨1800106108566211,1800106110198779⟩
    (Real.log (599:ℝ)) := by
  exact FixedPrimeLogs.log599

theorem log601 : Contains FixedConstants.scale ⟨1801044359357333,1801044360989901⟩
    (Real.log (601:ℝ)) := by
  exact FixedPrimeLogs.log601

theorem log602 : Contains FixedConstants.scale ⟨1801512313412662,1801512317353330⟩
    (Real.log (602:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 301)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1606408727499215,1606408730257687⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log301

theorem log604 : Contains FixedConstants.scale ⟨1802445896280873,1802445900165241⟩
    (Real.log (604:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 302)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1607342310367426,1607342313069598⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log302

theorem log605 : Contains FixedConstants.scale ⟨1802911529100974,1802911533041646⟩
    (Real.log (605:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 121)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1349895030801848,1349895033504024⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log121

theorem log607 : Contains FixedConstants.scale ⟨1803840491391153,1803840493023721⟩
    (Real.log (607:ℝ)) := by
  exact FixedPrimeLogs.log607

theorem log608 : Contains FixedConstants.scale ⟨1804303821976023,1804303829238091⟩
    (Real.log (608:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 304)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1609200236062576,1609200242142448⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log304

theorem log610 : Contains FixedConstants.scale ⟨1805228208655625,1805228212539997⟩
    (Real.log (610:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 305)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1610124622742178,1610124625444354⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log305

theorem log611 : Contains FixedConstants.scale ⟨1805689265766948,1805689268581718⟩
    (Real.log (611:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 47)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨1083720205789478,1083720207253160⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log47

theorem log613 : Contains FixedConstants.scale ⟨1806609120041249,1806609121673817⟩
    (Real.log (613:ℝ)) := by
  exact FixedPrimeLogs.log613

theorem log614 : Contains FixedConstants.scale ⟨1807067921497909,1807067924256377⟩
    (Real.log (614:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 307)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1611964335584462,1611964337160734⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log307

theorem log616 : Contains FixedConstants.scale ⟨1807983286378374,1807983292570842⟩
    (Real.log (616:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 308)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1612879700464927,1612879705475199⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log308

theorem log617 : Contains FixedConstants.scale ⟨1808439858050897,1808439859683465⟩
    (Real.log (617:ℝ)) := by
  exact FixedPrimeLogs.log617

theorem log619 : Contains FixedConstants.scale ⟨1809350781100653,1809350782733221⟩
    (Real.log (619:ℝ)) := by
  exact FixedPrimeLogs.log619

theorem log620 : Contains FixedConstants.scale ⟨1809805137826361,1809805142836633⟩
    (Real.log (620:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 310)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1614701551912914,1614701555740990⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log310

theorem log622 : Contains FixedConstants.scale ⟨1810711661399965,1810711664158433⟩
    (Real.log (622:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 311)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1615608075486518,1615608077062790⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log311

theorem log623 : Contains FixedConstants.scale ⟨1811163830114814,1811163832929582⟩
    (Real.log (623:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 89)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1263438816877705,1263438818397681⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log89

end F8Direct.FixedIntegerLogs
