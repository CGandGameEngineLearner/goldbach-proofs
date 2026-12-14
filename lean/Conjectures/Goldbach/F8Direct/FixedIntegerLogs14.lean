import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs13

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log673 : Contains FixedConstants.scale ⟨1832893364185349,1832893365817917⟩
    (Real.log (673:ℝ)) := by
  exact FixedPrimeLogs.log673

theorem log674 : Contains FixedConstants.scale ⟨1833311292395095,1833311295153563⟩
    (Real.log (674:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 337)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1638207706481648,1638207708057920⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log337

theorem log676 : Contains FixedConstants.scale ⟨1834145291781834,1834145296848402⟩
    (Real.log (676:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 338)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1639041705868387,1639041709752759⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log338

theorem log677 : Contains FixedConstants.scale ⟨1834561368928495,1834561370561063⟩
    (Real.log (677:ℝ)) := by
  exact FixedPrimeLogs.log677

theorem log679 : Contains FixedConstants.scale ⟨1835391678605270,1835391681420038⟩
    (Real.log (679:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 97)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1287666665368161,1287666666888137⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log97

theorem log680 : Contains FixedConstants.scale ⟨1835805915395975,1835805921532147⟩
    (Real.log (680:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 340)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1640702329482528,1640702334436504⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log340

theorem log682 : Contains FixedConstants.scale ⟨1836632569014712,1836632572955380⟩
    (Real.log (682:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 341)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1641528983101265,1641528985859737⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log341

theorem log683 : Contains FixedConstants.scale ⟨1837044987785438,1837044989474302⟩
    (Real.log (683:ℝ)) := by
  exact FixedPrimeLogs.log683

theorem log685 : Contains FixedConstants.scale ⟨1837868014049123,1837868016807595⟩
    (Real.log (685:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 137)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1384851515749997,1384851517269973⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log137

theorem log686 : Contains FixedConstants.scale ⟨1838278625624774,1838278630691346⟩
    (Real.log (686:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 343)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1643175039711327,1643175043595703⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log343

theorem log688 : Contains FixedConstants.scale ⟨1839098057915894,1839098064108358⟩
    (Real.log (688:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 344)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1643994472002447,1643994477012715⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log344

theorem log689 : Contains FixedConstants.scale ⟨1839506883143486,1839506885958254⟩
    (Real.log (689:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 53)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨1117537823166016,1117537824629696⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log53

theorem log691 : Contains FixedConstants.scale ⟨1840322753800324,1840322755489188⟩
    (Real.log (691:ℝ)) := by
  exact FixedPrimeLogs.log691

theorem log692 : Contains FixedConstants.scale ⟨1840729802602078,1840729806542744⟩
    (Real.log (692:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 346)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1645626216688631,1645626219447101⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log346

theorem log694 : Contains FixedConstants.scale ⟨1841542141321844,1841542144136610⟩
    (Real.log (694:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 347)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1646438555408397,1646438557040967⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log347

theorem log695 : Contains FixedConstants.scale ⟨1841947432942081,1841947435700553⟩
    (Real.log (695:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 139)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1388930934642955,1388930936162931⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log139

theorem log697 : Contains FixedConstants.scale ⟨1842756269638573,1842756272397045⟩
    (Real.log (697:ℝ)) := by
  exact FixedLogProducts.product_step (n := 17) (m := 41)
      (a := ⟨797478659356508,797478660707596⟩) (b := ⟨1045277610282065,1045277611689449⟩)
      (by decide) (by decide) FixedPrimeLogs.log17
      log41

theorem log698 : Contains FixedConstants.scale ⟨1843159818050638,1843159820865402⟩
    (Real.log (698:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 349)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1648056232137191,1648056233769759⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log349

theorem log700 : Contains FixedConstants.scale ⟨1843965181662255,1843965187798431⟩
    (Real.log (700:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 350)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1648861595748808,1648861600702788⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log350

theorem log701 : Contains FixedConstants.scale ⟨1844367004064328,1844367005753192⟩
    (Real.log (701:ℝ)) := by
  exact FixedPrimeLogs.log701

theorem log703 : Contains FixedConstants.scale ⟨1845168927067607,1845168929826081⟩
    (Real.log (703:ℝ)) := by
  exact FixedLogProducts.product_step (n := 19) (m := 37)
      (a := ⟨828785892408788,828785893759876⟩) (b := ⟨1016383034658819,1016383036066205⟩)
      (by decide) (by decide) FixedPrimeLogs.log19
      log37

theorem log704 : Contains FixedConstants.scale ⟨1845569030881606,1845569039325870⟩
    (Real.log (704:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 352)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1650465444968159,1650465452230227⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log352

theorem log706 : Contains FixedConstants.scale ⟨1846367544802868,1846367547617632⟩
    (Real.log (706:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 353)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1651263958889421,1651263960521989⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log353

theorem log707 : Contains FixedConstants.scale ⟨1846765952467564,1846765955282332⟩
    (Real.log (707:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 101)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1299040939230455,1299040940750431⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log101

theorem log709 : Contains FixedConstants.scale ⟨1847561080622622,1847561082311486⟩
    (Real.log (709:ℝ)) := by
  exact FixedPrimeLogs.log709

theorem log710 : Contains FixedConstants.scale ⟨1847957802592185,1847957806476557⟩
    (Real.log (710:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 355)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1652854216678738,1652854219380914⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log355

theorem log712 : Contains FixedConstants.scale ⟨1848749574618046,1848749579684610⟩
    (Real.log (712:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 356)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1653645988704599,1653645992588967⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log356

theorem log713 : Contains FixedConstants.scale ⟨1849144628401266,1849144631216034⟩
    (Real.log (713:ℝ)) := by
  exact FixedLogProducts.product_step (n := 23) (m := 31)
      (a := ⟨882563160700925,882563162108309⟩) (b := ⟨966581467700341,966581469107725⟩)
      (by decide) (by decide) FixedPrimeLogs.log23
      log31

theorem log715 : Contains FixedConstants.scale ⟨1849933073677520,1849933077618192⟩
    (Real.log (715:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 143)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1396916575378394,1396916578080570⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log143

theorem log716 : Contains FixedConstants.scale ⟨1850326469929448,1850326473870112⟩
    (Real.log (716:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 358)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1655222884016001,1655222886774469⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log358

theorem log718 : Contains FixedConstants.scale ⟨1851111617379326,1851111620194090⟩
    (Real.log (718:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 359)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1656008031465879,1656008033098447⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log359

theorem log719 : Contains FixedConstants.scale ⟨1851503371626214,1851503373315078⟩
    (Real.log (719:ℝ)) := by
  exact FixedPrimeLogs.log719

end F8Direct.FixedIntegerLogs
