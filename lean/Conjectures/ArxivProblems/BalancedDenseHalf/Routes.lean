import Conjectures.ArxivProblems.BalancedDenseHalf.Range
import Conjectures.ArxivProblems.BalancedDenseHalf.Forest

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
namespace State

def Excluded (l h p q m : ℕ) := ∀ z : State, z.Ranges →
  z.InSlice l h → z.InZone p q → z.Meets m → False

theorem InSlice.split {z : State} {l h : ℕ} (hs : z.InSlice l h) (m : ℕ) :
    z.InSlice l m ∨ z.InSlice m h :=
  (le_total (1000*z.s) (m:ℝ)).imp (fun hu => ⟨hs.1,hu⟩) (fun hl => ⟨hl,hs.2⟩)

theorem InZone.split {z : State} {l h : ℕ} (hp : z.InZone l h) (m : ℕ) :
    z.InZone l m ∨ z.InZone m h :=
  (le_total (1000*z.p) (m:ℝ)).imp (fun hu => ⟨hp.1,hu⟩) (fun hl => ⟨hl,hp.2⟩)

theorem Excluded.merge {l m h p q a : ℕ} (u : Excluded l m p q a) (v : Excluded m h p q a) :
    Excluded l h p q a := by
  intro z hz hs hp ha
  exact (hs.split m).elim (fun h => u z hz h hp ha) (fun h => v z hz h hp ha)

theorem baseRegion0 : Excluded 20 125 0 385 8796093022207 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved0 (by decide +kernel) (by decide +kernel)
theorem baseRegion1 : Excluded 20 125 0 385 36022748630724479 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved1 (by decide +kernel) (by decide +kernel)
theorem baseRegion2 : Excluded 20 125 0 385 70362695789424511 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved2 (by decide +kernel) (by decide +kernel)
theorem baseRegion3 : Excluded 20 125 0 370 538736936770580351 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved3 (by decide +kernel) (by decide +kernel)
theorem baseRegion4 : Excluded 20 125 370 380 1115197689074003839 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved4 (by decide +kernel) (by decide +kernel)
theorem baseRegion5 : Excluded 20 125 380 385 1691658441377427327 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved5 (by decide +kernel) (by decide +kernel)
theorem baseRegion6 : Excluded 20 125 0 370 1178536284261442891647 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved6 (by decide +kernel) (by decide +kernel)
theorem baseRegion7 : Excluded 20 125 370 380 1179112745013746315135 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved7 (by decide +kernel) (by decide +kernel)
theorem baseRegion8 : Excluded 20 125 380 385 1179689205766049738623 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved8 (by decide +kernel) (by decide +kernel)
theorem baseRegion9 : Excluded 125 157 0 385 8796093022207 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved9 (by decide +kernel) (by decide +kernel)
theorem baseRegion10 : Excluded 125 157 0 385 36022748630724479 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved10 (by decide +kernel) (by decide +kernel)
theorem baseRegion11 : Excluded 125 157 0 385 70362695789424511 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved11 (by decide +kernel) (by decide +kernel)
theorem baseRegion12 : Excluded 125 157 0 370 8264680081958649704319 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved12 (by decide +kernel) (by decide +kernel)
theorem baseRegion13 : Excluded 125 157 0 370 11806454944110883614591 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved13 (by decide +kernel) (by decide +kernel)
theorem baseRegion14 : Excluded 125 157 370 380 8265256542710953127807 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved14 (by decide +kernel) (by decide +kernel)
theorem baseRegion15 : Excluded 125 157 370 380 11807031404863187038079 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved15 (by decide +kernel) (by decide +kernel)
theorem baseRegion16 : Excluded 125 157 380 385 8265833003463256551295 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved16 (by decide +kernel) (by decide +kernel)
theorem baseRegion17 : Excluded 125 157 380 385 11807607865615490461567 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved17 (by decide +kernel) (by decide +kernel)
theorem baseRegion18 : Excluded 125 157 0 370 9442677629283322015615 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved18 (by decide +kernel) (by decide +kernel)
theorem baseRegion19 : Excluded 125 157 0 370 12984452491435555925887 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved19 (by decide +kernel) (by decide +kernel)
theorem baseRegion20 : Excluded 125 157 370 380 9443254090035625439103 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved20 (by decide +kernel) (by decide +kernel)
theorem baseRegion21 : Excluded 125 157 370 380 12985028952187859349375 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved21 (by decide +kernel) (by decide +kernel)
theorem baseRegion22 : Excluded 125 157 380 385 9443830550787928862591 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved22 (by decide +kernel) (by decide +kernel)
theorem baseRegion23 : Excluded 125 157 380 385 12985605412940162772863 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved23 (by decide +kernel) (by decide +kernel)
theorem baseRegion24 : Excluded 270 410 0 385 8796093022207 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved24 (by decide +kernel) (by decide +kernel)
theorem baseRegion25 : Excluded 270 410 0 385 36022748630724479 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved25 (by decide +kernel) (by decide +kernel)
theorem baseRegion26 : Excluded 270 410 0 385 70362695789424511 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved26 (by decide +kernel) (by decide +kernel)
theorem baseRegion27 : Excluded 270 410 0 370 8264680081958649704319 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved27 (by decide +kernel) (by decide +kernel)
theorem baseRegion28 : Excluded 270 410 0 370 11806454944110883614591 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved28 (by decide +kernel) (by decide +kernel)
theorem baseRegion29 : Excluded 270 410 370 380 8265256542710953127807 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved29 (by decide +kernel) (by decide +kernel)
theorem baseRegion30 : Excluded 270 410 370 380 11807031404863187038079 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved30 (by decide +kernel) (by decide +kernel)
theorem baseRegion31 : Excluded 270 410 380 385 8265833003463256551295 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved31 (by decide +kernel) (by decide +kernel)
theorem baseRegion32 : Excluded 270 410 380 385 11807607865615490461567 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved32 (by decide +kernel) (by decide +kernel)
theorem baseRegion33 : Excluded 270 410 0 370 9442677629283322015615 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved33 (by decide +kernel) (by decide +kernel)
theorem baseRegion34 : Excluded 270 410 0 370 12984452491435555925887 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved34 (by decide +kernel) (by decide +kernel)
theorem baseRegion35 : Excluded 270 410 370 380 9443254090035625439103 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved35 (by decide +kernel) (by decide +kernel)
theorem baseRegion36 : Excluded 270 410 370 380 12985028952187859349375 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved36 (by decide +kernel) (by decide +kernel)
theorem baseRegion37 : Excluded 270 410 380 385 9443830550787928862591 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved37 (by decide +kernel) (by decide +kernel)
theorem baseRegion38 : Excluded 270 410 380 385 12985605412940162772863 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved38 (by decide +kernel) (by decide +kernel)
theorem baseRegion39 : Excluded 190 205 0 370 56668433817184373288831 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved39 (by decide +kernel) (by decide +kernel)
theorem baseRegion40 : Excluded 190 205 0 370 56668468157131531988863 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved40 (by decide +kernel) (by decide +kernel)
theorem baseRegion41 : Excluded 190 205 0 370 75557899748662954143615 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved41 (by decide +kernel) (by decide +kernel)
theorem baseRegion42 : Excluded 190 205 0 370 75557934088610112843647 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved42 (by decide +kernel) (by decide +kernel)
theorem baseRegion43 : Excluded 190 205 0 370 8264680081958649704319 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved43 (by decide +kernel) (by decide +kernel)
theorem baseRegion44 : Excluded 190 205 0 370 11806454944110883614591 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved44 (by decide +kernel) (by decide +kernel)
theorem baseRegion45 : Excluded 190 205 0 370 462789859984769262530431 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved45 (by decide +kernel) (by decide +kernel)
theorem baseRegion46 : Excluded 190 205 0 370 466331634846921496440703 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved46 (by decide +kernel) (by decide +kernel)
theorem baseRegion47 : Excluded 190 205 0 370 613905587436597909368703 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved47 (by decide +kernel) (by decide +kernel)
theorem baseRegion48 : Excluded 190 205 0 370 617447362298750143278975 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved48 (by decide +kernel) (by decide +kernel)
theorem baseRegion49 : Excluded 190 205 370 380 462790436445521565953919 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved49 (by decide +kernel) (by decide +kernel)
theorem baseRegion50 : Excluded 190 205 380 385 462791012906273869377407 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved50 (by decide +kernel) (by decide +kernel)
theorem baseRegion51 : Excluded 190 205 370 380 466332211307673799864191 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved51 (by decide +kernel) (by decide +kernel)
theorem baseRegion52 : Excluded 190 205 380 385 466332787768426103287679 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved52 (by decide +kernel) (by decide +kernel)
theorem baseRegion53 : Excluded 190 205 0 385 8796093022207 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved53 (by decide +kernel) (by decide +kernel)
theorem baseRegion54 : Excluded 205 220 0 370 56668433817184373288831 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved54 (by decide +kernel) (by decide +kernel)
theorem baseRegion55 : Excluded 205 220 0 370 56668468157131531988863 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved55 (by decide +kernel) (by decide +kernel)
theorem baseRegion56 : Excluded 205 220 0 370 75557899748662954143615 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved56 (by decide +kernel) (by decide +kernel)
theorem baseRegion57 : Excluded 205 220 0 370 75557934088610112843647 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved57 (by decide +kernel) (by decide +kernel)
theorem baseRegion58 : Excluded 205 220 0 370 8264680081958649704319 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved58 (by decide +kernel) (by decide +kernel)
theorem baseRegion59 : Excluded 205 220 0 370 11806454944110883614591 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved59 (by decide +kernel) (by decide +kernel)
theorem baseRegion60 : Excluded 205 220 0 370 462789859984769262530431 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved60 (by decide +kernel) (by decide +kernel)
theorem baseRegion61 : Excluded 205 220 0 370 466331634846921496440703 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved61 (by decide +kernel) (by decide +kernel)
theorem baseRegion62 : Excluded 205 220 0 370 613905587436597909368703 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved62 (by decide +kernel) (by decide +kernel)
theorem baseRegion63 : Excluded 205 220 0 370 617447362298750143278975 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved63 (by decide +kernel) (by decide +kernel)
theorem baseRegion64 : Excluded 205 220 370 380 462790436445521565953919 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved64 (by decide +kernel) (by decide +kernel)
theorem baseRegion65 : Excluded 205 220 380 385 462791012906273869377407 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved65 (by decide +kernel) (by decide +kernel)
theorem baseRegion66 : Excluded 205 220 370 380 466332211307673799864191 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved66 (by decide +kernel) (by decide +kernel)
theorem baseRegion67 : Excluded 205 220 380 385 466332787768426103287679 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved67 (by decide +kernel) (by decide +kernel)
theorem baseRegion68 : Excluded 205 220 0 385 8796093022207 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved68 (by decide +kernel) (by decide +kernel)
theorem baseRegion69 : Excluded 175 190 0 370 56668433817184373288831 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved69 (by decide +kernel) (by decide +kernel)
theorem baseRegion70 : Excluded 175 190 0 370 56668468157131531988863 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved70 (by decide +kernel) (by decide +kernel)
theorem baseRegion71 : Excluded 175 190 0 370 75557899748662954143615 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved71 (by decide +kernel) (by decide +kernel)
theorem baseRegion72 : Excluded 175 190 0 370 75557934088610112843647 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved72 (by decide +kernel) (by decide +kernel)
theorem baseRegion73 : Excluded 175 190 0 370 8264680081958649704319 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved73 (by decide +kernel) (by decide +kernel)
theorem baseRegion74 : Excluded 175 190 0 370 11806454944110883614591 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved74 (by decide +kernel) (by decide +kernel)
theorem baseRegion75 : Excluded 175 190 0 370 462789859984769262530431 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved75 (by decide +kernel) (by decide +kernel)
theorem baseRegion76 : Excluded 175 190 0 370 466331634846921496440703 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved76 (by decide +kernel) (by decide +kernel)
theorem baseRegion77 : Excluded 175 190 0 370 613905587436597909368703 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved77 (by decide +kernel) (by decide +kernel)
theorem baseRegion78 : Excluded 175 190 0 370 617447362298750143278975 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved78 (by decide +kernel) (by decide +kernel)
theorem baseRegion79 : Excluded 175 190 370 380 462790436445521565953919 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved79 (by decide +kernel) (by decide +kernel)
theorem baseRegion80 : Excluded 175 190 380 385 462791012906273869377407 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved80 (by decide +kernel) (by decide +kernel)
theorem baseRegion81 : Excluded 175 190 370 380 466332211307673799864191 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved81 (by decide +kernel) (by decide +kernel)
theorem baseRegion82 : Excluded 175 190 380 385 466332787768426103287679 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved82 (by decide +kernel) (by decide +kernel)
theorem baseRegion83 : Excluded 175 190 0 385 8796093022207 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved83 (by decide +kernel) (by decide +kernel)
theorem baseRegion84 : Excluded 157 175 0 370 56668433817184373288831 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved84 (by decide +kernel) (by decide +kernel)
theorem baseRegion85 : Excluded 157 175 0 370 56668468157131531988863 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved85 (by decide +kernel) (by decide +kernel)
theorem baseRegion86 : Excluded 157 175 0 370 75557899748662954143615 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved86 (by decide +kernel) (by decide +kernel)
theorem baseRegion87 : Excluded 157 175 0 370 75557934088610112843647 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved87 (by decide +kernel) (by decide +kernel)
theorem baseRegion88 : Excluded 157 175 0 370 8264680081958649704319 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved88 (by decide +kernel) (by decide +kernel)
theorem baseRegion89 : Excluded 157 175 0 370 11806454944110883614591 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved89 (by decide +kernel) (by decide +kernel)
theorem baseRegion90 : Excluded 157 175 0 370 462789859984769262530431 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved90 (by decide +kernel) (by decide +kernel)
theorem baseRegion91 : Excluded 157 175 0 370 466331634846921496440703 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved91 (by decide +kernel) (by decide +kernel)
theorem baseRegion92 : Excluded 157 175 0 370 613905587436597909368703 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved92 (by decide +kernel) (by decide +kernel)
theorem baseRegion93 : Excluded 157 175 0 370 617447362298750143278975 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved93 (by decide +kernel) (by decide +kernel)
theorem baseRegion94 : Excluded 157 175 370 380 462790436445521565953919 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved94 (by decide +kernel) (by decide +kernel)
theorem baseRegion95 : Excluded 157 175 380 385 462791012906273869377407 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved95 (by decide +kernel) (by decide +kernel)
theorem baseRegion96 : Excluded 157 175 370 380 466332211307673799864191 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved96 (by decide +kernel) (by decide +kernel)
theorem baseRegion97 : Excluded 157 175 380 385 466332787768426103287679 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved97 (by decide +kernel) (by decide +kernel)
theorem baseRegion98 : Excluded 157 175 0 385 8796093022207 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved98 (by decide +kernel) (by decide +kernel)
theorem baseRegion99 : Excluded 220 270 0 370 56668433817184373288831 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved99 (by decide +kernel) (by decide +kernel)
theorem baseRegion100 : Excluded 220 270 0 370 56668468157131531988863 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved100 (by decide +kernel) (by decide +kernel)
theorem baseRegion101 : Excluded 220 270 0 370 75557899748662954143615 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved101 (by decide +kernel) (by decide +kernel)
theorem baseRegion102 : Excluded 220 270 0 370 75557934088610112843647 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved102 (by decide +kernel) (by decide +kernel)
theorem baseRegion103 : Excluded 220 270 0 370 8264680081958649704319 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved103 (by decide +kernel) (by decide +kernel)
theorem baseRegion104 : Excluded 220 270 0 370 11806454944110883614591 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved104 (by decide +kernel) (by decide +kernel)
theorem baseRegion105 : Excluded 220 270 0 370 462789859984769262530431 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved105 (by decide +kernel) (by decide +kernel)
theorem baseRegion106 : Excluded 220 270 0 370 466331634846921496440703 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved106 (by decide +kernel) (by decide +kernel)
theorem baseRegion107 : Excluded 220 270 0 370 613905587436597909368703 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved107 (by decide +kernel) (by decide +kernel)
theorem baseRegion108 : Excluded 220 270 0 370 617447362298750143278975 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved108 (by decide +kernel) (by decide +kernel)
theorem baseRegion109 : Excluded 220 270 370 380 462790436445521565953919 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved109 (by decide +kernel) (by decide +kernel)
theorem baseRegion110 : Excluded 220 270 380 385 462791012906273869377407 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved110 (by decide +kernel) (by decide +kernel)
theorem baseRegion111 : Excluded 220 270 370 380 466332211307673799864191 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved111 (by decide +kernel) (by decide +kernel)
theorem baseRegion112 : Excluded 220 270 380 385 466332787768426103287679 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved112 (by decide +kernel) (by decide +kernel)
theorem baseRegion113 : Excluded 220 270 0 385 8796093022207 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved113 (by decide +kernel) (by decide +kernel)
theorem baseRegion114 : Excluded 157 220 370 380 8265256542710953127807 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved114 (by decide +kernel) (by decide +kernel)
theorem baseRegion115 : Excluded 157 220 370 380 11807031404863187038079 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved115 (by decide +kernel) (by decide +kernel)
theorem baseRegion116 : Excluded 157 220 380 385 8265833003463256551295 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved116 (by decide +kernel) (by decide +kernel)
theorem baseRegion117 : Excluded 157 220 380 385 11807607865615490461567 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved117 (by decide +kernel) (by decide +kernel)
theorem baseRegion118 : Excluded 157 220 370 380 613906163897350212792191 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved118 (by decide +kernel) (by decide +kernel)
theorem baseRegion119 : Excluded 157 220 370 380 617447938759502446702463 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved119 (by decide +kernel) (by decide +kernel)
theorem baseRegion120 : Excluded 157 220 380 385 613906740358102516215679 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved120 (by decide +kernel) (by decide +kernel)
theorem baseRegion121 : Excluded 157 220 380 385 617448515220254750125951 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved121 (by decide +kernel) (by decide +kernel)
theorem baseRegion122 : Excluded 220 270 370 380 8265256542710953127807 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved122 (by decide +kernel) (by decide +kernel)
theorem baseRegion123 : Excluded 220 270 370 380 11807031404863187038079 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved123 (by decide +kernel) (by decide +kernel)
theorem baseRegion124 : Excluded 220 270 380 385 8265833003463256551295 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved124 (by decide +kernel) (by decide +kernel)
theorem baseRegion125 : Excluded 220 270 380 385 11807607865615490461567 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved125 (by decide +kernel) (by decide +kernel)
theorem baseRegion126 : Excluded 220 270 370 380 613906163897350212792191 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved126 (by decide +kernel) (by decide +kernel)
theorem baseRegion127 : Excluded 220 270 370 380 617447938759502446702463 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved127 (by decide +kernel) (by decide +kernel)
theorem baseRegion128 : Excluded 220 270 380 385 613906740358102516215679 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved128 (by decide +kernel) (by decide +kernel)
theorem baseRegion129 : Excluded 220 270 380 385 617448515220254750125951 :=
  fun _ hz hs hp ha => hz.refute hs hp ha proved129 (by decide +kernel) (by decide +kernel)

theorem blockKexx20 : Excluded 20 410 0 385 8796093022207 := (((((((baseRegion0.merge baseRegion9).merge baseRegion98).merge baseRegion83).merge baseRegion53).merge baseRegion68).merge baseRegion113).merge baseRegion24)

theorem blockDexu20 : Excluded 20 157 0 385 36022748630724479 := (baseRegion1.merge baseRegion10)

theorem blockDexu270 : Excluded 270 410 0 385 36022748630724479 := baseRegion25

theorem blockDexv20 : Excluded 20 157 0 385 70362695789424511 := (baseRegion2.merge baseRegion11)

theorem blockDexv270 : Excluded 270 410 0 385 70362695789424511 := baseRegion26

theorem blockRaxx20 : Excluded 20 125 0 370 538736936770580351 := baseRegion3

theorem blockRcxx20 : Excluded 20 125 370 380 1115197689074003839 := baseRegion4

theorem blockRdxx20 : Excluded 20 125 380 385 1691658441377427327 := baseRegion5

theorem blockPaxx20 : Excluded 20 125 0 370 1178536284261442891647 := baseRegion6

theorem blockPcxx20 : Excluded 20 125 370 380 1179112745013746315135 := baseRegion7

theorem blockPdxx20 : Excluded 20 125 380 385 1179689205766049738623 := baseRegion8

theorem blockRaxa125 : Excluded 125 410 0 370 8264680081958649704319 := ((((((baseRegion12.merge baseRegion88).merge baseRegion73).merge baseRegion43).merge baseRegion58).merge baseRegion103).merge baseRegion27)

theorem blockRaxb125 : Excluded 125 410 0 370 11806454944110883614591 := ((((((baseRegion13.merge baseRegion89).merge baseRegion74).merge baseRegion44).merge baseRegion59).merge baseRegion104).merge baseRegion28)

theorem blockRcxa125 : Excluded 125 410 370 380 8265256542710953127807 := (((baseRegion14.merge baseRegion114).merge baseRegion122).merge baseRegion29)

theorem blockRcxb125 : Excluded 125 410 370 380 11807031404863187038079 := (((baseRegion15.merge baseRegion115).merge baseRegion123).merge baseRegion30)

theorem blockRdxa125 : Excluded 125 410 380 385 8265833003463256551295 := (((baseRegion16.merge baseRegion116).merge baseRegion124).merge baseRegion31)

theorem blockRdxb125 : Excluded 125 410 380 385 11807607865615490461567 := (((baseRegion17.merge baseRegion117).merge baseRegion125).merge baseRegion32)

theorem blockPaxa125 : Excluded 125 157 0 370 9442677629283322015615 := baseRegion18

theorem blockPaxa270 : Excluded 270 410 0 370 9442677629283322015615 := baseRegion33

theorem blockPaxb125 : Excluded 125 157 0 370 12984452491435555925887 := baseRegion19

theorem blockPaxb270 : Excluded 270 410 0 370 12984452491435555925887 := baseRegion34

theorem blockPcxa125 : Excluded 125 157 370 380 9443254090035625439103 := baseRegion20

theorem blockPcxa270 : Excluded 270 410 370 380 9443254090035625439103 := baseRegion35

theorem blockPcxb125 : Excluded 125 157 370 380 12985028952187859349375 := baseRegion21

theorem blockPcxb270 : Excluded 270 410 370 380 12985028952187859349375 := baseRegion36

theorem blockPdxa125 : Excluded 125 157 380 385 9443830550787928862591 := baseRegion22

theorem blockPdxa270 : Excluded 270 410 380 385 9443830550787928862591 := baseRegion37

theorem blockPdxb125 : Excluded 125 157 380 385 12985605412940162772863 := baseRegion23

theorem blockPdxb270 : Excluded 270 410 380 385 12985605412940162772863 := baseRegion38

theorem blockDatu157 : Excluded 157 270 0 370 56668433817184373288831 := ((((baseRegion84.merge baseRegion69).merge baseRegion39).merge baseRegion54).merge baseRegion99)

theorem blockDatv157 : Excluded 157 270 0 370 56668468157131531988863 := ((((baseRegion85.merge baseRegion70).merge baseRegion40).merge baseRegion55).merge baseRegion100)

theorem blockDanu157 : Excluded 157 270 0 370 75557899748662954143615 := ((((baseRegion86.merge baseRegion71).merge baseRegion41).merge baseRegion56).merge baseRegion101)

theorem blockDanv157 : Excluded 157 270 0 370 75557934088610112843647 := ((((baseRegion87.merge baseRegion72).merge baseRegion42).merge baseRegion57).merge baseRegion102)

theorem blockPaTa157 : Excluded 157 270 0 370 462789859984769262530431 := ((((baseRegion90.merge baseRegion75).merge baseRegion45).merge baseRegion60).merge baseRegion105)

theorem blockPaTb157 : Excluded 157 270 0 370 466331634846921496440703 := ((((baseRegion91.merge baseRegion76).merge baseRegion46).merge baseRegion61).merge baseRegion106)

theorem blockPaNa157 : Excluded 157 270 0 370 613905587436597909368703 := ((((baseRegion92.merge baseRegion77).merge baseRegion47).merge baseRegion62).merge baseRegion107)

theorem blockPaNb157 : Excluded 157 270 0 370 617447362298750143278975 := ((((baseRegion93.merge baseRegion78).merge baseRegion48).merge baseRegion63).merge baseRegion108)

theorem blockPcTa157 : Excluded 157 270 370 380 462790436445521565953919 := ((((baseRegion94.merge baseRegion79).merge baseRegion49).merge baseRegion64).merge baseRegion109)

theorem blockPdTa157 : Excluded 157 270 380 385 462791012906273869377407 := ((((baseRegion95.merge baseRegion80).merge baseRegion50).merge baseRegion65).merge baseRegion110)

theorem blockPcTb157 : Excluded 157 270 370 380 466332211307673799864191 := ((((baseRegion96.merge baseRegion81).merge baseRegion51).merge baseRegion66).merge baseRegion111)

theorem blockPdTb157 : Excluded 157 270 380 385 466332787768426103287679 := ((((baseRegion97.merge baseRegion82).merge baseRegion52).merge baseRegion67).merge baseRegion112)

theorem blockPcNa157 : Excluded 157 270 370 380 613906163897350212792191 := (baseRegion118.merge baseRegion126)

theorem blockPcNb157 : Excluded 157 270 370 380 617447938759502446702463 := (baseRegion119.merge baseRegion127)

theorem blockPdNa157 : Excluded 157 270 380 385 613906740358102516215679 := (baseRegion120.merge baseRegion128)

theorem blockPdNb157 : Excluded 157 270 380 385 617448515220254750125951 := (baseRegion121.merge baseRegion129)

end State
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
namespace State

def Central (z : State) := z.InSlice 157 270

structure Conditions (z : State) : Prop where
  bounds : z.Ranges
  interval : z.InSlice 20 410
  zone : z.InZone 0 385
  all : z.Meets 2620065820543
  zone44 : 370 ≤ 1000*z.p → z.Meets 576460752303423488
  zone43 : 380 ≤ 1000*z.p → z.Meets 1152921504606846976
  branches :
    (z.Meets 6048388239488 ∧ z.Meets 120265375744 ∧ z.Meets 7373586432) ∨
    (z.Meets 34331151065677824 ∧
      ((z.Meets 120265375744 ∧ z.Meets 7373586432 ∧ z.p ≤ z.s ∧
        (z.Meets 1688849860263936 ∨ z.Meets 36028797018963968) ∧ (z.Central → z.Meets 56668397794435742564352 ∨ z.Meets 75557863725914323419136)) ∨
      (z.Meets 216172782113783808 ∧ (125 ≤ 1000*z.s → z.Meets 2361183241434822606848 ∧ (z.Meets 5902958103587056517120 ∨ z.Meets 9444732965739290427392)) ∧
        ((z.Meets 7373586432 ∧ z.Meets 288230376151711744) ∨
         (z.Meets 1178285777708197609472 ∧ (z.Central → z.Meets 453347182355485940514816 ∨ z.Meets 604462909807314587353088))))))

theorem casea {z : State} (hz : z.Conditions) (hp : z.InZone 0 370)
    (hnonnegK : z.Meets 34331151065677824) (hlargeP : z.Meets 216172782113783808)
    (hrules : 125 ≤ 1000*z.s → z.Meets 2361183241434822606848 ∧ (z.Meets 5902958103587056517120 ∨ z.Meets 9444732965739290427392))
    (hroute : (z.Meets 7373586432 ∧ z.Meets 288230376151711744) ∨
       (z.Meets 1178285777708197609472 ∧ (z.Central → z.Meets 453347182355485940514816 ∨ z.Meets 604462909807314587353088))) : False := by
  have hr := hz.bounds
  have hcommon := hz.all
  rcases hz.interval.split 125 with hs|hs
  · rcases hroute with ⟨hsecond,houtsideP⟩|⟨hfirst,_⟩
    · exact blockRaxx20 z hr hs hp ((((hcommon.join hsecond).join hnonnegK).join hlargeP).join houtsideP)
    · exact blockPaxx20 z hr hs hp (((hcommon.join hnonnegK).join hlargeP).join hfirst)
  obtain ⟨hreg,he⟩ := hrules (by simpa only [Nat.cast_ofNat] using hs.1)
  rcases hroute with ⟨hsecond,houtsideP⟩|⟨hfirst,ht⟩
  · rcases he with hstrong|hweak
    · exact blockRaxa125 z hr hs hp ((((((hcommon.join hsecond).join hnonnegK).join hlargeP).join houtsideP).join hstrong).join hreg)
    · exact blockRaxb125 z hr hs hp ((((((hcommon.join hsecond).join hnonnegK).join hlargeP).join houtsideP).join hreg).join hweak)
  rcases hs.split 157 with hs|hs
  · rcases he with hstrong|hweak
    · exact blockPaxa125 z hr hs hp (((((hcommon.join hnonnegK).join hlargeP).join hfirst).join hstrong).join hreg)
    · exact blockPaxb125 z hr hs hp (((((hcommon.join hnonnegK).join hlargeP).join hfirst).join hreg).join hweak)
  rcases hs.split 270 with hs|hs
  · rcases ht hs with htiltedP|hplainP <;> rcases he with hstrong|hweak
    · exact blockPaTa157 z hr hs hp ((((((hcommon.join hnonnegK).join hlargeP).join hfirst).join hstrong).join hreg).join htiltedP)
    · exact blockPaTb157 z hr hs hp ((((((hcommon.join hnonnegK).join hlargeP).join hfirst).join hreg).join hweak).join htiltedP)
    · exact blockPaNa157 z hr hs hp ((((((hcommon.join hnonnegK).join hlargeP).join hfirst).join hstrong).join hreg).join hplainP)
    · exact blockPaNb157 z hr hs hp ((((((hcommon.join hnonnegK).join hlargeP).join hfirst).join hreg).join hweak).join hplainP)
  rcases he with hstrong|hweak
  · exact blockPaxa270 z hr hs hp (((((hcommon.join hnonnegK).join hlargeP).join hfirst).join hstrong).join hreg)
  · exact blockPaxb270 z hr hs hp (((((hcommon.join hnonnegK).join hlargeP).join hfirst).join hreg).join hweak)

theorem casec {z : State} (hz : z.Conditions) (hp : z.InZone 370 380)
    (hnonnegK : z.Meets 34331151065677824) (hlargeP : z.Meets 216172782113783808)
    (hrules : 125 ≤ 1000*z.s → z.Meets 2361183241434822606848 ∧ (z.Meets 5902958103587056517120 ∨ z.Meets 9444732965739290427392))
    (hroute : (z.Meets 7373586432 ∧ z.Meets 288230376151711744) ∨
       (z.Meets 1178285777708197609472 ∧ (z.Central → z.Meets 453347182355485940514816 ∨ z.Meets 604462909807314587353088))) : False := by
  have hr := hz.bounds
  have hcommon := hz.all
  have hdegree44 := hz.zone44 (by simpa only [Nat.cast_ofNat] using hp.1)
  rcases hz.interval.split 125 with hs|hs
  · rcases hroute with ⟨hsecond,houtsideP⟩|⟨hfirst,_⟩
    · exact blockRcxx20 z hr hs hp (((((hcommon.join hsecond).join hnonnegK).join hlargeP).join houtsideP).join hdegree44)
    · exact blockPcxx20 z hr hs hp ((((hcommon.join hnonnegK).join hlargeP).join hdegree44).join hfirst)
  obtain ⟨hreg,he⟩ := hrules (by simpa only [Nat.cast_ofNat] using hs.1)
  rcases hroute with ⟨hsecond,houtsideP⟩|⟨hfirst,ht⟩
  · rcases he with hstrong|hweak
    · exact blockRcxa125 z hr hs hp (((((((hcommon.join hsecond).join hnonnegK).join hlargeP).join houtsideP).join hdegree44).join hstrong).join hreg)
    · exact blockRcxb125 z hr hs hp (((((((hcommon.join hsecond).join hnonnegK).join hlargeP).join houtsideP).join hdegree44).join hreg).join hweak)
  rcases hs.split 157 with hs|hs
  · rcases he with hstrong|hweak
    · exact blockPcxa125 z hr hs hp ((((((hcommon.join hnonnegK).join hlargeP).join hdegree44).join hfirst).join hstrong).join hreg)
    · exact blockPcxb125 z hr hs hp ((((((hcommon.join hnonnegK).join hlargeP).join hdegree44).join hfirst).join hreg).join hweak)
  rcases hs.split 270 with hs|hs
  · rcases ht hs with htiltedP|hplainP <;> rcases he with hstrong|hweak
    · exact blockPcTa157 z hr hs hp (((((((hcommon.join hnonnegK).join hlargeP).join hdegree44).join hfirst).join hstrong).join hreg).join htiltedP)
    · exact blockPcTb157 z hr hs hp (((((((hcommon.join hnonnegK).join hlargeP).join hdegree44).join hfirst).join hreg).join hweak).join htiltedP)
    · exact blockPcNa157 z hr hs hp (((((((hcommon.join hnonnegK).join hlargeP).join hdegree44).join hfirst).join hstrong).join hreg).join hplainP)
    · exact blockPcNb157 z hr hs hp (((((((hcommon.join hnonnegK).join hlargeP).join hdegree44).join hfirst).join hreg).join hweak).join hplainP)
  rcases he with hstrong|hweak
  · exact blockPcxa270 z hr hs hp ((((((hcommon.join hnonnegK).join hlargeP).join hdegree44).join hfirst).join hstrong).join hreg)
  · exact blockPcxb270 z hr hs hp ((((((hcommon.join hnonnegK).join hlargeP).join hdegree44).join hfirst).join hreg).join hweak)

theorem cased {z : State} (hz : z.Conditions) (hp : z.InZone 380 385)
    (hnonnegK : z.Meets 34331151065677824) (hlargeP : z.Meets 216172782113783808)
    (hrules : 125 ≤ 1000*z.s → z.Meets 2361183241434822606848 ∧ (z.Meets 5902958103587056517120 ∨ z.Meets 9444732965739290427392))
    (hroute : (z.Meets 7373586432 ∧ z.Meets 288230376151711744) ∨
       (z.Meets 1178285777708197609472 ∧ (z.Central → z.Meets 453347182355485940514816 ∨ z.Meets 604462909807314587353088))) : False := by
  have hr := hz.bounds
  have hcommon := hz.all
  have hdegree43 := hz.zone43 (by simpa only [Nat.cast_ofNat] using hp.1)
  rcases hz.interval.split 125 with hs|hs
  · rcases hroute with ⟨hsecond,houtsideP⟩|⟨hfirst,_⟩
    · exact blockRdxx20 z hr hs hp (((((hcommon.join hsecond).join hnonnegK).join hlargeP).join houtsideP).join hdegree43)
    · exact blockPdxx20 z hr hs hp ((((hcommon.join hnonnegK).join hlargeP).join hdegree43).join hfirst)
  obtain ⟨hreg,he⟩ := hrules (by simpa only [Nat.cast_ofNat] using hs.1)
  rcases hroute with ⟨hsecond,houtsideP⟩|⟨hfirst,ht⟩
  · rcases he with hstrong|hweak
    · exact blockRdxa125 z hr hs hp (((((((hcommon.join hsecond).join hnonnegK).join hlargeP).join houtsideP).join hdegree43).join hstrong).join hreg)
    · exact blockRdxb125 z hr hs hp (((((((hcommon.join hsecond).join hnonnegK).join hlargeP).join houtsideP).join hdegree43).join hreg).join hweak)
  rcases hs.split 157 with hs|hs
  · rcases he with hstrong|hweak
    · exact blockPdxa125 z hr hs hp ((((((hcommon.join hnonnegK).join hlargeP).join hdegree43).join hfirst).join hstrong).join hreg)
    · exact blockPdxb125 z hr hs hp ((((((hcommon.join hnonnegK).join hlargeP).join hdegree43).join hfirst).join hreg).join hweak)
  rcases hs.split 270 with hs|hs
  · rcases ht hs with htiltedP|hplainP <;> rcases he with hstrong|hweak
    · exact blockPdTa157 z hr hs hp (((((((hcommon.join hnonnegK).join hlargeP).join hdegree43).join hfirst).join hstrong).join hreg).join htiltedP)
    · exact blockPdTb157 z hr hs hp (((((((hcommon.join hnonnegK).join hlargeP).join hdegree43).join hfirst).join hreg).join hweak).join htiltedP)
    · exact blockPdNa157 z hr hs hp (((((((hcommon.join hnonnegK).join hlargeP).join hdegree43).join hfirst).join hstrong).join hreg).join hplainP)
    · exact blockPdNb157 z hr hs hp (((((((hcommon.join hnonnegK).join hlargeP).join hdegree43).join hfirst).join hreg).join hweak).join hplainP)
  rcases he with hstrong|hweak
  · exact blockPdxa270 z hr hs hp ((((((hcommon.join hnonnegK).join hlargeP).join hdegree43).join hfirst).join hstrong).join hreg)
  · exact blockPdxb270 z hr hs hp ((((((hcommon.join hnonnegK).join hlargeP).join hdegree43).join hfirst).join hreg).join hweak)

theorem noConditions {z : State} (hz : z.Conditions) : False := by
  have hr := hz.bounds
  have hcommon := hz.all
  have hp := hz.zone
  rcases hz.branches with ⟨hnegK,hsmallP,hsecond⟩|⟨hnonnegK,hbranch⟩
  · exact blockKexx20 z hr hz.interval hp (((hcommon.join hnegK).join hsmallP).join hsecond)
  rcases hbranch with ⟨hsmallP,hsecond,hps,hq,ht⟩|⟨hlargeP,hw,hroutes⟩
  · rcases hz.interval.split 157 with hs|hs
    · rcases hq with hextraD|hotherD
      · exact blockDexu20 z hr hs hp ((((hcommon.join hsmallP).join hsecond).join hnonnegK).join hextraD)
      · exact blockDexv20 z hr hs hp ((((hcommon.join hsmallP).join hsecond).join hnonnegK).join hotherD)
    rcases hs.split 270 with hs|hs
    · have hp' : z.InZone 0 370 := by
        refine ⟨hp.1,?_⟩
        have hh := hs.2
        push_cast at hh ⊢
        linarith
      rcases ht hs with htiltedD|hplainD <;> rcases hq with hextraD|hotherD
      · exact blockDatu157 z hr hs hp' (((((hcommon.join hsmallP).join hsecond).join hnonnegK).join hextraD).join htiltedD)
      · exact blockDatv157 z hr hs hp' (((((hcommon.join hsmallP).join hsecond).join hnonnegK).join hotherD).join htiltedD)
      · exact blockDanu157 z hr hs hp' (((((hcommon.join hsmallP).join hsecond).join hnonnegK).join hextraD).join hplainD)
      · exact blockDanv157 z hr hs hp' (((((hcommon.join hsmallP).join hsecond).join hnonnegK).join hotherD).join hplainD)
    rcases hq with hextraD|hotherD
    · exact blockDexu270 z hr hs hp ((((hcommon.join hsmallP).join hsecond).join hnonnegK).join hextraD)
    · exact blockDexv270 z hr hs hp ((((hcommon.join hsmallP).join hsecond).join hnonnegK).join hotherD)
  rcases hp.split 370 with hp|hp
  · exact casea hz hp hnonnegK hlargeP hw hroutes
  rcases hp.split 380 with hp|hp
  · exact casec hz hp hnonnegK hlargeP hw hroutes
  · exact cased hz hp hnonnegK hlargeP hw hroutes

end State
end

end BDH
