import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.IntegralReduction
import Conjectures.CenterManuscripts.MazurCompositeExclusions.SevenAdicCertificates
import Conjectures.CenterManuscripts.MazurCompositeExclusions.ThreeTorsion
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D01
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D80
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloFactor
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U22
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U33
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U34

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB06.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.XZeroTwentyOneTransfer === -/
section
namespace MazurTorsion.XZeroTwentyOne

private def tVn (t₃ t₇ : ℚ) : ℚ :=
  -3*t₃^2*t₇^4 + 441*t₃^2*t₇^3 + 7203*t₃^2*t₇^2 - 75*t₃*t₇^4 + 18228*t₃*t₇^3 + 583443*t₃*t₇^2
  + 4941258*t₃*t₇ + 17294403*t₃ - 108*t₇^4 + 80703*t₇^3 + 3889620*t₇^2 + 44471322*t₇ + 155649627

private def tVd (t₃ t₇ : ℚ) : ℚ :=
  t₃^2*t₇^4 + 77*t₃^2*t₇^3 + 343*t₃^2*t₇^2 + 21*t₃*t₇^4 - 84*t₃*t₇^3 - 58653*t₃*t₇^2
  - 705894*t₃*t₇ - 2470629*t₃ - 15309*t₇^3 - 592704*t₇^2 - 6353046*t₇ - 22235661

private def tBh (t₃ t₇ : ℚ) : ℚ :=
  1728*t₃^6*t₇^12 + 399168*t₃^6*t₇^11 + 606928896*t₃^6*t₇^10 + 22798359360*t₃^6*t₇^9
  + 307385777664*t₃^6*t₇^8 + 1743275822400*t₃^6*t₇^7 + 3416820611904*t₃^6*t₇^6
  + 108864*t₃^5*t₇^12 - 15023232*t₃^5*t₇^11 + 45793496448*t₃^5*t₇^10 + 2253291094656*t₃^5*t₇^9
  + 45574210785600*t₃^5*t₇^8 + 513359864180352*t₃^5*t₇^7 + 3526158871484928*t₃^5*t₇^6
  + 14063633638596864*t₃^5*t₇^5 + 24611358867544512*t₃^5*t₇^4 + 2856384*t₃^4*t₇^12
  - 1878920064*t₃^4*t₇^11 + 1232503667136*t₃^4*t₇^10 + 82150330248000*t₃^4*t₇^9
  + 2355582599177472*t₃^4*t₇^8 + 40129930507516416*t₃^4*t₇^7 + 445813086158786304*t₃^4*t₇^6
  + 3283858454612367744*t₃^4*t₇^5 + 15652824239758309632*t₃^4*t₇^4
  + 44620393626858200256*t₃^4*t₇^3 + 59091872640974373312*t₃^4*t₇^2 - 3456*t₃^3*t₇^13
  + 41565312*t₃^3*t₇^12 - 44016835968*t₃^3*t₇^11 + 13503719851776*t₃^3*t₇^10
  + 1290424314170880*t₃^3*t₇^9 + 48953055023139456*t₃^3*t₇^8 + 1051362256999953024*t₃^3*t₇^7
  + 14118330102952223232*t₃^3*t₇^6 + 122142658151213763840*t₃^3*t₇^5
  + 673547261914379841408*t₃^3*t₇^4 + 2231019681342910012800*t₃^3*t₇^3
  + 3781879849022359891968*t₃^3*t₇^2 + 1930334506271829528192*t₃^3*t₇ - 93312*t₃^2*t₇^13
  + 351459648*t₃^2*t₇^12 - 346571265600*t₃^2*t₇^11 + 49512122529408*t₃^2*t₇^10
  + 8186345863738560*t₃^2*t₇^9 + 405656549704514304*t₃^2*t₇^8 + 10386607423848433344*t₃^2*t₇^7
  + 158440148288718262848*t₃^2*t₇^6 + 1518112996751977081344*t₃^2*t₇^5
  + 9187026483512485617408*t₃^2*t₇^4 + 33733017581904799393536*t₃^2*t₇^3
  + 67010183574864939335808*t₃^2*t₇^2 + 52119031669339397261184*t₃^2*t₇ - 839808*t₃*t₇^13
  + 1777453632*t₃*t₇^12 - 813511931904*t₃*t₇^11 + 68428126069632*t₃*t₇^10
  + 19412291672855424*t₃*t₇^9 + 1226916153376861248*t₃*t₇^8 + 37163461077392073984*t₃*t₇^7
  + 645671342795038995456*t₃*t₇^6 + 6923779985686730890752*t₃*t₇^5
  + 46817818803346912009920*t₃*t₇^4 + 195169601723877767919744*t₃*t₇^3
  + 459498401656216726874112*t₃*t₇^2 + 469071285024054575350656*t₃*t₇ - 2519424*t₇^13
  + 2422426176*t₇^12 - 612091541376*t₇^11 - 19915919489088*t₇^10 + 5566854451919040*t₇^9
  + 556401147850050048*t₇^8 + 23497472558822492160*t₇^7 + 546769167246385292160*t₇^6
  + 7673913108519029721216*t₇^5 + 66982274293909143859200*t₇^4 + 357810936493775907852864*t₇^3
  + 1076949378881757953611200*t₇^2 + 1407213855072163726051968*t₇

private def tCh (t₃ t₇ : ℚ) : ℚ :=
  144*t₃^4*t₇^8 + 30240*t₃^4*t₇^7 + 2123856*t₃^4*t₇^6 + 29042496*t₃^4*t₇^5 + 118590192*t₃^4*t₇^4
  + 5904*t₃^3*t₇^8 + 799344*t₃^3*t₇^7 + 30129120*t₃^3*t₇^6 - 665557200*t₃^3*t₇^5
  - 18737250336*t₃^3*t₇^4 - 133651146384*t₃^3*t₇^3 - 284735050992*t₃^3*t₇^2 + 59328*t₃^2*t₇^8
  - 634032*t₃^2*t₇^7 - 479003616*t₃^2*t₇^6 - 17486002800*t₃^2*t₇^5 + 112304911824*t₃^2*t₇^4
  + 7455409600464*t₃^2*t₇^3 + 83996840042640*t₃^2*t₇^2 + 390656489961024*t₃^2*t₇
  + 683648857431792*t₃^2 - 24624*t₃*t₇^8 - 86229360*t₃*t₇^7 - 4746669984*t₃*t₇^6
  + 116467669584*t₃*t₇^5 + 9405150947136*t₃*t₇^4 + 181108925189136*t₃*t₇^3
  + 1611885123665712*t₃*t₇^2 + 7031816819298432*t₃*t₇ + 12305679433772256*t₃ + 11664*t₇^8
  + 12328848*t₇^7 + 28881428688*t₇^6 + 2127587911344*t₇^5 + 62495370921312*t₇^4
  + 928660463350704*t₇^3 + 7495650217364400*t₇^2 + 31643175686842944*t₇ + 55375557451975152

private lemma hauptmodulPair_sub {t₃ t₇ : ℚ} (h : HauptmodulPair t₃ t₇) :
    (t₃ + 27) * (t₃ + 3) ^ 3 * t₇ ^ 7 -
      t₃ * (t₇ ^ 2 + 13 * t₇ + 49) *
        (t₇ ^ 2 + 245 * t₇ + 2401) ^ 3 = 0 := by
  unfold HauptmodulPair at h
  linear_combination h

private lemma tVd_ne_zero {t₃ t₇ : ℚ} (h7 : t₇ ≠ 0)
    (hF : (t₃ + 27) * (t₃ + 3) ^ 3 * t₇ ^ 7 -
      t₃ * (t₇ ^ 2 + 13 * t₇ + 49) *
        (t₇ ^ 2 + 245 * t₇ + 2401) ^ 3 = 0) :
    tVd t₃ t₇ ≠ 0 := by
  intro h0
  have hR :
      (-27 : ℚ) * t₇ ^ 6 * (t₇ ^ 2 + 245 * t₇ + 2401) ^ 4 *
        (t₇ ^ 4 - 490 * t₇ ^ 3 - 21609 * t₇ ^ 2 -
          235298 * t₇ - 823543) ^ 4 = 0 := by
    have hVd0 : tVd t₃ t₇ = 0 := h0
    unfold tVd at hVd0
    linear_combination
      (-t₃^3*t₇^27 + 722*t₃^3*t₇^26 + 50372*t₃^3*t₇^25 - 66059056*t₃^3*t₇^24 - 7107058441*t₃^3*t₇^23
      - 312300682288*t₃^3*t₇^22 - 7478532217275*t₃^3*t₇^21 - 110148398595060*t₃^3*t₇^20
      - 1135553043257241*t₃^3*t₇^19 - 10591131505609984*t₃^3*t₇^18 - 107508530392659235*t₃^3*t₇^17
      - 952854585291599872*t₃^3*t₇^16 - 5653852011945078928*t₃^3*t₇^15
      - 18990559378831656238*t₃^3*t₇^14 - 27368747340080916343*t₃^3*t₇^13 - 36*t₃^2*t₇^27
      + 25263*t₃^2*t₇^26 + 2333898*t₃^2*t₇^25 - 2337201657*t₃^2*t₇^24 - 303711599394*t₃^2*t₇^23
      - 16808988637854*t₃^2*t₇^22 - 538864923359826*t₃^2*t₇^21 - 11269551463707537*t₃^2*t₇^20
      - 164028637724572278*t₃^2*t₇^19 - 1731719179920662982*t₃^2*t₇^18
      - 13563336963125216358*t₃^2*t₇^17 - 78452081906531701473*t₃^2*t₇^16
      - 319875796691941138866*t₃^2*t₇^15 - 819386782610177638269*t₃^2*t₇^14
      - 985274904242912988348*t₃^2*t₇^13 - 270*t₃*t₇^27 + 168696*t₃*t₇^26 + 31807188*t₃*t₇^25
      - 15987468042*t₃*t₇^24 - 3608901781191*t₃*t₇^23 - 319347051257052*t₃*t₇^22
      - 16063779441281607*t₃*t₇^21 - 522437927264509662*t₃*t₇^20 - 11712446127453853908*t₃*t₇^19
      - 187402386367907142012*t₃*t₇^18 - 2176384900156015796919*t₃*t₇^17
      - 18403211530811616132330*t₃*t₇^16 - 112160683054949431594230*t₃*t₇^15
      - 479688124808549637755712*t₃*t₇^14 - 1364852061102495217109067*t₃*t₇^13
      - 2317366574779331348594496*t₃*t₇^12 - 1774233783815425563767661*t₃*t₇^11 + t₇^28 - 730*t₇^27
      - 44544*t₇^26 + 66423791*t₇^25 + 6576483403*t₇^24 + 258964978734*t₇^23 + 5269532945859*t₇^22
      + 52622752261086*t₇^21 + 3661321583279934*t₇^20 + 1073587261412828120*t₇^19
      + 122059778613488543191*t₇^18 + 7642670479849219158183*t₇^17 + 305275283347479111767275*t₇^16
      + 8371634189260220187178436*t₇^15 + 164357255777180700772910358*t₇^14
      + 2366365281042235654418030388*t₇^13 + 25275312047619358432490344401*t₇^12
      + 200403254349519948278684845272*t₇^11 + 1166472038252684806461733050283*t₇^10
      + 4852381874481682782445639560965*t₇^9 + 13683858883882176807722657100390*t₇^8
      + 23486758920471216464328492808466*t₇^7 + 18562115921017574302453163671207*t₇^6) * hVd0 +
      (t₃*t₇^24 - 645*t₃*t₇^23 - 105623*t₃*t₇^22 + 61932766*t₃*t₇^21 + 12176328157*t₃*t₇^20
      + 882202438453*t₃*t₇^19 + 33963405798714*t₃*t₇^18 + 793114513350019*t₃*t₇^17
      + 12182116285602186*t₃*t₇^16 + 135809616554523121*t₃*t₇^15 + 1312520350161861666*t₃*t₇^14
      + 12863769531950585479*t₃*t₇^13 + 115899081004080386677*t₃*t₇^12
      + 781166287053621489790*t₃*t₇^11 + 3428913059607280518973*t₃*t₇^10
      + 8621155412125488648045*t₃*t₇^9 + 9387480337647754305649*t₃*t₇^8 + 21*t₇^24 - 14517*t₇^23
      - 1520190*t₇^22 + 1352359722*t₇^21 + 191688706629*t₇^20 + 11361254869377*t₇^19
      + 382106898071556*t₇^18 + 8163021599986995*t₇^17 + 116004298635345834*t₇^16
      + 954097380628090461*t₇^15 - 5548536854970013359*t₇^14 - 430225310620203854553*t₇^13
      - 9708209423065000519791*t₇^12 - 133783384118825971028646*t₇^11
      - 1220509287630908464316085*t₇^10 - 7414768398122061936561903*t₇^9
      - 28979151802318617541538463*t₇^8 - 66238061262442554380659344*t₇^7
      - 67618020872076774263589747*t₇^6) * hF
  have h1 : (-27 : ℚ) * t₇ ^ 6 ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact h7 (pow_eq_zero_iff (by norm_num) |>.mp h)
  have h2 := pow_ne_zero 4 (MazurTorsion.levelSevenQuadratic_ne_zero t₇)
  have h3 := pow_ne_zero 4 (MazurTorsion.levelSevenQuartic_ne_zero t₇)
  exact mul_ne_zero (mul_ne_zero h1 h2) h3 hR

private lemma tCh_ne_zero {t₃ t₇ : ℚ} (hVd : tVd t₃ t₇ ≠ 0) :
    tCh t₃ t₇ ≠ 0 := by
  have hsq : tCh t₃ t₇ =
      (tVn t₃ t₇ + 9 * tVd t₃ t₇) ^ 2 + 108 * tVd t₃ t₇ ^ 2 := by
    unfold tCh tVn tVd
    ring
  have hpos : 0 < tCh t₃ t₇ := by
    rw [hsq]
    have h108 : 0 < 108 * tVd t₃ t₇ ^ 2 := by positivity
    nlinarith [sq_nonneg (tVn t₃ t₇ + 9 * tVd t₃ t₇)]
  exact hpos.ne'

private lemma tBh_eq (t₃ t₇ : ℚ) :
    tBh t₃ t₇ =
      2 * (tVn t₃ t₇ + 3 * tVd t₃ t₇) ^ 3 * t₇ +
        9 * (tVn t₃ t₇ + 7 * tVd t₃ t₇) *
          (tVn t₃ t₇ ^ 2 - 6 * tVn t₃ t₇ * tVd t₃ t₇ +
            21 * tVd t₃ t₇ ^ 2) := by
  unfold tBh tVn tVd
  ring

private lemma tCh_eq (t₃ t₇ : ℚ) :
    tCh t₃ t₇ =
      tVn t₃ t₇ ^ 2 + 18 * tVn t₃ t₇ * tVd t₃ t₇ +
        189 * tVd t₃ t₇ ^ 2 := by
  unfold tCh tVn tVd
  ring

private lemma transfer_on_curve {t₃ t₇ : ℚ}
    (hVd : tVd t₃ t₇ ≠ 0)
    (hF : (t₃ + 27) * (t₃ + 3) ^ 3 * t₇ ^ 7 -
      t₃ * (t₇ ^ 2 + 13 * t₇ + 49) *
        (t₇ ^ 2 + 245 * t₇ + 2401) ^ 3 = 0) :
    OnFullTwoCurve (tVn t₃ t₇ / tVd t₃ t₇)
      (-(tBh t₃ t₇) / (tVd t₃ t₇ * tCh t₃ t₇)) := by
  have hCh := tCh_ne_zero hVd
  have key : tVd t₃ t₇ * tBh t₃ t₇ ^ 2 - tCh t₃ t₇ ^ 2 *
      (tVn t₃ t₇ ^ 3 - 2 * tVn t₃ t₇ ^ 2 * tVd t₃ t₇ -
        63 * tVn t₃ t₇ * tVd t₃ t₇ ^ 2) = 0 := by
    unfold tVn tVd tBh tCh
    linear_combination
      (2097546264576*t₃^10*t₇^19 + 739909444829184*t₃^10*t₇^18 + 438272197541756928*t₃^10*t₇^17
      + 58911128569895583744*t₃^10*t₇^16 + 3242937148286059413504*t₃^10*t₇^15
      + 96977711037688506482688*t₃^10*t₇^14 + 1773848586035742849368064*t₃^10*t₇^13
      + 20872272067975812863361024*t₃^10*t₇^12 + 159509504110537202457378816*t₃^10*t₇^11
      + 768962065942018392114069504*t₃^10*t₇^10 + 2134795537176141711818096640*t₃^10*t₇^9
      + 2615124533040773596977168384*t₃^10*t₇^8 - 112368549888*t₃^9*t₇^20
      + 230748817195008*t₃^9*t₇^19 + 41015862108684288*t₃^9*t₇^18 + 52759075389262921728*t₃^9*t₇^17
      + 7770348868693581692928*t₃^9*t₇^16 + 462648441143233097367552*t₃^9*t₇^15
      + 15242266292231763409895424*t₃^9*t₇^14 + 316574731078980592349085696*t₃^9*t₇^13
      + 4425659971923089636707074048*t₃^9*t₇^12 + 43082036662684503933113204736*t₃^9*t₇^11
      + 296068911471417894437947834368*t₃^9*t₇^10 + 1429298982027856279605011152896*t₃^9*t₇^9
      + 4695456099074708993372505833472*t₃^9*t₇^8 + 9610582658924842968891093811200*t₃^9*t₇^7
      + 9418371005746346109513271934976*t₃^9*t₇^6 + 2006581248*t₃^8*t₇^21
      - 11758064467968*t₃^8*t₇^20 + 12467037780836352*t₃^8*t₇^19 - 1214243362395979776*t₃^8*t₇^18
      + 2615762517710876835840*t₃^8*t₇^17 + 431290265795941358370816*t₃^8*t₇^16
      + 27753685724753029236916224*t₃^8*t₇^15 + 997308144130614269453402112*t₃^8*t₇^14
      + 22997960971429082970814414848*t₃^8*t₇^13 + 365664667566950842964687880192*t₃^8*t₇^12
      + 4178637603688121648444509913088*t₃^8*t₇^11 + 35160667387700984395735503863808*t₃^8*t₇^10
      + 220434984427176187896627000115200*t₃^8*t₇^9 + 1030128935059157209132470352478208*t₃^8*t₇^8
      + 3541691921466983130895745891303424*t₃^8*t₇^7 + 8655482954280892074642696908242944*t₃^8*t₇^6
      + 13845005378447128780984509744414720*t₃^8*t₇^5
      + 11306754392398488504470682957938688*t₃^8*t₇^4 - 11943936*t₃^7*t₇^22
      + 182336126976*t₃^7*t₇^21 - 546174443372544*t₃^7*t₇^20 + 461347735914971136*t₃^7*t₇^19
      - 157568175172217585664*t₃^7*t₇^18 + 68389999420252347629568*t₃^7*t₇^17
      + 13121095530103620629004288*t₃^7*t₇^16 + 915637388815944990765416448*t₃^7*t₇^15
      + 35687011691763318773342453760*t₃^7*t₇^14 + 900913592741289051807585239040*t₃^7*t₇^13
      + 15881241389335794424911733899264*t₃^7*t₇^12 + 204309727988297275387222223192064*t₃^7*t₇^11
      + 1971240063149127360810210169503744*t₃^7*t₇^10
      + 14496950934449625489479666447745024*t₃^7*t₇^9
      + 81892089305423685090946046869733376*t₃^7*t₇^8
      + 355346360381314487355357496240963584*t₃^7*t₇^7
      + 1175060297468678985350325382560104448*t₃^7*t₇^6
      + 2910143213853039541269716256555171840*t₃^7*t₇^5
      + 5236911742745899925654004656685268992*t₃^7*t₇^4
      + 6463694594321135928389073757621616640*t₃^7*t₇^3
      + 4524586216024795149872351630335131648*t₃^7*t₇^2 - 895795200*t₃^6*t₇^22
      + 7070690672640*t₃^6*t₇^21 - 15080556932775936*t₃^6*t₇^20 + 12347741460530036736*t₃^6*t₇^19
      - 5357105599816830763008*t₃^6*t₇^18 + 994558442803923655655424*t₃^6*t₇^17
      + 239086434651971552960348160*t₃^6*t₇^16 + 18260007641539565220666998784*t₃^6*t₇^15
      + 771064401167001337595310784512*t₃^6*t₇^14 + 21142156857082077512089716424704*t₃^6*t₇^13
      + 406988827360204675025974284140544*t₃^6*t₇^12 + 5755116918087277565159091632504832*t₃^6*t₇^11
      + 61477791119252577997011345362927616*t₃^6*t₇^10
      + 504553128307724612848897555811205120*t₃^6*t₇^9
      + 3208270316023043939624579693965246464*t₃^6*t₇^8
      + 15815932329651898045729991971724918784*t₃^6*t₇^7
      + 59966407940896015881532313527340679168*t₃^6*t₇^6
      + 171409242838312881800377138266538475520*t₃^6*t₇^5
      + 354506323842066009324921558121730654208*t₃^6*t₇^4
      + 484777094574085194629180531821621248000*t₃^6*t₇^3
      + 339343966201859636240426372275134873600*t₃^6*t₇^2 - 28056305664*t₃^5*t₇^22
      + 154323225575424*t₃^5*t₇^21 - 273585549199785984*t₃^5*t₇^20
      + 222751378437484216320*t₃^5*t₇^19 - 89956889213643190222848*t₃^5*t₇^18
      + 7568384457564753693179904*t₃^5*t₇^17 + 2683265070647228518541131776*t₃^5*t₇^16
      + 228256796916248309783687135232*t₃^5*t₇^15 + 10485098567461088020023646076928*t₃^5*t₇^14
      + 311506379355988176999918364753920*t₃^5*t₇^13 + 6497736782839595009402188763086848*t₃^5*t₇^12
      + 99675104446903653869821709692796928*t₃^5*t₇^11
      + 1156607794745529459012286973283778560*t₃^5*t₇^10
      + 10323023655255539198261990765823590400*t₃^5*t₇^9
      + 71425424268309415608265156680786739200*t₃^5*t₇^8
      + 382937693071206110783166457653392769024*t₃^5*t₇^7
      + 1575001390877712202553337667851476877312*t₃^5*t₇^6
      + 4853210879104133463975333815169955430400*t₃^5*t₇^5
      + 10682288000683516183613019373513213231104*t₃^5*t₇^4
      + 15183218602060348295785934256653177487360*t₃^5*t₇^3
      + 10628253021442243807050153979657224241152*t₃^5*t₇^2 - 478892113920*t₃^4*t₇^22
      + 2084399693660160*t₃^4*t₇^21 - 3284759538424627200*t₃^4*t₇^20
      + 2481606384765330751488*t₃^4*t₇^19 - 803947545308973425246208*t₃^4*t₇^18
      + 20474889175995078588825600*t₃^4*t₇^17 + 18430925380530906394150207488*t₃^4*t₇^16
      + 1797862098344693630000350298112*t₃^4*t₇^15 + 90734849418294816782601583411200*t₃^4*t₇^14
      + 2928893389513467864828735521193984*t₃^4*t₇^13
      + 66071735916445872062040396968902656*t₃^4*t₇^12
      + 1093041285498114797062439571081166848*t₃^4*t₇^11
      + 13646264331794671377015794144986742784*t₃^4*t₇^10
      + 130717414737834265776851489399126556672*t₃^4*t₇^9
      + 967724740245260378333016153843906281472*t₃^4*t₇^8
      + 5528757525291704539057903723470377779200*t₃^4*t₇^7
      + 24093729364441388946422092996721595236352*t₃^4*t₇^6
      + 78025967992436745551685853184491607654400*t₃^4*t₇^5
      + 178404726589012809720419856943423987630080*t₃^4*t₇^4
      + 259161834759305945048759912311838719180800*t₃^4*t₇^3
      + 181413284331514161534131938618287103426560*t₃^4*t₇^2 - 4832456785920*t₃^3*t₇^22
      + 17711189212889088*t₃^3*t₇^21 - 24700050038685450240*t₃^3*t₇^20
      + 15709782249425007378432*t₃^3*t₇^19 - 3723749961745588833042432*t₃^3*t₇^18
      - 78623059464573359520153600*t₃^3*t₇^17 + 74649920152290414387490750464*t₃^3*t₇^16
      + 8734496238417517445745671602176*t₃^3*t₇^15 + 492306546047848398307029773205504*t₃^3*t₇^14
      + 17399657009907001317104886008807424*t₃^3*t₇^13
      + 425688622611874265643161822628691968*t₃^3*t₇^12
      + 7589222569433470582074439462052855808*t₃^3*t₇^11
      + 101573998431812466970954093149064937472*t₃^3*t₇^10
      + 1037864825518572311292149170546656608256*t₃^3*t₇^9
      + 8153012319881806623250155385136098344960*t₃^3*t₇^8
      + 49134513490802651633138832045699442999296*t₃^3*t₇^7
      + 224299407289681698047769278280836352098304*t₃^3*t₇^6
      + 754491947787981588044445549396402973409280*t₃^3*t₇^5
      + 1773429392469218075209595519541538039775232*t₃^3*t₇^4
      + 2615178514389359990946577296964917984460800*t₃^3*t₇^3
      + 1830624960072551993662604107875442589122560*t₃^3*t₇^2 - 28916376551424*t₃^2*t₇^22
      + 90581607463550976*t₃^2*t₇^21 - 105726224675557785600*t₃^2*t₇^20
      + 52167729050529547714560*t₃^2*t₇^19 - 8836998227290356327235584*t₃^2*t₇^18
      - 669771533230141930933911552*t₃^2*t₇^17 + 163775851583874814338077786112*t₃^2*t₇^16
      + 24755837874904812574795011784704*t₃^2*t₇^15 + 1595766750103211912713432611864576*t₃^2*t₇^14
      + 62534979685060018732782796101746688*t₃^2*t₇^13
      + 1670998327978358678358980478750474240*t₃^2*t₇^12
      + 32212178707642674451189114783893258240*t₃^2*t₇^11
      + 462429005743388063206307170937446907904*t₃^2*t₇^10
      + 5031394561830944113502037302904861818880*t₃^2*t₇^9
      + 41789847403477109024005317374403555065856*t₃^2*t₇^8
      + 264339509124832535995294588525929686040576*t₃^2*t₇^7
      + 1256631594795987552096298221228492568412160*t₃^2*t₇^6
      + 4363972301925621022536052328421121072988160*t₃^2*t₇^5
      + 10488710129810606652650071065691651589357568*t₃^2*t₇^4
      + 15648662786102818972853303068865752479989760*t₃^2*t₇^3
      + 10954063950271973280997312148206026735992832*t₃^2*t₇^2 - 95212459376640*t₃*t₇^22
      + 245762400142983168*t₃*t₇^21 - 221852932981699461120*t₃*t₇^20
      + 84976677179545131122688*t₃*t₇^19 - 9555565636375870492459008*t₃*t₇^18
      - 1567307817878608724169129984*t₃*t₇^17 + 160608086129358775712500383744*t₃*t₇^16
      + 36363797611055832772101151457280*t₃*t₇^15 + 2769571985116461324149364163559424*t₃*t₇^14
      + 122477146395305193238087215842623488*t₃*t₇^13
      + 3614635607639829068055069514824302592*t₃*t₇^12
      + 75875611566326174944647800900777312256*t₃*t₇^11
      + 1172911574554569565829422597835299307520*t₃*t₇^10
      + 13608567707593933459291027408442519519232*t₃*t₇^9
      + 119442399211120492423823923859442343575552*t₃*t₇^8
      + 791375946291602307436692353481365590573056*t₃*t₇^7
      + 3905961315387513846749870695609009116856320*t₃*t₇^6
      + 13957140095519983171260831969588688133652480*t₃*t₇^5
      + 34199499888669746753436016628658673348165632*t₃*t₇^4
      + 51526084783509281983785266202362843531673600*t₃*t₇^3
      + 36068259348456497388649686341653990472171520*t₃*t₇^2 - 133297443127296*t₇^22
      + 251170467835576320*t₇^21 - 178131371635946373120*t₇^20 + 52995836789504550273024*t₇^19
      - 3002434806301717037432832*t₇^18 - 1198687168442983049952952320*t₇^17
      + 37066166368302612026770292736*t₇^16 + 20563438813499713137470963122176*t₇^15
      + 1934566115791522972447398593544192*t₇^14 + 98690092793766702399558623332368384*t₇^13
      + 3266146887734971878363719331800039424*t₇^12 + 75468696902357175030628133141094825984*t₇^11
      + 1265324795296824716070550140198591774720*t₇^10
      + 15720414105830059955667228100656873799680*t₇^9
      + 146055055419029910917215058370096620077056*t₇^8
      + 1013494172416968019026522471207848648441856*t₇^7
      + 5186787227481860585105269747457360574038016*t₇^6
      + 19035250813399722248903594802788772266803200*t₇^5
      + 47467091165869571198940141150503239939178496*t₇^4
      + 72136518696912994777299372683307980944343040*t₇^3
      + 50495563087839096344109560878315586661040128*t₇^2) * hF
  unfold OnFullTwoCurve
  field_simp
  linear_combination key

private lemma transfer_W_cleared {t₃ t₇ w : ℚ}
    (hVd : tVd t₃ t₇ ≠ 0)
    (hW : -(tBh t₃ t₇) / (tVd t₃ t₇ * tCh t₃ t₇) = w) :
    tBh t₃ t₇ = -(w * (tVd t₃ t₇ * tCh t₃ t₇)) := by
  have hCh := tCh_ne_zero hVd
  field_simp at hW
  linarith [hW]

private lemma transfer_V_cleared {t₃ t₇ v : ℚ}
    (hVd : tVd t₃ t₇ ≠ 0)
    (hV : tVn t₃ t₇ / tVd t₃ t₇ = v) :
    tVn t₃ t₇ = v * tVd t₃ t₇ := by
  field_simp at hV
  linear_combination hV

private lemma resultant_S {t₃ t₇ : ℚ}
    (hS : tVn t₃ t₇ + 3 * tVd t₃ t₇ = 0)
    (hF : (t₃ + 27) * (t₃ + 3) ^ 3 * t₇ ^ 7 -
      t₃ * (t₇ ^ 2 + 13 * t₇ + 49) *
        (t₇ ^ 2 + 245 * t₇ + 2401) ^ 3 = 0) :
    (186624 : ℚ) * t₇ ^ 6 * (t₇ + 8) *
      (t₇ ^ 2 + 245 * t₇ + 2401) ^ 4 *
      (t₇ ^ 4 - 490 * t₇ ^ 3 - 21609 * t₇ ^ 2 -
        235298 * t₇ - 823543) ^ 4 = 0 := by
  have hS' : tVn t₃ t₇ + 3 * tVd t₃ t₇ = 0 := hS
  unfold tVn tVd at hS'
  linear_combination
    (1728*t₃^3*t₇^26 - 2540160*t₃^3*t₇^25 + 829192896*t₃^3*t₇^24 + 191506218624*t₃^3*t₇^23
      - 72238503915648*t₃^3*t₇^22 - 9768062550137472*t₃^3*t₇^21 - 512272687646470464*t₃^3*t₇^20
      - 14828953620174793344*t₃^3*t₇^19 - 265809707586300028032*t₃^3*t₇^18
      - 3087363709352832126336*t₃^3*t₇^17 - 23389527956565264701760*t₃^3*t₇^16
      - 112077585109048061381760*t₃^3*t₇^15 - 309818688256628639274816*t₃^3*t₇^14
      - 378345563229278587525632*t₃^3*t₇^13 + 46656*t₃^2*t₇^26 - 79035264*t₃^2*t₇^25
      + 29770929216*t₃^2*t₇^24 + 5814714294144*t₃^2*t₇^23 - 2632631108284800*t₃^2*t₇^22
      - 348775042087124352*t₃^2*t₇^21 - 18251232847064925120*t₃^2*t₇^20
      - 529010611132640337792*t₃^2*t₇^19 - 9502255799704815025536*t₃^2*t₇^18
      - 110592962311867462965888*t₃^2*t₇^17 - 839298750511942159685568*t₃^2*t₇^16
      - 4027347487972967438706048*t₃^2*t₇^15 - 11144786271960407781016512*t₃^2*t₇^14
      - 13620440276254029150922752*t₃^2*t₇^13 + 46656*t₃*t₇^26 - 305472384*t₃*t₇^25
      + 193001610816*t₃*t₇^24 + 17458780300416*t₃*t₇^23 - 17615536068961152*t₃*t₇^22
      - 1977881599100856960*t₃*t₇^21 - 87342461760161861568*t₃*t₇^20
      - 1912202272988684304768*t₃*t₇^19 - 17885672193474237237120*t₃*t₇^18
      + 97123854721708642794624*t₃*t₇^17 + 4773261784406817933661248*t₃*t₇^16
      + 61395864755245964127434880*t₃*t₇^15 + 434090728268649616555524672*t₃*t₇^14
      + 1809816001707254123428860672*t₃*t₇^13 + 4171259834602796427470092800*t₃*t₇^12
      + 4087834637910740498920690944*t₃*t₇^11 - 1728*t₇^27 + 1263168*t₇^26 + 381834432*t₇^25
      - 94312838592*t₇^24 - 172821757864896*t₇^23 - 11566297811117952*t₇^22
      + 15847517945621569536*t₇^21 + 3599307005241853209024*t₇^20 + 357513203103197810010048*t₇^19
      + 21014700823844776432742400*t₇^18 + 821959741015387025158513728*t₇^17
      + 22769279520644679783293397312*t₇^16 + 463588727115045738844491747264*t₇^15
      + 7094481933943218334485894925248*t₇^14 + 82594250424907694278246695768192*t₇^13
      + 734040721515830689739913795908352*t₇^12 + 4954574923209052045476998692077504*t₇^11
      + 25010823723136293013648376202937728*t₇^10 + 91627732517160407385007031230396224*t₇^9
      + 230498897425630124232029345680397184*t₇^8 + 356756291628112464797516151408079680*t₇^7
      + 256602690492146947157112534590765568*t₇^6) * hS' +
    (-1161216*t₃*t₇^22 + 1692762624*t₃*t₇^21 - 536307028992*t₃*t₇^20 - 135518094835200*t₃*t₇^19
      + 46967795439602688*t₃*t₇^18 + 7158805397925995520*t₃*t₇^17 + 424657937011159821312*t₃*t₇^16
      + 14182085597463205986816*t₃*t₇^15 + 300696069699272517645312*t₃*t₇^14
      + 4262853925535525019657216*t₃*t₇^13 + 41132940842204371943580672*t₃*t₇^12
      + 267858731331725556273431040*t₃*t₇^11 + 1130820839126138086887324672*t₃*t₇^10
      + 2804675660218642169327510016*t₃*t₇^9 + 3114540676503421332511002624*t₃*t₇^8 + 20736*t₇^23
      - 51093504*t₇^22 + 46696269312*t₇^21 - 11625694553088*t₇^20 - 3914016294085632*t₇^19
      + 1131411430679878656*t₇^18 + 196662181044870374400*t₇^17 + 13061332819820635499520*t₇^16
      + 495597440761487627076864*t₇^15 + 12241954915828925988105216*t₇^14
      + 209542498266477588439901184*t₇^13 + 2567861975366128770154398720*t₇^12
      + 22858692514880794412735720448*t₇^11 + 147720485016113073156332706816*t₇^10
      + 680582754613792265106020341248*t₇^9 + 2136574904081347034102547800064*t₇^8
      + 4130075595835818150742871417088*t₇^7 + 3739006082142357309679458650112*t₇^6) * hF

theorem hauptmodulPair_t₃_cases {t₃ t₇ : ℚ}
    (h3 : t₃ ≠ 0) (h7 : t₇ ≠ 0)
    (hpair : HauptmodulPair t₃ t₇) :
    t₃ = -18 ∨ t₃ = -1152 ∨ t₃ = -81 / 2 ∨ t₃ = -81 / 128 := by
  have hF := hauptmodulPair_sub hpair
  have hVd := tVd_ne_zero h7 hF
  have hVd3 : tVd t₃ t₇ ^ 3 ≠ 0 := pow_ne_zero 3 hVd
  have hOn := transfer_on_curve hVd hF
  rcases fullTwo_affine_classification_unconditional hOn with
      ⟨hV, hW⟩ | ⟨hV, hW⟩ | ⟨hV, hW⟩ | ⟨hV, hW⟩ |
        ⟨hV, hW⟩ | ⟨hV, hW⟩ | ⟨hV, hW⟩
  ·
    left
    have hBh := transfer_W_cleared hVd hW
    rw [tBh_eq, tCh_eq, transfer_V_cleared hVd hV] at hBh
    have hlin : tVd t₃ t₇ ^ 3 * (54 * t₇ + 1323) = 0 := by
      linear_combination hBh
    have ht₇ : t₇ = -49 / 2 := by
      rcases mul_eq_zero.mp hlin with h | h
      · exact absurd h hVd3
      · linarith
    subst ht₇
    have hVn := transfer_V_cleared hVd hV
    have hfac : (-51883209 / 16 : ℚ) * ((t₃ - 3) * (t₃ + 18)) = 0 := by
      unfold tVn tVd at hVn
      linear_combination hVn
    have hor : t₃ = 3 ∨ t₃ = -18 := by
      rcases mul_eq_zero.mp hfac with h | h
      · norm_num at h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    rcases hor with rfl | h
    · exfalso
      norm_num at hF
    · exact h
  ·
    right; left
    have hBh := transfer_W_cleared hVd hW
    rw [tBh_eq, tCh_eq, transfer_V_cleared hVd hV] at hBh
    have hlin : tVd t₃ t₇ ^ 3 * (3456 * t₇ + 6912) = 0 := by
      linear_combination hBh
    have ht₇ : t₇ = -2 := by
      rcases mul_eq_zero.mp hlin with h | h
      · exact absurd h hVd3
      · linarith
    subst ht₇
    have hVn := transfer_V_cleared hVd hV
    have hfac : ((t₃ + 1152) * (127 * t₃ + 1131) : ℚ) * 144 = 0 := by
      unfold tVn tVd at hVn
      linear_combination hVn
    have hor : t₃ = -1152 ∨ t₃ = -1131 / 127 := by
      rcases mul_eq_zero.mp hfac with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · norm_num at h
    rcases hor with h | rfl
    · exact h
    · exfalso
      norm_num at hF
  ·
    exfalso
    have hBh := transfer_W_cleared hVd hW
    rw [tBh_eq, tCh_eq, transfer_V_cleared hVd hV] at hBh
    have hlin : tVd t₃ t₇ ^ 3 * (128 * t₇) = 0 := by
      linear_combination -hBh
    rcases mul_eq_zero.mp hlin with h | h
    · exact hVd3 h
    · exact h7 (by linarith)
  ·
    exfalso
    have hBh := transfer_W_cleared hVd hW
    rw [tBh_eq, tCh_eq, transfer_V_cleared hVd hV] at hBh
    have hlin : tVd t₃ t₇ ^ 3 * 3456 = 0 := by
      linear_combination hBh
    rcases mul_eq_zero.mp hlin with h | h
    · exact hVd3 h
    · norm_num at h
  ·
    right; right; right
    have hVn := transfer_V_cleared hVd hV
    have hS : tVn t₃ t₇ + 3 * tVd t₃ t₇ = 0 := by
      rw [hVn]
      ring
    have hres := resultant_S hS hF
    have ht₇ : t₇ = -8 := by
      have h1 : (186624 : ℚ) * t₇ ^ 6 ≠ 0 := by
        intro h
        rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · exact h7 (pow_eq_zero_iff (by norm_num) |>.mp h)
      have h2 := pow_ne_zero 4 (MazurTorsion.levelSevenQuadratic_ne_zero t₇)
      have h3 := pow_ne_zero 4 (MazurTorsion.levelSevenQuartic_ne_zero t₇)
      have hfac :
          ((186624 : ℚ) * t₇ ^ 6 * (t₇ + 8)) *
            ((t₇ ^ 2 + 245 * t₇ + 2401) ^ 4 *
              (t₇ ^ 4 - 490 * t₇ ^ 3 - 21609 * t₇ ^ 2 -
                235298 * t₇ - 823543) ^ 4) = 0 := by
        linear_combination hres
      rcases mul_eq_zero.mp hfac with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h h1
        · linarith
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h h2
        · exact absurd h h3
    subst ht₇
    have hfac : (12 : ℚ) * ((119 * t₃ + 2607) * (128 * t₃ + 81)) = 0 := by
      have hS' : tVn t₃ (-8) + 3 * tVd t₃ (-8) = 0 := hS
      unfold tVn tVd at hS'
      linear_combination hS'
    have hor : t₃ = -2607 / 119 ∨ t₃ = -81 / 128 := by
      rcases mul_eq_zero.mp hfac with h | h
      · norm_num at h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    rcases hor with rfl | h
    · exfalso
      norm_num at hF
    · exact h
  ·
    right; right; left
    have hBh := transfer_W_cleared hVd hW
    rw [tBh_eq, tCh_eq, transfer_V_cleared hVd hV] at hBh
    have hlin : tVd t₃ t₇ ^ 3 * (27648 * t₇ + 169344) = 0 := by
      linear_combination hBh
    have ht₇ : t₇ = -49 / 8 := by
      rcases mul_eq_zero.mp hlin with h | h
      · exact absurd h hVd3
      · linarith
    subst ht₇
    have hVn := transfer_V_cleared hVd hV
    have hfac : (17294403 / 1024 : ℚ) *
        ((2 * t₃ + 81) * (7 * t₃ + 39)) = 0 := by
      unfold tVn tVd at hVn
      linear_combination hVn
    have hor : t₃ = -81 / 2 ∨ t₃ = -39 / 7 := by
      rcases mul_eq_zero.mp hfac with h | h
      · norm_num at h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    rcases hor with h | rfl
    · exact h
    · exfalso
      norm_num at hF
  ·
    exfalso
    have hBh := transfer_W_cleared hVd hW
    rw [tBh_eq, tCh_eq, transfer_V_cleared hVd hV] at hBh
    have hlin : tVd t₃ t₇ ^ 3 * (27648 * t₇) = 0 := by
      linear_combination hBh
    rcases mul_eq_zero.mp hlin with h | h
    · exact hVd3 h
    · exact h7 (by linarith)

end MazurTorsion.XZeroTwentyOne
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.XZeroTwentyOneTransfer === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFive === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def orderFiveCurve (c : ℚ) : WeierstrassCurve ℚ :=
  tateNormalCurve c c

@[simp] lemma orderFiveCurve_a₁ (c : ℚ) : (orderFiveCurve c).a₁ = 1 - c := rfl
@[simp] lemma orderFiveCurve_a₂ (c : ℚ) : (orderFiveCurve c).a₂ = -c := rfl
@[simp] lemma orderFiveCurve_a₃ (c : ℚ) : (orderFiveCurve c).a₃ = -c := rfl
@[simp] lemma orderFiveCurve_a₄ (c : ℚ) : (orderFiveCurve c).a₄ = 0 := rfl
@[simp] lemma orderFiveCurve_a₆ (c : ℚ) : (orderFiveCurve c).a₆ = 0 := rfl

theorem orderFiveCurve_discriminant (c : ℚ) :
    (orderFiveCurve c).Δ = c ^ 5 * (c ^ 2 - 11 * c - 1) := by
  simp only [orderFiveCurve, tateNormalCurve, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

def orderFiveC4Polynomial (c : ℚ) : ℚ :=
  c ^ 4 - 12 * c ^ 3 + 14 * c ^ 2 + 12 * c + 1

theorem orderFiveCurve_c₄ (c : ℚ) :
    (orderFiveCurve c).c₄ = orderFiveC4Polynomial c := by
  simp only [orderFiveCurve, tateNormalCurve, orderFiveC4Polynomial,
    WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]
  ring

theorem tateNormalCurve_parameters_eq_of_order_five
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 5) :
    b = c := by
  let W := tateNormalCurve b c
  let P : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  obtain ⟨hns₂, hdouble⟩ := two_mul_origin_coordinates b c hb h00
  obtain ⟨hns₃, htriple⟩ := three_mul_origin_coordinates b c hb h00
  have hfive : (5 : ℕ) • P = 0 := by
    rw [← horder]
    exact addOrderOf_nsmul_eq_zero P
  have hsum : P + P + P + (P + P) = 0 := by
    rw [← hfive]
    abel
  rw [htriple, hdouble, add_eq_zero_iff_eq_neg,
    WeierstrassCurve.Affine.Point.neg_some,
    WeierstrassCurve.Affine.Point.some.injEq] at hsum
  exact hsum.1.symm

theorem five_nsmul_orderFiveOrigin
    (c : ℚ) (hc : c ≠ 0)
    (h00 : (orderFiveCurve c).toAffine.Nonsingular 0 0) :
    (5 : ℕ) •
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (orderFiveCurve c).toAffine.Point) = 0 := by
  change (5 : ℕ) •
      (WeierstrassCurve.Affine.Point.some 0 0 h00 :
        (tateNormalCurve c c).toAffine.Point) = 0
  let P : (tateNormalCurve c c).toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  obtain ⟨h₂, hdouble⟩ :=
    two_mul_origin_coordinates c c hc h00
  obtain ⟨h₃, htriple⟩ :=
    three_mul_origin_coordinates c c hc h00
  have hneg :
      WeierstrassCurve.Affine.Point.some c (c - c) h₃ =
        -(WeierstrassCurve.Affine.Point.some c (c * c) h₂) := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    exact WeierstrassCurve.Affine.Point.some_eq_some
      (orderFiveCurve c) rfl (by
        simp only [tateNormalCurve,
          WeierstrassCurve.Affine.negY]
        ring)
  calc
    (5 : ℕ) • P = (P + P + P) + (P + P) := by abel
    _ = WeierstrassCurve.Affine.Point.some c (c - c) h₃ +
          WeierstrassCurve.Affine.Point.some c (c * c) h₂ := by
        rw [htriple, hdouble]
    _ = 0 := by rw [hneg, neg_add_cancel]

theorem five_nsmul_eq_zero_of_orderFive_kernel_abscissa
    {c x y : ℚ} (hc : c ≠ 0)
    (hP : (orderFiveCurve c).toAffine.Nonsingular x y)
    (hx : x = 0 ∨ x = c) :
    (5 : ℕ) •
        (WeierstrassCurve.Affine.Point.some x y hP :
          (orderFiveCurve c).toAffine.Point) = 0 := by
  change (tateNormalCurve c c).toAffine.Nonsingular x y at hP
  change (5 : ℕ) •
      (WeierstrassCurve.Affine.Point.some x y hP :
        (tateNormalCurve c c).toAffine.Point) = 0
  let h00 : (tateNormalCurve c c).toAffine.Nonsingular 0 0 :=
    tateNormalCurve_nonsingular_origin c c hc
  let O : (tateNormalCurve c c).toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  have hfiveO : (5 : ℕ) • O = 0 :=
    five_nsmul_orderFiveOrigin c hc h00
  obtain ⟨h₂, hdouble⟩ :=
    two_mul_origin_coordinates c c hc h00
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  rcases hx with hx0 | hxc
  · subst x
    have hy : y = 0 ∨ y = c := by
      have hyprod : y * (y - c) = 0 := by
        simp only [tateNormalCurve_a₁, tateNormalCurve_a₂,
          tateNormalCurve_a₃, tateNormalCurve_a₄,
          tateNormalCurve_a₆] at hcurve
        linear_combination hcurve
      rcases mul_eq_zero.mp hyprod with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases hy with hy0 | hyc
    · subst y
      simpa only [O] using hfiveO
    · have hneg :
          (WeierstrassCurve.Affine.Point.some 0 y hP :
              (tateNormalCurve c c).toAffine.Point) = -O := by
        change (WeierstrassCurve.Affine.Point.some 0 y hP :
            (tateNormalCurve c c).toAffine.Point) =
          -(WeierstrassCurve.Affine.Point.some 0 0 h00)
        rw [WeierstrassCurve.Affine.Point.neg_some]
        exact WeierstrassCurve.Affine.Point.some_eq_some
          (tateNormalCurve c c) rfl (by
            simp only [tateNormalCurve,
              WeierstrassCurve.Affine.negY]
            calc
              y = c := hyc
              _ = -0 - (1 - c) * 0 - -c := by ring)
      rw [hneg]
      calc
        (5 : ℕ) • (-O) = -((5 : ℕ) • O) := by abel
        _ = 0 := by rw [hfiveO, neg_zero]
  · subst x
    have hy : y = 0 ∨ y = c * c := by
      have hyprod : y * (y - c * c) = 0 := by
        simp only [tateNormalCurve_a₁, tateNormalCurve_a₂,
          tateNormalCurve_a₃, tateNormalCurve_a₄,
          tateNormalCurve_a₆] at hcurve
        linear_combination hcurve
      rcases mul_eq_zero.mp hyprod with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    have hfiveDouble :
        (5 : ℕ) •
            (WeierstrassCurve.Affine.Point.some c (c * c) h₂ :
              (tateNormalCurve c c).toAffine.Point) = 0 := by
      rw [← hdouble]
      change (5 : ℕ) • (O + O) = 0
      rw [nsmul_add, hfiveO, zero_add]
    rcases hy with hy0 | hyc
    · have hneg :
          (WeierstrassCurve.Affine.Point.some c y hP :
              (tateNormalCurve c c).toAffine.Point) =
            -(WeierstrassCurve.Affine.Point.some c (c * c) h₂) := by
        rw [WeierstrassCurve.Affine.Point.neg_some]
        exact WeierstrassCurve.Affine.Point.some_eq_some
          (tateNormalCurve c c) rfl (by
            simp only [tateNormalCurve,
              WeierstrassCurve.Affine.negY]
            rw [hy0]
            ring)
      rw [hneg]
      calc
        (5 : ℕ) •
            (-(WeierstrassCurve.Affine.Point.some c (c * c) h₂)) =
              -((5 : ℕ) •
                (WeierstrassCurve.Affine.Point.some c (c * c) h₂)) := by
                  abel
        _ = 0 := by rw [hfiveDouble, neg_zero]
    · have heq :
          (WeierstrassCurve.Affine.Point.some c y hP :
              (tateNormalCurve c c).toAffine.Point) =
            WeierstrassCurve.Affine.Point.some c (c * c) h₂ := by
        exact WeierstrassCurve.Affine.Point.some_eq_some
          (tateNormalCurve c c) rfl hyc
      rw [heq]
      exact hfiveDouble

theorem pointTate_parameters_eq_of_order_five
    (W : WeierstrassCurve ℚ)
    {X Y : ℚ} (hns : W.toAffine.Nonsingular X Y)
    (horder : addOrderOf
      (WeierstrassCurve.Affine.Point.some X Y hns :
        W.toAffine.Point) = 5) :
    pointTateBeta W X Y ≠ 0 ∧
      pointTateAlpha W X Y ≠ 0 ∧
      pointTateB W X Y = pointTateC W X Y ∧
      pointTateC W X Y ≠ 0 := by
  let P : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some X Y hns
  have hnot : ∀ n : ℕ, ¬(5 ∣ n) → (n : ℕ) • P ≠ 0 := by
    intro n hn hzero
    exact hn (horder ▸ addOrderOf_dvd_of_nsmul_eq_zero hzero)
  have hP2 : P + P ≠ 0 := by
    intro h
    exact hnot 2 (by norm_num) (by simpa [two_nsmul] using h)
  have hP3 : P + P + P ≠ 0 := by
    intro h
    exact hnot 3 (by norm_num) (by
      rw [show (3 : ℕ) • P = P + P + P by abel]
      exact h)
  have hnotvertical : Y ≠ W.toAffine.negY X Y := fun h ↦
    hP2 (by
      dsimp only [P]
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq h)
  have hbeta : pointTateBeta W X Y ≠ 0 := by
    intro h
    apply hnotvertical
    rw [WeierstrassCurve.Affine.negY]
    unfold pointTateBeta at h
    linarith
  have htangentDenom : W.a₃ + X * W.a₁ + 2 * Y ≠ 0 := by
    simpa only [pointTateBeta] using hbeta
  set lambda : ℚ :=
    (W.a₄ + 2 * X * W.a₂ - Y * W.a₁ + 3 * X ^ 2) /
      (W.a₃ + X * W.a₁ + 2 * Y) with hlambda
  have hlambdaPoint : lambda = pointTateLambda W X Y := by
    rw [hlambda]
    rfl
  set C₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, X, lambda, Y⟩ with hC₁
  have hC₁a₃ : (C₁ • W).a₃ = pointTateBeta W X Y := by
    rw [WeierstrassCurve.variableChange_a₃, hC₁]
    simp [pointTateBeta]
  have hC₁a₄ : (C₁ • W).a₄ = 0 := by
    rw [WeierstrassCurve.variableChange_a₄, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    rw [hlambda]
    field_simp [htangentDenom]
    ring
  have hC₁a₆ : (C₁ • W).a₆ = 0 := by
    have heq := hns.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    rw [WeierstrassCurve.variableChange_a₆, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -heq
  have hC₁a₂ : (C₁ • W).a₂ = pointTateAlpha W X Y := by
    rw [WeierstrassCurve.variableChange_a₂, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    simp only [pointTateAlpha]
    rw [← hlambdaPoint]
    ring
  have h00₁ : (C₁ • W).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.nonsingular_zero.mpr
      ⟨hC₁a₆, Or.inl (by rw [hC₁a₃]; exact hbeta)⟩
  have hmap₁ :
      WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁
          (WeierstrassCurve.Affine.Point.some 0 0 h00₁) = P := by
    rw [WeierstrassCurve.Affine.Point.equivVariableChange_noE_some]
    dsimp only [P]
    exact WeierstrassCurve.Affine.Point.some_eq_some W
      (by simp [C₁]) (by simp [C₁])
  have halpha : pointTateAlpha W X Y ≠ 0 := by
    rw [← hC₁a₂]
    intro hzero
    apply hP3
    have htriple :
        WeierstrassCurve.Affine.Point.some 0 0 h00₁ +
            WeierstrassCurve.Affine.Point.some 0 0 h00₁ +
            WeierstrassCurve.Affine.Point.some 0 0 h00₁ = 0 :=
      three_nsmul_origin_eq_zero (C₁ • W) hzero hC₁a₄
        (by rw [hC₁a₃]; exact hbeta) h00₁
    have himage :=
      congrArg (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁)
        htriple
    rwa [map_add, map_add, map_zero, hmap₁] at himage
  let scale : ℚˣ := Units.mk0
    (pointTateBeta W X Y / pointTateAlpha W X Y)
    (div_ne_zero hbeta halpha)
  let C₂ : WeierstrassCurve.VariableChange ℚ := ⟨scale, 0, 0, 0⟩
  have hscale : (scale : ℚ) =
      pointTateBeta W X Y / pointTateAlpha W X Y := rfl
  have hscale0 : (scale : ℚ) ≠ 0 := scale.ne_zero
  let b : ℚ := -(C₂ • (C₁ • W)).a₂
  let c : ℚ := 1 - (C₂ • (C₁ • W)).a₁
  have hC₂a₄ : (C₂ • (C₁ • W)).a₄ = 0 := by
    rw [WeierstrassCurve.variableChange_a₄]
    simp [C₂, hC₁a₄]
  have hC₂a₆ : (C₂ • (C₁ • W)).a₆ = 0 := by
    rw [WeierstrassCurve.variableChange_a₆]
    simp [C₂, hC₁a₆]
  have hC₂a₂a₃ :
      (C₂ • (C₁ • W)).a₃ = (C₂ • (C₁ • W)).a₂ := by
    rw [WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₂]
    simp only [C₂, Units.val_inv_eq_inv_val]
    rw [hC₁a₃, hC₁a₂, hscale]
    field_simp [hbeta, halpha]
    ring
  have hC₂a₂ :
      (C₂ • (C₁ • W)).a₂ =
        ((scale : ℚ))⁻¹ ^ 2 * (C₁ • W).a₂ := by
    rw [WeierstrassCurve.variableChange_a₂]
    simp [C₂]
  have hC₂a₂ne : (C₂ • (C₁ • W)).a₂ ≠ 0 := by
    rw [hC₂a₂, hC₁a₂]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hscale0)) halpha
  have hb0 : b ≠ 0 := by
    dsimp only [b]
    exact neg_ne_zero.mpr hC₂a₂ne
  have hcurve : C₂ • (C₁ • W) = tateNormalCurve b c := by
    ext <;> simp [tateNormalCurve, b, c, hC₂a₄, hC₂a₆,
      hC₂a₂a₃]
  have h00₂ : (C₂ • (C₁ • W)).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.nonsingular_zero.mpr
      ⟨hC₂a₆, Or.inl (by rw [hC₂a₂a₃]; exact hC₂a₂ne)⟩
  let h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0 :=
    hcurve ▸ h00₂
  let e : W.toAffine.Point ≃+ (tateNormalCurve b c).toAffine.Point :=
    (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁).symm.trans
      ((WeierstrassCurve.Affine.Point.equivVariableChange_noE (C₁ • W) C₂).symm.trans
        (WeierstrassCurve.Affine.Point.equivOfEq hcurve))
  have heP : e P = WeierstrassCurve.Affine.Point.some 0 0 h00 := by
    have hfirst :
        (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁).symm P =
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ := by
      rw [← hmap₁]
      exact (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁).symm_apply_apply _
    have hsecond :
        WeierstrassCurve.Affine.Point.equivVariableChange_noE (C₁ • W) C₂
            (WeierstrassCurve.Affine.Point.some 0 0 h00₂) =
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ := by
      rw [WeierstrassCurve.Affine.Point.equivVariableChange_noE_some]
      exact WeierstrassCurve.Affine.Point.some_eq_some _
        (by simp [C₂]) (by simp [C₂])
    simp only [e, AddEquiv.trans_apply, hfirst, ← hsecond,
      AddEquiv.symm_apply_apply, WeierstrassCurve.Affine.Point.equivOfEq_some]
  have horderOrigin :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 5 := by
    rw [← heP, AddEquiv.addOrderOf_eq]
    exact horder
  have hbc : b = c :=
    tateNormalCurve_parameters_eq_of_order_five b c hb0 h00 horderOrigin
  have hbFormula : b = pointTateB W X Y := by
    dsimp only [b, pointTateB]
    rw [hC₂a₂, hC₁a₂, hscale]
    field_simp [hbeta, halpha]
  have hcFormula : c = pointTateC W X Y := by
    dsimp only [c, pointTateC]
    rw [WeierstrassCurve.variableChange_a₁]
    simp only [C₂, Units.val_inv_eq_inv_val]
    rw [WeierstrassCurve.variableChange_a₁]
    simp only [C₁, inv_one, Units.val_one, one_mul]
    rw [hlambdaPoint, hscale]
    field_simp [hbeta, halpha]
    ring
  have hparameters : pointTateB W X Y = pointTateC W X Y :=
    hbFormula.symm.trans (hbc.trans hcFormula)
  refine ⟨hbeta, halpha, hparameters, ?_⟩
  rw [← hparameters, ← hbFormula]
  exact hb0

theorem exists_orderFiveCurve_scaled
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : W.toAffine.Point) (horder : addOrderOf P = 5) :
    ∃ (c u : ℚ) (_ : c ≠ 0) (_ : c ^ 2 - 11 * c - 1 ≠ 0)
      (_ : u ≠ 0)
      (h00 : (orderFiveCurve c).toAffine.Nonsingular 0 0)
      (e : W.toAffine.Point ≃+ (orderFiveCurve c).toAffine.Point),
      e P = WeierstrassCurve.Affine.Point.some 0 0 h00 ∧
        u ^ 12 * W.Δ = (orderFiveCurve c).Δ ∧
        u ^ 4 * W.c₄ = (orderFiveCurve c).c₄ ∧
        u ^ 6 * W.c₆ = (orderFiveCurve c).c₆ := by
  have hnot : ∀ n : ℕ, ¬ (5 ∣ n) → (n : ℕ) • P ≠ 0 := by
    intro n hn hzero
    exact hn (horder ▸ addOrderOf_dvd_of_nsmul_eq_zero hzero)
  have hP2 : P + P ≠ 0 := by
    intro hzero
    apply hnot 2 (by norm_num)
    simpa only [two_nsmul] using hzero
  have hP3 : P + P + P ≠ 0 := by
    intro hzero
    apply hnot 3 (by norm_num)
    calc
      (3 : ℕ) • P = P + P + P := by abel
      _ = 0 := hzero
  obtain ⟨b, c, u, hu, hb, h00, e, heP, hdisc, hc₄, hc₆⟩ :=
    exists_tateNormalCurve_scaled W P hP2 hP3
  have horderOrigin :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 5 := by
    rw [← heP, AddEquiv.addOrderOf_eq]
    exact horder
  have hbc : b = c :=
    tateNormalCurve_parameters_eq_of_order_five b c hb h00 horderOrigin
  subst b
  have hfactor : c ^ 2 - 11 * c - 1 ≠ 0 := by
    intro hzero
    have hDeltaZero : (orderFiveCurve c).Δ = 0 := by
      rw [orderFiveCurve_discriminant, hzero, mul_zero]
    have hdiscFive : u ^ 12 * W.Δ = (orderFiveCurve c).Δ := by
      exact hdisc
    have hDeltaNe : (orderFiveCurve c).Δ ≠ 0 := by
      rw [← hdiscFive]
      exact mul_ne_zero (pow_ne_zero 12 hu) W.isUnit_Δ.ne_zero
    exact hDeltaNe hDeltaZero
  exact ⟨c, u, hb, hfactor, hu, h00, e, heP, hdisc, hc₄, hc₆⟩

theorem exists_orderFiveParameter_relation_of_exactOrder
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : W.toAffine.Point) (horder : addOrderOf P = 5) :
    ∃ c : ℚ, c ≠ 0 ∧ c ^ 2 - 11 * c - 1 ≠ 0 ∧
      orderFiveC4Polynomial c ^ 3 * W.Δ =
        W.c₄ ^ 3 * (c ^ 5 * (c ^ 2 - 11 * c - 1)) := by
  obtain ⟨c, u, hc, hfactor, -, -, -, -, hdisc, hc₄, -⟩ :=
    exists_orderFiveCurve_scaled W P horder
  refine ⟨c, hc, hfactor, ?_⟩
  calc
    orderFiveC4Polynomial c ^ 3 * W.Δ =
        (orderFiveCurve c).c₄ ^ 3 * W.Δ := by
      rw [orderFiveCurve_c₄]
    _ = (u ^ 4 * W.c₄) ^ 3 * W.Δ := by rw [hc₄]
    _ = W.c₄ ^ 3 * (u ^ 12 * W.Δ) := by ring
    _ = W.c₄ ^ 3 * (orderFiveCurve c).Δ := by rw [hdisc]
    _ = W.c₄ ^ 3 *
        (c ^ 5 * (c ^ 2 - 11 * c - 1)) := by
      rw [orderFiveCurve_discriminant]

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFive === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D82 === -/
section
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
/- Adapted from Vilin97/MazurTheorem 9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source EllipticCurves/ReductionAtPrime.lean
   Original EllipticCurves sources by Michael Stoll at
   3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f.
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port revises the dependencies, visibility, names and proofs for 4.36. -/

section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R) {E : Affine K} {W₀ : WeierstrassCurve R}
  (hE : W₀.map (algebraMap R K) = E)

noncomputable abbrev redCurve (W₀ : WeierstrassCurve R) : Affine (R ⧸ v.asIdeal) :=
  ((W₀.toAffine ⁄ (R ⧸ v.asIdeal)) : WeierstrassCurve _).toAffine

include hE in

lemma map_baseChange_adicCompletionIntegers :
    (W₀.map (algebraMap R (v.adicCompletionIntegers K))).map
        (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
      = ((E ⁄ (v.adicCompletion K)) : WeierstrassCurve _).toAffine := by
  rw [← hE]
  change _ = (W₀.map (algebraMap R K)).map (algebraMap K (v.adicCompletion K))
  rw [map_map, map_map, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

private lemma valued_algebraMap (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
  v.valuedAdicCompletion_eq_valuation' x

private lemma not_exp_two_le {x : K} (hx : v.valuation K x ≤ 1) :
    ¬ exp (2 : ℤ) ≤ Valued.v (algebraMap K (v.adicCompletion K) x) := by
  rw [valued_algebraMap v]
  intro hc
  exact absurd (hx.trans_lt (lt_of_lt_of_le (by rw [← exp_zero]; exact exp_lt_exp.mpr (by lia))
    hc)) (lt_irrefl _)

private lemma natCast_mem_maximalIdeal_pow_iff {p k : ℕ} :
    (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K) ^ k ↔
      (p : R) ∈ v.asIdeal ^ k := by
  rw [show ((p : ℕ) : v.adicCompletionIntegers K)
      = algebraMap R (v.adicCompletionIntegers K) (p : R) from (map_natCast _ p).symm,
    algebraMap_mem_maximalIdeal_pow_iff]

private lemma natCast_mem_maximalIdeal {p : ℕ} (hpmem : (p : R) ∈ v.asIdeal) :
    (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K) := by
  have h1 := (natCast_mem_maximalIdeal_pow_iff (K := K) v (p := p) (k := 1)).mpr
    (by rwa [pow_one])
  rwa [pow_one] at h1

include hE in

lemma valuation_le_one_of_equation {x y : K} (hxy : E.Equation x y)
    (hx : v.valuation K x ≤ 1) : v.valuation K y ≤ 1 := by
  have hW := map_baseChange_adicCompletionIntegers v hE
  have hEq : (((E ⁄ (v.adicCompletion K)) : WeierstrassCurve _).toAffine).Equation
      (algebraMap K (v.adicCompletion K) x) (algebraMap K (v.adicCompletion K) y) :=
    Equation.map (algebraMap K (v.adicCompletion K)) hxy
  have h := (integral_of_not_mem hW hEq (not_exp_two_le v hx)).2
  rwa [valued_algebraMap v] at h

include hE in

lemma equation_residueHom {x y : K} (hxy : E.Equation x y) (hx : v.valuation K x ≤ 1)
    (hy : v.valuation K y ≤ 1) :
    (redCurve v W₀).Equation (residueHom v ⟨x, hx⟩) (residueHom v ⟨y, hy⟩) := by

  have hinj : Function.Injective (algebraMap ((v.valuation K).integer) K) :=
    Subtype.val_injective
  have hcurveK : ((W₀.map (algebraMap R (v.valuation K).integer)).toAffine).map
      (algebraMap ((v.valuation K).integer) K) = E := by
    change (W₀.map (algebraMap R (v.valuation K).integer)).map
      (algebraMap ((v.valuation K).integer) K) = E
    rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq R ((v.valuation K).integer) K]
    exact hE
  have hOeq : ((W₀.map (algebraMap R (v.valuation K).integer)).toAffine).Equation
      (⟨x, hx⟩ : (v.valuation K).integer) ⟨y, hy⟩ := by
    refine ((W₀.map (algebraMap R (v.valuation K).integer)).toAffine.map_equation
      hinj _ _).mp ?_
    rw [hcurveK]
    exact hxy

  have hcurveRes : ((W₀.map (algebraMap R (v.valuation K).integer)).toAffine).map
      (residueHom v) = redCurve v W₀ := by
    change (W₀.map (algebraMap R (v.valuation K).integer)).map (residueHom v)
      = W₀.map (algebraMap R (R ⧸ v.asIdeal))
    rw [WeierstrassCurve.map_map]
    exact congrArg W₀.map (RingHom.ext fun r ↦ v.residueHom_algebraMap r)
  have h := Equation.map (residueHom v) hOeq
  rwa [hcurveRes] at h

include hE in

lemma nonsingular_residueHom [(redCurve v W₀).IsElliptic] {x y : K} (hxy : E.Equation x y)
    (hx : v.valuation K x ≤ 1) (hy : v.valuation K y ≤ 1) :
    (redCurve v W₀).Nonsingular (residueHom v ⟨x, hx⟩) (residueHom v ⟨y, hy⟩) :=
  (redCurve v W₀).equation_iff_nonsingular.mp (equation_residueHom v hE hxy hx hy)

section

variable [(redCurve v W₀).IsElliptic]

include hE in

noncomputable def red : E.Point → (redCurve v W₀).Point
  | .zero => 0
  | .some x y h =>
      if hx : v.valuation K x ≤ 1 then
        .some (residueHom v ⟨x, hx⟩)
          (residueHom v ⟨y, valuation_le_one_of_equation v hE h.left hx⟩)
          (nonsingular_residueHom v hE h.left hx (valuation_le_one_of_equation v hE h.left hx))
      else 0

@[simp] lemma red_zero : red v hE (0 : E.Point) = 0 := rfl

include hE in

lemma red_some_of_le {x y : K} {h : E.Nonsingular x y} (hx : v.valuation K x ≤ 1) :
    red v hE (.some x y h)
      = .some (residueHom v ⟨x, hx⟩)
          (residueHom v ⟨y, valuation_le_one_of_equation v hE h.left hx⟩)
          (nonsingular_residueHom v hE h.left hx (valuation_le_one_of_equation v hE h.left hx)) :=
  dif_pos hx

include hE in

lemma red_some_of_not_le {x y : K} {h : E.Nonsingular x y} (hx : ¬ v.valuation K x ≤ 1) :
    red v hE (.some x y h) = 0 :=
  dif_neg hx

end

section Transport

noncomputable local instance instAlgebraResidueFieldAdicCompletionIntegers :
    Algebra R (ResidueField (v.adicCompletionIntegers K)) :=
  ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
    (algebraMap R (v.adicCompletionIntegers K))).toAlgebra

noncomputable local instance instAlgebraResidueFieldOverIdealQuotient :
    Algebra (R ⧸ v.asIdeal) (ResidueField (v.adicCompletionIntegers K)) :=
  (v.residueFieldEquivAdicCompletionIntegers (K := K)).toRingHom.toAlgebra

local instance : IsScalarTower R (R ⧸ v.asIdeal) (ResidueField (v.adicCompletionIntegers K)) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ (v.residueFieldEquivAdicCompletionIntegers_mk r).symm

local instance : IsScalarTower R R (ResidueField (v.adicCompletionIntegers K)) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private noncomputable def residueFieldAlgHom :
    (R ⧸ v.asIdeal) →ₐ[R] ResidueField (v.adicCompletionIntegers K) :=
  { (v.residueFieldEquivAdicCompletionIntegers (K := K)).toRingHom with
    commutes' := fun r ↦ v.residueFieldEquivAdicCompletionIntegers_mk r }

private lemma baseChange_redCurve :
    ((W₀.toAffine ⁄ (ResidueField (v.adicCompletionIntegers K))) : WeierstrassCurve _).toAffine
      = adicRedCurve (W₀.map (algebraMap R (v.adicCompletionIntegers K))) := by
  change W₀.map (algebraMap R (ResidueField (v.adicCompletionIntegers K)))
    = (W₀.map (algebraMap R (v.adicCompletionIntegers K))).map
        (IsLocalRing.residue (v.adicCompletionIntegers K))
  rw [map_map]
  rfl

private lemma valued_sub_algebraMap_eq (a : R) (x : K)
    (hx : Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1) :
    Valued.v ((algebraMap R (v.adicCompletionIntegers K) a
          - (⟨algebraMap K (v.adicCompletion K) x, hx⟩ : v.adicCompletionIntegers K) :
          v.adicCompletionIntegers K) : v.adicCompletion K) =
      v.valuation K (algebraMap R K a - x) := by
  calc
    Valued.v ((algebraMap R (v.adicCompletionIntegers K) a
          - (⟨algebraMap K (v.adicCompletion K) x, hx⟩ : v.adicCompletionIntegers K) :
          v.adicCompletionIntegers K) : v.adicCompletion K)
        = Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K a - x)) := by
            congr 1
            change algebraMap K (v.adicCompletion K) (algebraMap R K a)
              - algebraMap K (v.adicCompletion K) x = _
            rw [map_sub]
    _ = v.valuation K (algebraMap R K a - x) :=
      v.valuedAdicCompletion_eq_valuation' _

private lemma residue_algebraMap_eq_of_valuation_sub_lt (a : R) (x : K)
    (hx : Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1)
    (hax : v.valuation K (algebraMap R K a - x) < 1) :
    IsLocalRing.residue (v.adicCompletionIntegers K)
        (algebraMap R (v.adicCompletionIntegers K) a) =
      IsLocalRing.residue (v.adicCompletionIntegers K)
        ⟨algebraMap K (v.adicCompletion K) x, hx⟩ := by
  refine Ideal.Quotient.eq.mpr ?_
  refine (Valuation.mem_maximalIdeal_iff
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰))).mpr ?_
  rw [valued_sub_algebraMap_eq v a x hx]
  exact hax

private lemma residueFieldAlgHom_residueHom {x : K} (hx : v.valuation K x ≤ 1)
    (hx' : Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1) :
    residueFieldAlgHom v (residueHom v ⟨x, hx⟩)
      = IsLocalRing.residue (v.adicCompletionIntegers K)
          ⟨algebraMap K (v.adicCompletion K) x, hx'⟩ := by
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hx 1
  have ha1 : v.valuation K (algebraMap R K a - x) < 1 := lt_of_lt_of_eq ha Units.val_one
  calc
    residueFieldAlgHom v (residueHom v ⟨x, hx⟩) =
        residueFieldAlgHom v (Ideal.Quotient.mk v.asIdeal a) :=
      congrArg (residueFieldAlgHom v) (residueHom_eq v ha1)
    _ = IsLocalRing.residue (v.adicCompletionIntegers K)
        (algebraMap R (v.adicCompletionIntegers K) a) :=
      v.residueFieldEquivAdicCompletionIntegers_mk a
    _ = IsLocalRing.residue (v.adicCompletionIntegers K)
        ⟨algebraMap K (v.adicCompletion K) x, hx'⟩ :=
      residue_algebraMap_eq_of_valuation_sub_lt v a x hx' ha1

section

variable [DecidableEq (R ⧸ v.asIdeal)]

private noncomputable def resPointHom
    [DecidableEq (ResidueField (v.adicCompletionIntegers K))] :
    (redCurve v W₀).Point →+
      (adicRedCurve (W₀.map (algebraMap R (v.adicCompletionIntegers K)))).Point :=
  (Point.congr (baseChange_redCurve v)).toAddMonoidHom.comp
    (Point.map (W' := W₀.toAffine) (residueFieldAlgHom (K := K) v))

private lemma resPointHom_injective
    [DecidableEq (ResidueField (v.adicCompletionIntegers K))] :
    Function.Injective (resPointHom (K := K) v (W₀ := W₀)) := fun a b h ↦ by
  have h' : (Point.congr (baseChange_redCurve v))
        ((Point.map (W' := W₀.toAffine) (residueFieldAlgHom (K := K) v)) a)
      = (Point.congr (baseChange_redCurve v))
        ((Point.map (W' := W₀.toAffine) (residueFieldAlgHom (K := K) v)) b) := h
  exact Point.map_injective (residueFieldAlgHom (K := K) v)
    ((Point.congr (baseChange_redCurve v)).injective h')

end

variable [(redCurve v W₀).IsElliptic]

private local instance isElliptic_map_adicCompletionIntegers :
    (W₀.map (algebraMap R (v.adicCompletionIntegers K))).IsElliptic := by
  have hΔ : Ideal.Quotient.mk v.asIdeal W₀.Δ ≠ 0 := by
    have h1 : IsUnit ((W₀.map (algebraMap R (R ⧸ v.asIdeal))).Δ) := (redCurve v W₀).isUnit_Δ
    rw [map_Δ] at h1
    exact h1.ne_zero
  rw [isElliptic_iff, map_Δ]
  refine (residue_ne_zero_iff_isUnit _).mp fun h0 ↦ ?_
  exact hΔ ((v.residueFieldEquivAdicCompletionIntegers (K := K)).injective
    (by rw [v.residueFieldEquivAdicCompletionIntegers_mk, h0, map_zero]; rfl))

private lemma isElliptic_baseChange_adicCompletion [E.IsElliptic] :
    (((E ⁄ (v.adicCompletion K)) : WeierstrassCurve _).toAffine).IsElliptic :=
  inferInstanceAs ((E.map (algebraMap K (v.adicCompletion K))).IsElliptic)

variable [DecidableEq (R ⧸ v.asIdeal)] [DecidableEq K]

include hE in

private lemma adicRed_pointMap [DecidableEq (v.adicCompletion K)]
    [DecidableEq (ResidueField (v.adicCompletionIntegers K))] (P : E.Point) :
    adicRed (map_baseChange_adicCompletionIntegers v hE)
        (E.pointMap (v.adicCompletion K) P)
      = resPointHom v (red v hE P) := by
  match P with
  | .zero =>
      change adicRed (map_baseChange_adicCompletionIntegers v hE)
        (E.pointMap (v.adicCompletion K) 0) = resPointHom v (red v hE 0)
      rw [red_zero, map_zero, map_zero, adicRed_zero]
  | .some x y h =>
      rw [pointMap_some]
      by_cases hx : v.valuation K x ≤ 1
      ·
        rw [red_some_of_le v hE hx, adicRed_some_of_not_mem _ (not_exp_two_le v hx)]
        rw [resPointHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, Point.map_some,
          Point.congr_some, Point.some.injEq]
        exact ⟨(residueFieldAlgHom_residueHom v hx _).symm,
          (residueFieldAlgHom_residueHom v _ _).symm⟩
      ·
        have hx' : exp (2 : ℤ) ≤ Valued.v (algebraMap K (v.adicCompletion K) x) := by
          by_contra h2
          refine hx ?_
          have h1 := (integral_of_not_mem (map_baseChange_adicCompletionIntegers v hE)
            (Equation.map (algebraMap K (v.adicCompletion K)) h.left) h2).1
          rwa [valued_algebraMap v] at h1
        rw [red_some_of_not_le v hE hx, map_zero, adicRed_some_of_mem _ hx']

variable [E.IsElliptic] [CharZero K]

include hE in

lemma red_add (P Q : E.Point) : red v hE (P + Q) = red v hE P + red v hE Q := by
  classical
  have := isElliptic_baseChange_adicCompletion v (E := E)
  apply resPointHom_injective (K := K) v
  rw [map_add, ← adicRed_pointMap v hE, ← adicRed_pointMap v hE, ← adicRed_pointMap v hE,
    map_add, adicRed_add]

include hE in

noncomputable def redHom : E.Point →+ (redCurve v W₀).Point :=
  AddMonoidHom.mk' (red v hE) (red_add v hE)

@[simp] lemma coe_redHom : ⇑(redHom v hE) = red v hE := rfl

omit [DecidableEq (R ⧸ v.asIdeal)] in
include hE in

lemma eq_zero_of_isOfFinAddOrder_of_red_eq_zero {p : ℕ} (hp : p.Prime)
    (hpmem : (p : R) ∈ v.asIdeal) (hpram : (p : R) ∉ v.asIdeal ^ (p - 1)) {P : E.Point}
    (hP : IsOfFinAddOrder P) (h0 : red v hE P = 0) : P = 0 := by
  classical
  have := isElliptic_baseChange_adicCompletion v (E := E)
  have h0' : adicRed (map_baseChange_adicCompletionIntegers v hE)
      (E.pointMap (v.adicCompletion K) P) = 0 := by
    rw [adicRed_pointMap v hE, h0, map_zero]
  have hmem := natCast_mem_maximalIdeal (K := K) v hpmem
  have hP0 := eq_zero_of_isOfFinAddOrder_of_adicRed_eq_zero
    (map_baseChange_adicCompletionIntegers v hE) hp hmem
    (fun hc ↦ hpram ((natCast_mem_maximalIdeal_pow_iff (K := K) v).mp hc))
    (AddMonoidHom.isOfFinAddOrder _ hP) h0'
  exact pointMap_injective E (v.adicCompletion K) (hP0.trans (map_zero _).symm)

include hE in

lemma nsmul_eq_zero_of_red_nsmul_eq_zero {p : ℕ} (hp : p.Prime) (hpmem : (p : R) ∈ v.asIdeal)
    (hpram : (p : R) ∉ v.asIdeal ^ (p - 1)) {P : E.Point} (hP : IsOfFinAddOrder P) {m : ℕ}
    (h : m • red v hE P = 0) : m • P = 0 :=
  eq_zero_of_isOfFinAddOrder_of_red_eq_zero v hE hp hpmem hpram hP.nsmul
    (by simpa only [← coe_redHom v hE, map_nsmul] using h)

include hE in

lemma addOrderOf_red {p : ℕ} (hp : p.Prime) (hpmem : (p : R) ∈ v.asIdeal)
    (hpram : (p : R) ∉ v.asIdeal ^ (p - 1)) {P : E.Point} (hP : IsOfFinAddOrder P) :
    addOrderOf (red v hE P) = addOrderOf P := by
  classical
  have := isElliptic_baseChange_adicCompletion v (E := E)
  have hmem := natCast_mem_maximalIdeal (K := K) v hpmem
  calc addOrderOf (red v hE P)
      = addOrderOf (resPointHom v (red v hE P)) :=
        (addOrderOf_injective _ (resPointHom_injective (K := K) v) _).symm
    _ = addOrderOf (adicRed (map_baseChange_adicCompletionIntegers v hE)
          (E.pointMap (v.adicCompletion K) P)) := by rw [adicRed_pointMap v hE]
    _ = addOrderOf (E.pointMap (v.adicCompletion K) P) :=
        addOrderOf_adicRed (map_baseChange_adicCompletionIntegers v hE) hp hmem
          (fun hc ↦ hpram ((natCast_mem_maximalIdeal_pow_iff (K := K) v).mp hc))
          (AddMonoidHom.isOfFinAddOrder _ hP)
    _ = addOrderOf P := addOrderOf_injective _ (pointMap_injective E (v.adicCompletion K)) P

omit [DecidableEq (R ⧸ v.asIdeal)] in
include hE in

lemma addOrderOf_dvd_natCard_red {p : ℕ} (hp : p.Prime) (hpmem : (p : R) ∈ v.asIdeal)
    (hpram : (p : R) ∉ v.asIdeal ^ (p - 1)) {P : E.Point} (hP : IsOfFinAddOrder P) :
    addOrderOf P ∣ Nat.card (redCurve v W₀).Point := by
  classical
  rw [← addOrderOf_red v hE hp hpmem hpram hP]
  exact addOrderOf_dvd_natCard _

end Transport

end WeierstrassCurve.Affine

end
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D82 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.XOneFifteenReduction === -/
section
open WeierstrassCurve

namespace MazurTorsion.XOneFifteen

open WeierstrassCurve.Affine

private instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

instance : curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [curve, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private def curveModSeven : WeierstrassCurve (ZMod 7) :=
  ⟨0, ((-7 : ℤ) : ZMod 7), 0, ((16 : ℤ) : ZMod 7), 0⟩

private instance : curveModSeven.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  decide

private lemma card_curveModSeven :
    Fintype.card curveModSeven.toAffine.Point = 8 := by
  decide

theorem point_card_le_eight :
    Nat.card curve.toAffine.Point ≤ 8 := by
  have heq :
      (⟨0, ((-7 : ℤ) : ℚ), 0, ((16 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ) = curve := by
    ext <;> norm_num [curve]
  have hEll :
      (⟨0, ((-7 : ℤ) : ℚ), 0, ((16 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
    rw [heq]
    infer_instance
  have hFin :
      Finite (⟨0, ((-7 : ℤ) : ℚ), 0, ((16 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point := by
    rw [heq]
    exact point_finite
  have hle :
      Nat.card (⟨0, ((-7 : ℤ) : ℚ), 0, ((16 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point ≤
        Fintype.card curveModSeven.toAffine.Point :=
    @Conjectures.CenterManuscripts.MazurCompositeExclusions.card_le_of_good_reduction
      (-7) 16 7 _ (by decide) hEll (inferInstance : curveModSeven.IsElliptic) hFin
  rw [card_curveModSeven, heq] at hle
  exact hle

private lemma double_G_reduction : (2 : ℕ) • G = T := by
  simp only [two_nsmul, G]
  rw [Point.add_self_of_Y_ne
    (by norm_num [negY, curve])]
  rw [T]
  simp only [Point.some.injEq]
  constructor
  · norm_num [addX, WeierstrassCurve.Affine.slope, negY, curve]
  · norm_num [addY, addX,
      WeierstrassCurve.Affine.slope, negY, curve]

private lemma double_T_reduction : (2 : ℕ) • T = 0 := by
  simp only [two_nsmul]
  rw [T]
  apply Point.add_self_of_Y_eq
  norm_num [negY, curve]

private lemma four_G_reduction : (4 : ℕ) • G = 0 := by
  calc
    (4 : ℕ) • G = (2 : ℕ) • ((2 : ℕ) • G) := by
      norm_num [← mul_nsmul]
    _ = (2 : ℕ) • T := by rw [double_G_reduction]
    _ = 0 := double_T_reduction

theorem addOrderOf_G : addOrderOf G = 4 := by
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul four_G_reduction
  intro p hp hpdiv
  have hp22 : p ∣ 2 * 2 := by
    simpa using hpdiv
  have hp2 : p = 2 := by
    rcases hp.dvd_mul.mp hp22 with hp2 | hp2
    · rcases (Nat.dvd_prime
        (by decide : Nat.Prime 2)).mp hp2 with hp1 | hp2
      · exact (hp.ne_one hp1).elim
      · exact hp2
    · rcases (Nat.dvd_prime
        (by decide : Nat.Prime 2)).mp hp2 with hp1 | hp2
      · exact (hp.ne_one hp1).elim
      · exact hp2
  subst p
  rw [show 4 / 2 = 2 by norm_num, double_G_reduction]
  simp [T]

private lemma curve_equation
    {x y : ℚ} (h : curve.toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 - 7 * x ^ 2 + 16 * x := by
  have heq := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [curve] at heq
  convert heq using 1 <;> ring

private lemma duplication_identity_algebra
    {x y x₂ : ℚ} (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - 7 * x ^ 2 + 16 * x)
    (hx₂ :
      x₂ =
        ((3 * x ^ 2 - 14 * x + 16) / (2 * y)) ^ 2 +
          7 - 2 * x) :
    x₂ * (2 * y) ^ 2 = (x ^ 2 - 16) ^ 2 := by
  rw [hx₂]
  field_simp [hy]
  linear_combination -4 * (-7 + 2 * x) * hcurve

private lemma duplication_identity_of_double
    {x y x₂ y₂ : ℚ}
    (hP : curve.toAffine.Nonsingular x y)
    (hP₂ : curve.toAffine.Nonsingular x₂ y₂)
    (hdouble :
      (2 : ℕ) • Point.some x y hP =
        Point.some x₂ y₂ hP₂) :
    x₂ * (2 * y) ^ 2 = (x ^ 2 - 16) ^ 2 := by
  have hy : y ≠ curve.toAffine.negY x y := by
    intro hy
    have hzero :
        (2 : ℕ) • Point.some x y hP = 0 := by
      rw [two_nsmul, Point.add_self_of_Y_eq hy]
    rw [hzero] at hdouble
    exact Point.some_ne_zero hP₂ hdouble.symm
  have hy0 : y ≠ 0 := by
    intro hy0
    apply hy
    simp [curve, negY, hy0]
  let ℓ := curve.toAffine.slope x x y y
  have hadd :=
    Point.add_self_of_Y_ne
      (W := curve.toAffine) (h₁ := hP) hy
  have hx₂ : curve.toAffine.addX x x ℓ = x₂ := by
    have hsum :
        Point.some x y hP + Point.some x y hP =
          Point.some x₂ y₂ hP₂ := by
      simpa [two_nsmul] using hdouble
    exact (Point.some.inj (hadd.symm.trans hsum)).1
  have hℓ :
      ℓ = (3 * x ^ 2 - 14 * x + 16) / (2 * y) := by
    dsimp [ℓ]
    rw [slope_of_Y_ne rfl hy]
    simp only [negY]
    simp [curve]
    ring
  apply duplication_identity_algebra hy0
    (curve_equation hP)
  rw [← hx₂]
  simp only [addX]
  rw [hℓ]
  simp [curve]
  ring

private noncomputable def orderEightPolynomial : Polynomial ℤ :=
  Polynomial.X ^ 4 -
    Polynomial.C 16 * Polynomial.X ^ 3 +
    Polynomial.C 80 * Polynomial.X ^ 2 -
    Polynomial.C 256 * Polynomial.X +
    Polynomial.C 256

private lemma orderEightPolynomial_monic :
    Polynomial.Monic orderEightPolynomial := by
  unfold orderEightPolynomial
  monicity!

private lemma orderEightPolynomial_no_root_mod_seventeen :
    ∀ x : ZMod 17,
      x ^ 4 - 16 * x ^ 3 + 80 * x ^ 2 -
        256 * x + 256 ≠ 0 := by
  decide

private lemma orderEightPolynomial_no_rational_root (x : ℚ) :
    x ^ 4 - 16 * x ^ 3 + 80 * x ^ 2 -
      256 * x + 256 ≠ 0 := by
  intro hx
  have hroot :
      Polynomial.aeval x orderEightPolynomial = 0 := by
    rw [Polynomial.aeval_def]
    norm_num [orderEightPolynomial]
    exact hx
  obtain ⟨z, hxz, -⟩ :=
    exists_integer_of_is_root_of_monic
      orderEightPolynomial_monic hroot
  have hzrat :
      (z : ℚ) ^ 4 - 16 * (z : ℚ) ^ 3 +
          80 * (z : ℚ) ^ 2 - 256 * (z : ℚ) + 256 = 0 := by
    have hzcast : (z : ℚ) = x := by
      simpa using hxz.symm
    rw [hzcast]
    exact hx
  have hzint :
      z ^ 4 - 16 * z ^ 3 + 80 * z ^ 2 -
          256 * z + 256 = 0 := by
    exact_mod_cast hzrat
  apply orderEightPolynomial_no_root_mod_seventeen (z : ZMod 17)
  simpa using congrArg (fun n : ℤ ↦ (n : ZMod 17)) hzint

private def twoVisible :
    Fin 2 → {P : curve.toAffine.Point // (2 : ℕ) • P = 0}
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨T, double_T_reduction⟩

private lemma twoVisible_injective :
    Function.Injective twoVisible := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [twoVisible, T] at hij ⊢

private lemma twoVisible_bijective :
    Function.Bijective twoVisible := by
  letI : Finite
      {P : curve.toAffine.Point // (2 : ℕ) • P = 0} :=
    MazurTorsion.finite_two_torsion curve
  exact twoVisible_injective.bijective_of_nat_card_le
    (by simpa using two_torsion_card_eq_two.le)

private lemma eq_zero_or_eq_T
    {P : curve.toAffine.Point} (hP : (2 : ℕ) • P = 0) :
    P = 0 ∨ P = T := by
  obtain ⟨i, hi⟩ := twoVisible_bijective.2 ⟨P, hP⟩
  fin_cases i
  · left
    simpa [twoVisible] using congrArg Subtype.val hi.symm
  · right
    simpa [twoVisible] using congrArg Subtype.val hi.symm

theorem addOrderOf_ne_eight (Q : curve.toAffine.Point) :
    addOrderOf Q ≠ 8 := by
  intro hQorder
  let P : curve.toAffine.Point := (2 : ℕ) • Q
  have hPorder : addOrderOf P = 4 := by
    dsimp [P]
    rw [addOrderOf_nsmul' Q (by norm_num), hQorder]
    norm_num
  have hdoublePorder :
      addOrderOf ((2 : ℕ) • P) = 2 := by
    rw [addOrderOf_nsmul' P (by norm_num), hPorder]
    norm_num
  have hdoublePtwo :
      (2 : ℕ) • ((2 : ℕ) • P) = 0 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    rw [hdoublePorder]
  have hdoublePne :
      (2 : ℕ) • P ≠ 0 := by
    intro hzero
    have hdiv : addOrderOf P ∣ 2 :=
      addOrderOf_dvd_of_nsmul_eq_zero hzero
    rw [hPorder] at hdiv
    norm_num at hdiv
  have hdoubleP :
      (2 : ℕ) • P = T :=
    (eq_zero_or_eq_T hdoublePtwo).resolve_left hdoublePne
  have hPne : P ≠ 0 := by
    intro hzero
    rw [hzero] at hPorder
    norm_num at hPorder
  obtain ⟨xP, yP, hPns, hPcoords⟩ :
      ∃ (x y : ℚ) (h : curve.toAffine.Nonsingular x y),
        P = Point.some x y h := by
    cases hcase : P with
    | zero => exact (hPne hcase).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  have hPTcoords :
      (2 : ℕ) • Point.some xP yP hPns =
        Point.some 0 0
          (by
            apply curve.toAffine.equation_iff_nonsingular.mp
            norm_num [WeierstrassCurve.Affine.equation_iff, curve]) := by
    simpa only [hPcoords, T] using hdoubleP
  have hdupP :=
    duplication_identity_of_double hPns _ hPTcoords
  have hxPsq : xP ^ 2 = 16 := by
    have hsquare : (xP ^ 2 - 16) ^ 2 = 0 := by
      simpa using hdupP.symm
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsquare)
  have hxP : xP = 4 := by
    have hcases : xP = 4 ∨ xP = -4 := by
      apply (sq_eq_sq_iff_eq_or_eq_neg).mp
      norm_num
      exact hxPsq
    rcases hcases with hxP | hxP
    · exact hxP
    · have hcurveP := curve_equation hPns
      rw [hxP] at hcurveP
      norm_num at hcurveP
      nlinarith [sq_nonneg yP]
  have hQne : Q ≠ 0 := by
    intro hzero
    rw [hzero] at hQorder
    norm_num at hQorder
  obtain ⟨xQ, yQ, hQns, hQcoords⟩ :
      ∃ (x y : ℚ) (h : curve.toAffine.Nonsingular x y),
        Q = Point.some x y h := by
    cases hcase : Q with
    | zero => exact (hQne hcase).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  have hQPcoords :
      (2 : ℕ) • Point.some xQ yQ hQns =
        Point.some xP yP hPns := by
    rw [← hQcoords, ← hPcoords]
  have hdupQ :=
    duplication_identity_of_double hQns hPns hQPcoords
  have hcurveQ := curve_equation hQns
  apply orderEightPolynomial_no_rational_root xQ
  rw [hxP] at hdupQ
  nlinarith [hdupQ, hcurveQ]

private lemma point_card_ne_eight :
    Nat.card curve.toAffine.Point ≠ 8 := by
  letI : Finite curve.toAffine.Point := point_finite
  intro hcard
  let f : curve.toAffine.Point →+ curve.toAffine.Point :=
    nsmulAddMonoidHom 2
  have hker : Nat.card f.ker = 2 := by
    change Nat.card
      {P : curve.toAffine.Point // (2 : ℕ) • P = 0} = 2
    exact two_torsion_card_eq_two
  have hrangeCard : Nat.card f.range = 4 := by
    have hproduct := f.ker.index_mul_card
    rw [AddSubgroup.index_ker, hker, hcard] at hproduct
    omega
  have hfour (P : curve.toAffine.Point) :
      (4 : ℕ) • P = 0 := by
    have hdvd : addOrderOf P ∣ 8 := by
      simpa [hcard] using addOrderOf_dvd_natCard P
    have hdvdpow : addOrderOf P ∣ 2 ^ 3 := by
      norm_num
      exact hdvd
    obtain ⟨k, hk, horder⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp hdvdpow
    have hk2 : k ≤ 2 := by
      by_contra hknot
      have hk3 : k = 3 := by omega
      apply addOrderOf_ne_eight P
      rw [horder, hk3]
      norm_num
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    rw [horder]
    interval_cases k <;> norm_num
  have hrange_le_ker : f.range ≤ f.ker := by
    rintro R ⟨P, rfl⟩
    change (2 : ℕ) • ((2 : ℕ) • P) = 0
    calc
      (2 : ℕ) • ((2 : ℕ) • P) =
          (4 : ℕ) • P := by
        rw [← mul_nsmul]
      _ = 0 := hfour P
  have hle : Nat.card f.range ≤ Nat.card f.ker :=
    AddSubgroup.card_le_of_le hrange_le_ker
  rw [hrangeCard, hker] at hle
  omega

theorem point_card_eq_four :
    Nat.card curve.toAffine.Point = 4 := by
  letI : Finite curve.toAffine.Point := point_finite
  have hle := point_card_le_eight
  have hdiv : 4 ∣ Nat.card curve.toAffine.Point := by
    rw [← addOrderOf_G]
    exact addOrderOf_dvd_natCard G
  obtain ⟨k, hk⟩ := hdiv
  have hpos : 0 < Nat.card curve.toAffine.Point :=
    Nat.card_pos
  have hcases :
      Nat.card curve.toAffine.Point = 4 ∨
        Nat.card curve.toAffine.Point = 8 := by
    omega
  exact hcases.resolve_right point_card_ne_eight

private lemma nonsingular_four_neg_four_reduction :
    curve.toAffine.Nonsingular 4 (-4) := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

def fourVisiblePoints : Fin 4 → curve.toAffine.Point
  | 0 => 0
  | 1 => T
  | 2 => G
  | 3 => .some 4 (-4) nonsingular_four_neg_four_reduction

theorem fourVisiblePoints_injective :
    Function.Injective fourVisiblePoints := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [fourVisiblePoints, T, G] at hij ⊢
  all_goals norm_num at hij

theorem fourVisiblePoints_bijective :
    Function.Bijective fourVisiblePoints := by
  letI : Finite curve.toAffine.Point := point_finite
  exact fourVisiblePoints_injective.bijective_of_nat_card_le
    (by simp [point_card_eq_four])

theorem point_abscissa_eq_zero_or_four
    {U V : ℚ}
    (hP : curve.toAffine.Nonsingular U V) :
    U = 0 ∨ U = 4 := by
  let P : curve.toAffine.Point := .some U V hP
  obtain ⟨i, hi⟩ := fourVisiblePoints_bijective.2 P
  fin_cases i
  · have hzero : P ≠ 0 := Point.some_ne_zero hP
    exact (hzero (by
      simpa only [fourVisiblePoints] using hi.symm)).elim
  · left
    have hcoords : (0 : ℚ) = U ∧ (0 : ℚ) = V := by
      simpa only [fourVisiblePoints, T, P,
        Point.some.injEq] using hi
    exact hcoords.1.symm
  · right
    have hcoords : (4 : ℚ) = U ∧ (4 : ℚ) = V := by
      simpa only [fourVisiblePoints, G, P,
        Point.some.injEq] using hi
    exact hcoords.1.symm
  · right
    have hcoords : (4 : ℚ) = U ∧ (-4 : ℚ) = V := by
      simpa only [fourVisiblePoints, G, P,
        Point.some.injEq] using hi
    exact hcoords.1.symm

end MazurTorsion.XOneFifteen
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.XOneFifteenReduction === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFifteenReduction === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def orderFifteenPolynomial (b c : ℚ) : ℚ :=
  let A := c ^ 2 + c - b
  let d := b - c
  3 * b * (c * A) ^ 4 +
    ((1 - c) ^ 2 - 4 * b) * (c * A) ^ 3 * d ^ 2 +
    3 * (c - 1) * (c * A) ^ 2 * d ^ 4 +
    3 * (c * A) * d ^ 6 -
    d ^ 8

def tateNormalDiscriminant (b c : ℚ) : ℚ :=
  b ^ 3 *
    (16 * b ^ 2 - 8 * b * c ^ 2 - 20 * b * c + b +
      c ^ 4 - 3 * c ^ 3 + 3 * c ^ 2 - c)

lemma tateNormalCurve_discriminant (b c : ℚ) :
    (tateNormalCurve b c).Δ = tateNormalDiscriminant b c := by
  simp only [tateNormalCurve, tateNormalDiscriminant, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

private lemma c_ne_zero_of_marked_order_fifteen
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 15) :
    c ≠ 0 := by
  let W := tateNormalCurve b c
  let P : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  have hfourNe : (4 : ℕ) • P ≠ 0 := by
    intro hfour
    have hdvd : addOrderOf P ∣ 4 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hfour
    rw [horder] at hdvd
    norm_num at hdvd
  intro hc
  subst c
  obtain ⟨h₃, hthree⟩ := three_nsmul_origin_coordinates b 0 hb h00
  have hneg :
      WeierstrassCurve.Affine.Point.some 0 (b - 0) h₃ = -P := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    exact WeierstrassCurve.Affine.Point.some_eq_some W
      (by simp) (by simp [W, tateNormalCurve, WeierstrassCurve.Affine.negY])
  apply hfourNe
  rw [show (4 : ℕ) • P = (3 : ℕ) • P + P by abel]
  rw [hthree, hneg, neg_add_cancel]

private lemma parameters_ne_of_marked_order_fifteen
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 15) :
    b ≠ c := by
  let W := tateNormalCurve b c
  let P : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  have hfiveNe : (5 : ℕ) • P ≠ 0 := by
    intro hfive
    have hdvd : addOrderOf P ∣ 5 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hfive
    rw [horder] at hdvd
    norm_num at hdvd
  intro hbc
  subst c
  obtain ⟨h₂, htwo⟩ := two_nsmul_origin_coordinates b b hb h00
  obtain ⟨h₃, hthree⟩ := three_nsmul_origin_coordinates b b hb h00
  have hneg :
      WeierstrassCurve.Affine.Point.some b (b * b) h₂ =
        -WeierstrassCurve.Affine.Point.some b (b - b) h₃ := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    exact WeierstrassCurve.Affine.Point.some_eq_some W
      (by simp) (by simp [tateNormalCurve, WeierstrassCurve.Affine.negY]; ring)
  apply hfiveNe
  rw [show (5 : ℕ) • P = (2 : ℕ) • P + (3 : ℕ) • P by abel]
  rw [htwo, hthree, hneg, neg_add_cancel]

private lemma orderFifteenPolynomial_eq_zero_of_three_division
    (b c : ℚ) (hb : b ≠ 0) (hbc : b ≠ c)
    (hψ :
      Polynomial.eval (tateFiveX b c)
        (tateNormalCurve b c).toAffine.Ψ₃ = 0) :
    orderFifteenPolynomial b c = 0 := by
  simp only [tateFiveX, tateNormalCurve, WeierstrassCurve.Ψ₃,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈] at hψ
  field_simp [sub_ne_zero.mpr hbc] at hψ
  have hscaled :
      b ^ 3 * orderFifteenPolynomial b c = 0 := by
    simp only [orderFifteenPolynomial]
    ring_nf at hψ ⊢
    exact hψ
  exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 3 hb)

theorem orderFifteenPolynomial_eq_zero_of_marked_order
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 15) :
    orderFifteenPolynomial b c = 0 := by
  let P : (tateNormalCurve b c).toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  have hc := c_ne_zero_of_marked_order_fifteen b c hb h00 horder
  have hbc := parameters_ne_of_marked_order_fifteen b c hb h00 horder
  obtain ⟨h₅, hfive⟩ :=
    five_nsmul_origin_coordinates b c hb hc hbc h00
  have hfiveOrder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some
          (tateFiveX b c) (tateFiveY b c) h₅) = 3 := by
    rw [← hfive]
    change addOrderOf ((5 : ℕ) • P) = 3
    rw [addOrderOf_nsmul' P (by norm_num), horder]
    norm_num
  have hthree :
      (3 : ℕ) •
          WeierstrassCurve.Affine.Point.some
            (tateFiveX b c) (tateFiveY b c) h₅ = 0 := by
    rw [← hfiveOrder]
    exact addOrderOf_nsmul_eq_zero _
  exact orderFifteenPolynomial_eq_zero_of_three_division b c hb hbc <|
    (MazurTorsion.ThreeTorsion.three_nsmul_some_eq_zero_iff
      (tateNormalCurve b c).toAffine h₅).mp hthree

theorem exists_tateOrderFifteen_certificate
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) (hQ : addOrderOf Q = 15) :
    ∃ b c u : ℚ,
      u ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ b ≠ c ∧
      c ^ 2 + c - b ≠ 0 ∧
      orderFifteenPolynomial b c = 0 ∧
      u ^ 12 * E.Δ = tateNormalDiscriminant b c := by
  haveI : (E⁄ℚ).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ ℚ)).IsElliptic
  have hQ2 : Q + Q ≠ 0 := by
    intro h
    have hdvd : addOrderOf Q ∣ 2 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
        rw [two_nsmul]
        exact h)
    rw [hQ] at hdvd
    norm_num at hdvd
  have hQ3 : Q + Q + Q ≠ 0 := by
    intro h
    have hdvd : addOrderOf Q ∣ 3 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
        rw [show (3 : ℕ) • Q = Q + Q + Q by abel]
        exact h)
    rw [hQ] at hdvd
    norm_num at hdvd
  obtain ⟨b, c, u, hu, hb, h00, e, heQ, hdisc, -, -⟩ :=
    exists_tateNormalCurve_scaled (E⁄ℚ) Q hQ2 hQ3
  have hmarked :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 15 := by
    rw [← heQ, AddEquiv.addOrderOf_eq]
    exact hQ
  have hc := c_ne_zero_of_marked_order_fifteen b c hb h00 hmarked
  have hbc := parameters_ne_of_marked_order_fifteen b c hb h00 hmarked
  have hpoly :=
    orderFifteenPolynomial_eq_zero_of_marked_order b c hb h00 hmarked
  have hnumerator : c ^ 2 + c - b ≠ 0 := by
    intro hzero
    have hd : b - c ≠ 0 := sub_ne_zero.mpr hbc
    have hpow : -(b - c) ^ 8 = 0 := by
      simpa [orderFifteenPolynomial, hzero] using hpoly
    exact pow_ne_zero 8 hd (neg_eq_zero.mp hpow)
  refine ⟨b, c, u, hu, hb, hc, hbc, hnumerator, hpoly, ?_⟩
  have hbase : (E⁄ℚ).Δ = E.Δ := by
    simp [WeierstrassCurve.baseChange]
  rw [← hbase, hdisc, tateNormalCurve_discriminant]

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFifteenReduction === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderSevenParametrization === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

theorem orderSeven_tate_relation
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (hP0 : (WeierstrassCurve.Affine.Point.some 0 0 h00 :
      (tateNormalCurve b c).toAffine.Point) ≠ 0)
    (h7 : (7 : ℕ) • (WeierstrassCurve.Affine.Point.some 0 0 h00 :
      (tateNormalCurve b c).toAffine.Point) = 0) :
    c ≠ 0 ∧ b ^ 2 - b * c - c ^ 3 = 0 := by
  set P : (tateNormalCurve b c).toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00 with hPdef
  obtain ⟨h₃, htriple⟩ := three_nsmul_origin_coordinates b c hb h00
  have hc : c ≠ 0 := by
    intro hc0
    subst hc0
    have h3eq : (3 : ℕ) • P = -P := by
      rw [htriple, hPdef, WeierstrassCurve.Affine.Point.neg_some]
      exact WeierstrassCurve.Affine.Point.some_eq_some _ rfl
        (by norm_num [WeierstrassCurve.Affine.negY, tateNormalCurve])
    have h4 : (4 : ℕ) • P = 0 := by
      have h4split : (4 : ℕ) • P = (3 : ℕ) • P + P := by abel
      rw [h4split, h3eq]
      abel
    apply hP0
    calc
      P = (2 : ℕ) • ((4 : ℕ) • P) - (7 : ℕ) • P := by abel
      _ = 0 := by rw [h4, h7]; simp
  refine ⟨hc, ?_⟩
  obtain ⟨h₄, hquad⟩ := four_mul_origin_coordinates b c hb hc h00
  have hfour : (4 : ℕ) • P = WeierstrassCurve.Affine.Point.some
      (b * (b - c) / c ^ 2) (b ^ 2 * (c ^ 2 + c - b) / c ^ 3) h₄ := by
    rw [hPdef, show (4 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel]
    exact hquad
  have hthree : (3 : ℕ) • P = WeierstrassCurve.Affine.Point.some
      c (b - c) h₃ := by
    rw [hPdef]
    exact (three_nsmul_origin_coordinates b c hb h00).choose_spec
  have hsum : (4 : ℕ) • P = -((3 : ℕ) • P) := by
    rw [← add_eq_zero_iff_eq_neg]
    calc
      (4 : ℕ) • P + (3 : ℕ) • P = (7 : ℕ) • P := by abel
      _ = 0 := h7
  rw [hfour, hthree, WeierstrassCurve.Affine.Point.neg_some] at hsum
  have hx :=
    (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hsum |>.1
  have hcleared : b * (b - c) = c ^ 3 := by
    field_simp at hx
    linarith [hx]
  linarith [hcleared]

theorem orderSeven_parametrization
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hrel : b ^ 2 - b * c - c ^ 3 = 0) :
    ∃ d : ℚ, d ≠ 0 ∧ d ≠ 1 ∧
      b = d ^ 3 - d ^ 2 ∧ c = d ^ 2 - d := by
  refine ⟨b / c, div_ne_zero hb hc, ?_, ?_, ?_⟩
  · intro h1
    have hbc : b = c := by
      field_simp at h1
      linarith [h1]
    rw [hbc] at hrel
    have : c ^ 2 * c = 0 := by linarith [hrel]
    exact hc (by
      rcases mul_eq_zero.mp this with h | h
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      · exact h)
  · field_simp
    linear_combination -hrel
  · field_simp
    linear_combination -hrel

theorem orderSeven_Δ (d : ℚ) :
    (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ =
      d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, tateNormalCurve]
  ring

theorem orderSeven_c₄ (d : ℚ) :
    (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ =
      (d ^ 2 - d + 1) *
        (d ^ 6 - 11 * d ^ 5 + 30 * d ^ 4 - 15 * d ^ 3 -
          10 * d ^ 2 + 5 * d + 1) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    tateNormalCurve]
  ring

theorem orderSeven_hauptmodul_identity
    (d : ℚ) (hd0 : d ≠ 0) (hd1 : d ≠ 1)
    (hK : d ^ 3 - 8 * d ^ 2 + 5 * d + 1 ≠ 0) :
    ((49 * d * (d - 1) / (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) ^ 2 +
          13 * (49 * d * (d - 1) / (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) + 49) *
        ((49 * d * (d - 1) / (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) ^ 2 +
          245 * (49 * d * (d - 1) / (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) +
          2401) ^ 3 *
        (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ =
      (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ ^ 3 *
        (49 * d * (d - 1) / (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) ^ 7 := by
  rw [orderSeven_Δ, orderSeven_c₄]
  set K : ℚ := d ^ 3 - 8 * d ^ 2 + 5 * d + 1 with hKdef
  field_simp [hK]
  simp only [hKdef]
  ring

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderSevenParametrization === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.XOneFourteenReduction === -/
section
open WeierstrassCurve

namespace MazurTorsion.XOneFourteen

open WeierstrassCurve.Affine

private instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

instance : curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [curve, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private def curveModThree : WeierstrassCurve (ZMod 3) :=
  ⟨0, ((-11 : ℤ) : ZMod 3), 0, ((32 : ℤ) : ZMod 3), 0⟩

private instance : curveModThree.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  decide

private lemma card_curveModThree :
    Fintype.card curveModThree.toAffine.Point = 6 := by
  decide

theorem point_card_le_six :
    Nat.card curve.toAffine.Point ≤ 6 := by
  have heq :
      (⟨0, ((-11 : ℤ) : ℚ), 0, ((32 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ) = curve := by
    ext <;> norm_num [curve]
  have hEll :
      (⟨0, ((-11 : ℤ) : ℚ), 0, ((32 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
    rw [heq]
    infer_instance
  have hFin :
      Finite (⟨0, ((-11 : ℤ) : ℚ), 0, ((32 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point := by
    rw [heq]
    exact point_finite
  have hle :
      Nat.card (⟨0, ((-11 : ℤ) : ℚ), 0, ((32 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point ≤
        Fintype.card curveModThree.toAffine.Point :=
    @Conjectures.CenterManuscripts.MazurCompositeExclusions.card_le_of_good_reduction
      (-11) 32 3 _ (by decide) hEll (inferInstance : curveModThree.IsElliptic) hFin
  rw [card_curveModThree, heq] at hle
  exact hle

theorem sixVisiblePoints_bijective :
    Function.Bijective sixVisiblePoints := by
  letI : Finite curve.toAffine.Point := point_finite
  exact
    sixVisiblePoints_injective.bijective_of_nat_card_le
      (by simpa using point_card_le_six)

theorem point_abscissa_eq_zero_four_or_eight
    {U V : ℚ}
    (hP : curve.toAffine.Nonsingular U V) :
    U = 0 ∨ U = 4 ∨ U = 8 := by
  let P : curve.toAffine.Point := .some U V hP
  obtain ⟨i, hi⟩ :=
    sixVisiblePoints_bijective.2 P
  fin_cases i
  · have hzero : P ≠ 0 :=
      WeierstrassCurve.Affine.Point.some_ne_zero hP
    exact (hzero (by simpa only [sixVisiblePoints] using hi.symm)).elim
  · left
    have hcoords : (0 : ℚ) = U ∧ (0 : ℚ) = V := by
      simpa only [sixVisiblePoints, T, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact hcoords.1.symm
  · right; right
    have hcoords : (8 : ℚ) = U ∧ (8 : ℚ) = V := by
      simpa only [sixVisiblePoints, G, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact hcoords.1.symm
  · right; right
    have hcoords : (8 : ℚ) = U ∧ (-8 : ℚ) = V := by
      simpa only [sixVisiblePoints, Gneg, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact hcoords.1.symm
  · right; left
    have hcoords : (4 : ℚ) = U ∧ (4 : ℚ) = V := by
      simpa only [sixVisiblePoints, H, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact hcoords.1.symm
  · right; left
    have hcoords : (4 : ℚ) = U ∧ (-4 : ℚ) = V := by
      simpa only [sixVisiblePoints, Hneg, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact hcoords.1.symm

end MazurTorsion.XOneFourteen
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.XOneFourteenReduction === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloExtract === -/
section
namespace M25.Cyclo
noncomputable section

theorem common_div {x y a b w : O} (hc : IsCoprime x y)
    (ha : a ∣ x+ξ*y) (hb : b ∣ x+w*y) (hw : ξ-w ∣ 5) {d : O}
    (ha' : d ∣ a) (hb' : d ∣ b) : d ∣ 5 := by
  have h1 := dvd_trans ha' ha
  have h2 := dvd_trans hb' hb
  have hy : d ∣ 5*y := by
    refine dvd_trans ?_ (mul_dvd_mul_right hw y)
    convert dvd_sub h1 h2 using 1
    ring
  have hx : d ∣ 5*x := by
    convert dvd_sub (dvd_mul_of_dvd_right h1 5) (dvd_mul_of_dvd_right hy ξ) using 1
    ring
  obtain ⟨p,q,h⟩ := hc
  convert dvd_add (dvd_mul_of_dvd_right hx p) (dvd_mul_of_dvd_right hy q) using 1
  linear_combination -5*h

theorem coprime_norm {x y a b t w : O} (hc : IsCoprime x y)
    (ha : a ∣ x+ξ*y) (hb : b ∣ x+w*y) (hw : ξ-w ∣ 5)
    (ht : IsCoprime (5:O) t) (hat : a ∣ t^5) : IsCoprime a b := by
  letI : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.five_pid L
  apply IsRelPrime.isCoprime
  intro d ha' hb'
  exact ht.pow_right.isUnit_of_dvd' (common_div hc ha hb hw ha' hb') (dvd_trans ha' hat)

theorem extract_power {x y t : ℤ} {e : Fin 2} (hc : IsCoprime x y)
    (hf : form x y = 5^e.val*t^5) (ht : ¬5 ∣ t) (he : e=1 → 5 ∣ x+y) :
    ∃ (j k : Fin 5) (w : O), (x:O)+ξ*y = (1-ξ)^e.val * ξ^j.val * (1+ξ)^k.val * w^5 := by
  letI : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.five_pid L
  have ht' : IsCoprime (5:O) (t:O) := by
    have h5 : Prime (5:ℤ) := by norm_num
    simpa using (h5.coprime_iff_not_dvd.mpr ht).map (Int.castRingHom O)
  have hc' : IsCoprime (x:O) (y:O) := hc.map (Int.castRingHom O)
  obtain ⟨a,b,c,d,ha,hb,hc2,hd,hpow⟩ := normalized_prod hf he
  have hat : a ∣ (t:O)^5 := ⟨_,hpow.symm⟩
  have ha1 : a ∣ (x:O)+ξ*y := ha.symm ▸ dvd_mul_left _ _
  have hab := coprime_norm hc' ha1 (show b ∣ (x:O)+ξ^2*y by rw [hb]; exact dvd_mul_left _ _)
    div_five2 ht' hat
  have hac := coprime_norm hc' ha1 (show c ∣ (x:O)+ξ^3*y by rw [hc2]; exact dvd_mul_left _ _)
    div_five3 ht' hat
  have had := coprime_norm hc' ha1 (show d ∣ (x:O)+ξ^4*y by rw [hd]; exact dvd_mul_left _ _)
    div_five4 ht' hat
  obtain ⟨r,u,hu⟩ := exists_associated_pow_of_associated_pow_mul
    ((hab.mul_right hac).mul_right had) (show Associated ((t:O)^5) (a*(b*c*d)) from
      ⟨1, by simpa using hpow.symm⟩)
  obtain ⟨j,k,z,hz⟩ := class_normal u
  refine ⟨j,k,r*z,?_⟩
  rw [ha,← hu,hz]
  ring

theorem filtered_power {x y : ℤ} (hc : IsCoprime x y) (hx : ¬5 ∣ x) (hy : ¬5 ∣ y)
    (hv : ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 → 5 ∣ padicValInt p (form x y)) :
    ∃ (w : O) (t : ℤ), ¬5 ∣ t ∧
      (((x:O)+ξ*y=(1+ξ)*w^5 ∧ form x y = t^5) ∨
      ((x:O)+ξ*y=(1-ξ)*w^5 ∧ form x y = 5*t^5)) := by
  obtain ⟨e,t,hf,ht,he⟩ := form_split hx hy hv
  obtain ⟨j,k,w,h⟩ := extract_power hc hf ht he
  refine ⟨w,t,ht,?_⟩
  rcases filter_res hx h with ⟨_,_,_,h0⟩ | ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl⟩
  · exact (hy h0).elim
  · exact Or.inl ⟨by simpa using h, by simpa using hf⟩
  · exact Or.inr ⟨by simpa using h, by simpa using hf⟩

end
end M25.Cyclo
end

/- === END Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloExtract === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Units === -/
section
namespace X13
open Polynomial NumberField

theorem square_element {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℚ (θ : K) = F) (hd : Module.finrank ℚ K = 6)
    {u : ℤ[X]} (hu : Form u)
    (hf : ∃ ε : (𝓞 K)ˣ, ∃ α : 𝓞 K, aeval θ u = (ε : 𝓞 K) * α^2) :
    IsSquare (aeval (θ : K) (rat u)) := by
  obtain ⟨i, hi, ht⟩ := hasIota hmin
  obtain ⟨e, z, he⟩ := hf
  have h7 := red2_form hmin hd hi ht hu he
  obtain ⟨b,hb⟩ := square_of_residue hmin hd hi ht (residue_lifts hi ht) e h7
  change IsSquare (aeval (θ : K) (u.map (algebraMap ℤ ℚ)))
  rw [aeval_map_algebraMap, LocalSquare.map_eval θ (algebraMap (𝓞 K) K),
    he, ← hb, Units.val_pow_eq_pow_val, ← mul_pow, map_pow]
  exact ⟨_,pow_two _⟩

end X13
end

/- === END Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Units === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D35 === -/
namespace MazurTorsion.Kubert
abbrev markedStepCoordinates := @add_origin_coordinates
end MazurTorsion.Kubert
/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D35 === -/
