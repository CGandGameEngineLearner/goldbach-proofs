import Conjectures.ArxivProblems.KuperbergArea.Defs
import Conjectures.ArxivProblems.KuperbergArea.NineQuadraticsCert

namespace KuperbergArea

noncomputable section

/-!
# Section 5.4 & 5.7: Proof of Lemma 5.4 ((5.13) and (5.14))
Bridges the 9 pure-integer dyadic SOS certificates in `NineQuadraticsCert` to the exact
pentagon ear polynomial inequalities of Lemma 5.4.
-/

private lemma gGold_gt_rat2 : (6180339 / 10000000 : ℝ) < gGold := by
  unfold gGold
  linarith [sqrt5_gt]

private lemma gGold_lt_rat2 : gGold < (6180340 / 10000000 : ℝ) := by
  unfold gGold
  linarith [sqrt5_lt]

private lemma gGold_rel : gGold ^ 2 + gGold - 1 = 0 := by
  linarith [gGold_sq]

private lemma n5_mul_inv_explicit : n5 * ((6 - 8 * gGold) / 5) = 1 := by
  unfold n5
  linear_combination -(16 / 5 : ℝ) * gGold_rel

private lemma inv_n5_eq : n5⁻¹ = (6 - 8 * gGold) / 5 :=
  inv_eq_of_mul_eq_one_right n5_mul_inv_explicit

private lemma kappa_eq_gGold : kappa = 3 * (2 * gGold + 1) / 5 := by
  unfold kappa gGold
  have h5 : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
  field_simp [h5]
  nlinarith [sqrt5_sq]

private lemma vec6_0 (s w ell t d : ℝ) : (![s, w, ell, t, d, 1] : Fin 6 → ℝ) 0 = s := rfl
private lemma vec6_1 (s w ell t d : ℝ) : (![s, w, ell, t, d, 1] : Fin 6 → ℝ) 1 = w := rfl
private lemma vec6_2 (s w ell t d : ℝ) : (![s, w, ell, t, d, 1] : Fin 6 → ℝ) 2 = ell := rfl
private lemma vec6_3 (s w ell t d : ℝ) : (![s, w, ell, t, d, 1] : Fin 6 → ℝ) 3 = t := rfl
private lemma vec6_4 (s w ell t d : ℝ) : (![s, w, ell, t, d, 1] : Fin 6 → ℝ) 4 = d := rfl
private lemma vec6_5 (s w ell t d : ℝ) : (![s, w, ell, t, d, 1] : Fin 6 → ℝ) 5 = 1 := rfl


private lemma evalQuad6Int_q1am_eq (s w ell t d : ℝ) :
    evalQuad6Int q1am_A ![s, w, ell, t, d, 1] =
    ((1377667720 : ℝ) + (597106510 : ℝ) * gGold) * s ^ 2
    + ((5831929060 : ℝ) + (2933635180 : ℝ) * gGold) * (s * w)
    + ((-3526578160 : ℝ) + (-989270800 : ℝ) * gGold) * (s * ell)
    + ((-119680600 : ℝ) + (-162388200 : ℝ) * gGold) * (s * d)
    + ((-442818220 : ℝ) + (589712500 : ℝ) * gGold) * s
    + ((8645246370 : ℝ) + (1543816260 : ℝ) * gGold) * w ^ 2
    + ((-5190579710 : ℝ) + (-8781275560 : ℝ) * gGold) * (w * ell)
    + ((299946400 : ℝ) + (-827832200 : ℝ) * gGold) * (w * t)
    + ((-1289670200 : ℝ) + (2024141600 : ℝ) * gGold) * (w * d)
    + ((2653085500 : ℝ) + (-4360768750 : ℝ) * gGold) * w
    + ((2935265080 : ℝ) + (109273800 : ℝ) * gGold) * ell ^ 2
    + ((2066973350 : ℝ) + (-3336531250 : ℝ) * gGold) * ell
    + ((1952008540 : ℝ) + (984111490 : ℝ) * gGold) * t ^ 2
    + ((-2330925800 : ℝ) + (-736633180 : ℝ) * gGold) * (t * d)
    + ((326961440 : ℝ) + (-124150000 : ℝ) * gGold) * t
    + ((787166390 : ℝ) + (509025900 : ℝ) * gGold) * d ^ 2
    + ((-496600000 : ℝ) + (869050000 : ℝ) * gGold) * d
    + ((1441396398 : ℝ) + (-2281256250 : ℝ) * gGold) := by
  unfold evalQuad6Int
  simp only [Fin.sum_univ_six, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, q1am_A, QgInt.eval]
  ring


private lemma evalQuad6Int_q1bm_eq (s w ell t d : ℝ) :
    evalQuad6Int q1bm_A ![s, w, ell, t, d, 1] =
    ((11021341760 : ℝ) + (4776852080 : ℝ) * gGold) * s ^ 2
    + ((46655432480 : ℝ) + (23469081440 : ℝ) * gGold) * (s * w)
    + ((-28212625280 : ℝ) + (-7914166400 : ℝ) * gGold) * (s * ell)
    + ((-957444800 : ℝ) + (-1299105600 : ℝ) * gGold) * (s * d)
    + ((-4146411360 : ℝ) + (4717700000 : ℝ) * gGold) * s
    + ((69161970960 : ℝ) + (12350530080 : ℝ) * gGold) * w ^ 2
    + ((-41524637680 : ℝ) + (-70250204480 : ℝ) * gGold) * (w * ell)
    + ((2399571200 : ℝ) + (-6622657600 : ℝ) * gGold) * (w * t)
    + ((-10317361600 : ℝ) + (16193132800 : ℝ) * gGold) * (w * d)
    + ((23468516474 : ℝ) + (-34886150000 : ℝ) * gGold) * w
    + ((23482120640 : ℝ) + (874190400 : ℝ) * gGold) * ell ^ 2
    + ((14895819926 : ℝ) + (-26692250000 : ℝ) * gGold) * ell
    + ((15616068320 : ℝ) + (7872891920 : ℝ) * gGold) * t ^ 2
    + ((-18647406400 : ℝ) + (-5893065440 : ℝ) * gGold) * (t * d)
    + ((2615691520 : ℝ) + (-993200000 : ℝ) * gGold) * t
    + ((6297331120 : ℝ) + (4072207200 : ℝ) * gGold) * d ^ 2
    + ((-3972800000 : ℝ) + (6952400000 : ℝ) * gGold) * d
    + ((10957498864 : ℝ) + (-16610083126 : ℝ) * gGold) := by
  unfold evalQuad6Int
  simp only [Fin.sum_univ_six, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, q1bm_A, QgInt.eval]
  ring


private lemma evalQuad6Int_q1ap_eq (s w ell t d : ℝ) :
    evalQuad6Int q1ap_A ![s, w, ell, t, d, 1] =
    ((6846862100 : ℝ) + (-8452465450 : ℝ) * gGold) * s ^ 2
    + ((24458843300 : ℝ) + (-28320213100 : ℝ) * gGold) * (s * w)
    + ((-17514597800 : ℝ) + (22174096000 : ℝ) * gGold) * (s * ell)
    + ((-1892666750 : ℝ) + (2838069000 : ℝ) * gGold) * (s * d)
    + ((-713117600 : ℝ) + (1179425000 : ℝ) * gGold) * s
    + ((28078472850 : ℝ) + (-31358629200 : ℝ) * gGold) * w ^ 2
    + ((-22634374300 : ℝ) + (20909150200 : ℝ) * gGold) * (w * ell)
    + ((-334584250 : ℝ) + (69524000 : ℝ) * gGold) * (w * t)
    + ((-3729466000 : ℝ) + (6061003000 : ℝ) * gGold) * (w * d)
    + ((5306171000 : ℝ) + (-8721537500 : ℝ) * gGold) * w
    + ((16851878900 : ℝ) + (-21058776000 : ℝ) * gGold) * ell ^ 2
    + ((4133946700 : ℝ) + (-6673062500 : ℝ) * gGold) * ell
    + ((2223052700 : ℝ) + (113645450 : ℝ) * gGold) * t ^ 2
    + ((-3185604250 : ℝ) + (1085763100 : ℝ) * gGold) * (t * d)
    + ((308885200 : ℝ) + (-248300000 : ℝ) * gGold) * t
    + ((811199200 : ℝ) + (442989000 : ℝ) * gGold) * d ^ 2
    + ((-993200000 : ℝ) + (1738100000 : ℝ) * gGold) * d
    + ((2848289028 : ℝ) + (-4562512500 : ℝ) * gGold) := by
  unfold evalQuad6Int
  simp only [Fin.sum_univ_six, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, q1ap_A, QgInt.eval]
  ring


private lemma evalQuad6Int_q1bp_eq (s w ell t d : ℝ) :
    evalQuad6Int q1bp_A ![s, w, ell, t, d, 1] =
    ((27387448400 : ℝ) + (-33809861800 : ℝ) * gGold) * s ^ 2
    + ((97835373200 : ℝ) + (-113280852400 : ℝ) * gGold) * (s * w)
    + ((-70058391200 : ℝ) + (88696384000 : ℝ) * gGold) * (s * ell)
    + ((-7570667000 : ℝ) + (11352276000 : ℝ) * gGold) * (s * d)
    + ((-3456336000 : ℝ) + (4717700000 : ℝ) * gGold) * s
    + ((112313891400 : ℝ) + (-125434516800 : ℝ) * gGold) * w ^ 2
    + ((-90537497200 : ℝ) + (83636600800 : ℝ) * gGold) * (w * ell)
    + ((-1338337000 : ℝ) + (278096000 : ℝ) * gGold) * (w * t)
    + ((-14917864000 : ℝ) + (24244012000 : ℝ) * gGold) * (w * d)
    + ((23468516474 : ℝ) + (-34886150000 : ℝ) * gGold) * w
    + ((67407515600 : ℝ) + (-84235104000 : ℝ) * gGold) * ell ^ 2
    + ((14895819926 : ℝ) + (-26692250000 : ℝ) * gGold) * ell
    + ((8892210800 : ℝ) + (454581800 : ℝ) * gGold) * t ^ 2
    + ((-12742417000 : ℝ) + (4343052400 : ℝ) * gGold) * (t * d)
    + ((1235540800 : ℝ) + (-993200000 : ℝ) * gGold) * t
    + ((3244796800 : ℝ) + (1771956000 : ℝ) * gGold) * d ^ 2
    + ((-3972800000 : ℝ) + (6952400000 : ℝ) * gGold) * d
    + ((10819483792 : ℝ) + (-16610083126 : ℝ) * gGold) := by
  unfold evalQuad6Int
  simp only [Fin.sum_univ_six, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, q1bp_A, QgInt.eval]
  ring


private lemma evalQuad6Int_q2m_eq (s w ell t d : ℝ) :
    evalQuad6Int q2m_A ![s, w, ell, t, d, 1] =
    ((279506344 : ℝ) + (79310920 : ℝ) * gGold) * s ^ 2
    + ((891468052 : ℝ) + (1039298480 : ℝ) * gGold) * (s * w)
    + ((-705315632 : ℝ) + (-197854160 : ℝ) * gGold) * (s * ell)
    + ((-29299400 : ℝ) + (-3476200 : ℝ) * gGold) * (s * d)
    + ((-304167500 : ℝ) + (291752500 : ℝ) * gGold) * s
    + ((1241686034 : ℝ) + (1431218300 : ℝ) * gGold) * w ^ 2
    + ((-1092741942 : ℝ) + (-1916696640 : ℝ) * gGold) * (w * ell)
    + ((30193280 : ℝ) + (-165566440 : ℝ) * gGold) * (w * t)
    + ((-243135360 : ℝ) + (324180480 : ℝ) * gGold) * (w * d)
    + ((-242092500 : ℝ) + (-301063750 : ℝ) * gGold) * w
    + ((885013016 : ℝ) + (21854760 : ℝ) * gGold) * ell ^ 2
    + ((575683550 : ℝ) + (-667306250 : ℝ) * gGold) * ell
    + ((395616008 : ℝ) + (236932680 : ℝ) * gGold) * t ^ 2
    + ((-453968800 : ℝ) + (-275121680 : ℝ) * gGold) * (t * d)
    + ((-74490000 : ℝ) + (-24830000 : ℝ) * gGold) * t
    + ((151747208 : ℝ) + (162688340 : ℝ) * gGold) * d ^ 2
    + ((24830000 : ℝ) + (173810000 : ℝ) * gGold) * d
    + ((218240802 : ℝ) + (-207951250 : ℝ) * gGold) := by
  unfold evalQuad6Int
  simp only [Fin.sum_univ_six, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, q2m_A, QgInt.eval]
  ring


private lemma evalQuad6Int_q2p_eq (s w ell t d : ℝ) :
    evalQuad6Int q2p_A ![s, w, ell, t, d, 1] =
    ((1377318020 : ℝ) + (-1739085400 : ℝ) * gGold) * s ^ 2
    + ((3781246910 : ℝ) + (-3787043600 : ℝ) * gGold) * (s * w)
    + ((-3502919560 : ℝ) + (4434819200 : ℝ) * gGold) * (s * ell)
    + ((-202364500 : ℝ) + (280579000 : ℝ) * gGold) * (s * d)
    + ((-608335000 : ℝ) + (583505000 : ℝ) * gGold) * s
    + ((3692114470 : ℝ) + (-2600660000 : ℝ) * gGold) * w ^ 2
    + ((-4636126860 : ℝ) + (3987460800 : ℝ) * gGold) * (w * ell)
    + ((-126508850 : ℝ) + (13904800 : ℝ) * gGold) * (w * t)
    + ((-400011300 : ℝ) + (533348400 : ℝ) * gGold) * (w * d)
    + ((-484185000 : ℝ) + (-602127500 : ℝ) * gGold) * w
    + ((3966295780 : ℝ) + (-4211755200 : ℝ) * gGold) * ell ^ 2
    + ((1151367100 : ℝ) + (-1334612500 : ℝ) * gGold) * ell
    + ((455039140 : ℝ) + (71321400 : ℝ) * gGold) * t ^ 2
    + ((-483299000 : ℝ) + (-147699400 : ℝ) * gGold) * (t * d)
    + ((-148980000 : ℝ) + (-49660000 : ℝ) * gGold) * t
    + ((-64780850 : ℝ) + (497895520 : ℝ) * gGold) * d ^ 2
    + ((49660000 : ℝ) + (347620000 : ℝ) * gGold) * d
    + ((436481604 : ℝ) + (-415902500 : ℝ) * gGold) := by
  unfold evalQuad6Int
  simp only [Fin.sum_univ_six, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, q2p_A, QgInt.eval]
  ring


private lemma evalQuad6Int_qP_eq (s w ell t d : ℝ) :
    evalQuad6Int qP_A ![s, w, ell, t, d, 1] =
    ((6500000 : ℝ) + (-6125000 : ℝ) * gGold) * s ^ 2
    + ((18218750 : ℝ) + (-25250000 : ℝ) * gGold) * (s * w)
    + ((-12312500 : ℝ) + (15000000 : ℝ) * gGold) * (s * ell)
    + ((1187500 : ℝ)) * (s * t)
    + ((-593750 : ℝ)) * (s * d)
    + ((-1000000 : ℝ)) * s
    + ((18000000 : ℝ) + (-25500000 : ℝ) * gGold) * w ^ 2
    + ((-14000000 : ℝ) + (18500000 : ℝ) * gGold) * (w * ell)
    + ((-31250 : ℝ)) * (w * t)
    + ((7149500 : ℝ) + (-10000000 : ℝ) * gGold) * w
    + ((9000000 : ℝ) + (-11000000 : ℝ) * gGold) * ell ^ 2
    + ((1187500 : ℝ)) * (ell * t)
    + ((3657000 : ℝ) + (-6000000 : ℝ) * gGold) * ell
    + ((1187500 : ℝ) + (2125000 : ℝ) * gGold) * t ^ 2
    + ((-343750 : ℝ) + (250000 : ℝ) * gGold) * (t * d)
    + ((-1201000 : ℝ)) * t
    + ((3000000 : ℝ) + (-4000000 : ℝ) * gGold) * d ^ 2
    + ((100500 : ℝ)) * d
    + ((492568 : ℝ)) := by
  unfold evalQuad6Int
  simp only [Fin.sum_univ_six, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, qP_A, QgInt.eval]
  ring


private lemma evalQuad6Int_qC_eq (s w ell t d : ℝ) :
    evalQuad6Int qC_A ![s, w, ell, t, d, 1] =
    ((556370025000 : ℝ) + (85420800000 : ℝ) * gGold) * s ^ 2
    + ((653426190000 : ℝ) + (618156480000 : ℝ) * gGold) * (s * w)
    + ((-749943270000 : ℝ) + (-395690880000 : ℝ) * gGold) * (s * ell)
    + ((-97923990000 : ℝ) + (19069440000 : ℝ) * gGold) * (s * t)
    + ((-111511170000 : ℝ) + (16685760000 : ℝ) * gGold) * (s * d)
    + ((-292446640950 : ℝ) + (-66743040000 : ℝ) * gGold) * s
    + ((378977760000 : ℝ) + (692833920000 : ℝ) * gGold) * w ^ 2
    + ((-536899200000 : ℝ) + (-835854720000 : ℝ) * gGold) * (w * ell)
    + ((73606770000 : ℝ) + (-73894080000 : ℝ) * gGold) * (w * t)
    + ((-29975040000 : ℝ) + (128718720000 : ℝ) * gGold) * (w * d)
    + ((-144201165600 : ℝ) + (-28604160000 : ℝ) * gGold) * w
    + ((332798880000 : ℝ) + (314645760000 : ℝ) * gGold) * ell ^ 2
    + ((114601830000 : ℝ) + (33371520000 : ℝ) * gGold) * (ell * t)
    + ((28147200000 : ℝ) + (-23836800000 : ℝ) * gGold) * (ell * d)
    + ((128663095200 : ℝ) + (190694400000 : ℝ) * gGold) * ell
    + ((180551085000 : ℝ) + (48065280000 : ℝ) * gGold) * t ^ 2
    + ((-36474750000 : ℝ) + (-150955200000 : ℝ) * gGold) * (t * d)
    + ((59758293750 : ℝ) + (9534720000 : ℝ) * gGold) * t
    + ((159749280000 : ℝ) + (38138880000 : ℝ) * gGold) * d ^ 2
    + ((111370949600 : ℝ) + (28604160000 : ℝ) * gGold) * d
    + ((71843386884 : ℝ)) := by
  unfold evalQuad6Int
  simp only [Fin.sum_univ_six, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, qC_A, QgInt.eval]
  ring


private lemma evalQuad6Int_qYT_eq (s w ell t d : ℝ) :
    evalQuad6Int qYT_A ![s, w, ell, t, d, 1] =
    ((185456675000 : ℝ) + (23353600000 : ℝ) * gGold) * s ^ 2
    + ((210657690000 : ℝ) + (216292160000 : ℝ) * gGold) * (s * w)
    + ((-242830050000 : ℝ) + (-131896960000 : ℝ) * gGold) * (s * ell)
    + ((-32641330000 : ℝ) + (6356480000 : ℝ) * gGold) * (s * t)
    + ((-37170390000 : ℝ) + (5561920000 : ℝ) * gGold) * (s * d)
    + ((-97482213650 : ℝ) + (-29398720000 : ℝ) * gGold) * s
    + ((120962640000 : ℝ) + (251424640000 : ℝ) * gGold) * w ^ 2
    + ((-170027600000 : ℝ) + (-299098240000 : ℝ) * gGold) * (w * ell)
    + ((13014470000 : ℝ) + (-24631360000 : ℝ) * gGold) * (w * t)
    + ((-11779440000 : ℝ) + (42906240000 : ℝ) * gGold) * (w * d)
    + ((-3571695200 : ℝ) + (-14898000000 : ℝ) * gGold) * w
    + ((113757440000 : ℝ) + (104881920000 : ℝ) * gGold) * ell ^ 2
    + ((49721730000 : ℝ) + (11123840000 : ℝ) * gGold) * (ell * t)
    + ((11170160000 : ℝ) + (-7945600000 : ℝ) * gGold) * (ell * d)
    + ((27477138400 : ℝ) + (67140320000 : ℝ) * gGold) * ell
    + ((60183695000 : ℝ) + (21141760000 : ℝ) * gGold) * t ^ 2
    + ((-12158250000 : ℝ) + (-60558400000 : ℝ) * gGold) * (t * d)
    + ((19919431250 : ℝ) + (-8342880000 : ℝ) * gGold) * t
    + ((53249760000 : ℝ) + (12712960000 : ℝ) * gGold) * d ^ 2
    + ((39772183200 : ℝ) + (7746960000 : ℝ) * gGold) * d
    + ((11172243628 : ℝ) + (36549760000 : ℝ) * gGold) := by
  unfold evalQuad6Int
  simp only [Fin.sum_univ_six, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, qYT_A, QgInt.eval]
  ring


/-! ### Local Ear Definitions (Section 5.4 & 5.7) -/

def earW (d_i d_m2 d_p2 : ℝ) : ℝ :=
  ((S5 - d_i) ^ 2 - (1 / 2) * d_m2 * d_p2 - gGold * (S5 - d_i - d_m2) * (S5 - d_i - d_p2)) / n5

private lemma earW_normal (d_i d_m2 d_p2 : ℝ) :
    earW d_i d_m2 d_p2 =
    (6 : ℝ)
    + (-8 : ℝ) * gGold
    + (-2 : ℝ) * d_p2
    + (4 : ℝ) * d_p2 * gGold
    + (-2 : ℝ) * d_m2
    + (4 : ℝ) * d_m2 * gGold
    + (1 : ℝ) * d_m2 * d_p2
    + (-2 : ℝ) * d_m2 * d_p2 * gGold
    + (-8 : ℝ) * d_i
    + (12 : ℝ) * d_i * gGold
    + (8 / 5 : ℝ) * d_i * d_p2
    + (-14 / 5 : ℝ) * d_i * d_p2 * gGold
    + (8 / 5 : ℝ) * d_i * d_m2
    + (-14 / 5 : ℝ) * d_i * d_m2 * gGold
    + (14 / 5 : ℝ) * d_i ^ 2
    + (-22 / 5 : ℝ) * d_i ^ 2 * gGold := by
  unfold earW S5
  rw [div_eq_mul_inv, inv_n5_eq]
  linear_combination ((-24 / 5 : ℝ)
    + (26 / 5 : ℝ) * gGold
    + (8 / 5 : ℝ) * gGold ^ 2
    + (-2 : ℝ) * d_p2
    + (-8 / 5 : ℝ) * d_p2 * gGold
    + (-2 : ℝ) * d_m2
    + (-8 / 5 : ℝ) * d_m2 * gGold
    + (8 / 5 : ℝ) * d_m2 * d_p2
    + (-4 / 5 : ℝ) * d_i
    + (-16 / 5 : ℝ) * d_i * gGold
    + (8 / 5 : ℝ) * d_i * d_p2
    + (8 / 5 : ℝ) * d_i * d_m2
    + (8 / 5 : ℝ) * d_i ^ 2) * gGold_rel

def locL (a _u v b _c : ℝ) : ℝ := earW (1 + a) (1 + b) (1 + v)
def locU (_a u _v b c : ℝ) : ℝ := earW (1 + u) (1 + c) (1 + b)
def locV (a _u v _b c : ℝ) : ℝ := earW (1 + v) (1 + a) (1 + c)
def locR (a u _v b _c : ℝ) : ℝ := earW (1 + b) (1 + u) (1 + a)
def locW (_a u v _b c : ℝ) : ℝ := earW (1 + c) (1 + v) (1 + u)

def locH (a u v b c : ℝ) : ℝ := (locL a u v b c + locR a u v b c) / 2
def locCstar (a u v b c : ℝ) : ℝ :=
  (kappa / 2) * (locL a u v b c + locU a u v b c + locV a u v b c + locR a u v b c + locW a u v b c)

def locM (a u v b c : ℝ) : ℝ := a ^ 2 + u ^ 2 + v ^ 2 + b ^ 2 + c ^ 2
def locN (a u v b c : ℝ) : ℝ := a * u + u * v + v * b + b * c + c * a
def locE (a u v b c : ℝ) : ℝ := (a + u + v + b + c) - gGold * locN a u v b c
def locI (a u v b c : ℝ) : ℝ := ((a + u + v + b + c) + 163 / 1000) * (6 / 100 - (a + u + v + b + c))
def locQ (a u v b c : ℝ) : ℝ := (395 / 1000) * locM a u v b c - (615 / 1000) * locN a u v b c

def locZ (a b : ℝ) : ℝ := phiGold - a - b
def locT (u v c : ℝ) : ℝ := gGold - u - v - c
def locJ (a u v b c : ℝ) : ℝ := (27 - 63 * (u + v) + 7 * c) / 80 + (81 / 100) * locM a u v b c
def locJnext (a u v b c : ℝ) : ℝ := (27 - 63 * (v + b) + 7 * a) / 80 + (81 / 100) * locM a u v b c

def locB (a u v b c : ℝ) : ℝ :=
  locZ a b * (locQ a u v b c / r5 + locCstar a u v b c - 2 * locH a u v b c - locW a u v b c - locJ a u v b c)

def locL1 (a u v b c : ℝ) : ℝ :=
  locL a u v b c * (S5 - 1 - b) - locH a u v b c * (S5 - 1 - a)

def locL2 (a u v b c : ℝ) : ℝ :=
  locL a u v b c * (S5 - 1 - b) - 2 * locH a u v b c * locZ a b

def locD (a u v b : ℝ) : ℝ := (2 / 100) * (a - b) ^ 2 + (5 / 1000) * (u - v) ^ 2
def locPhi2 (a u v b : ℝ) : ℝ := (16 / 1000) * (((u + v) - (a + b)) ^ 2 + ((u - v) - (a - b)) ^ 2)
def locPhi1 (a u v b : ℝ) : ℝ := (608 / 10000) * ((u + v) - (a + b) + 95 / 100)

def locWcal (a u v b c : ℝ) : ℝ :=
  (3 / 2) * (locL a u v b c + locW a u v b c) + (1 / 2) * (locU a u v b c + locR a u v b c)

def locG (a u v b c : ℝ) : ℝ := locWcal a u v b c / (1 + v)
def locLam (u v c : ℝ) : ℝ := locT u v c / ((1 + u) * (1 + v))
def locNu (a u v b c : ℝ) : ℝ := (locL a u v b c + locR a u v b c + locW a u v b c / 2) * locLam u v c
def locMuPlus (a u v b c : ℝ) : ℝ := min (locL a u v b c) (locH a u v b c) / (1 + v)
def locMuMinusNext (a u v b c : ℝ) : ℝ := min (locW a u v b c) ((locU a u v b c + locW a u v b c) / 2) / (1 + v)
def locNuNext (a u v b c : ℝ) : ℝ := (locU a u v b c + locW a u v b c + locL a u v b c / 2) * locLam v b a

def locGhat (a u v b c : ℝ) : ℝ :=
  locG a u v b c - min (min (locMuPlus a u v b c) (locMuMinusNext a u v b c)) (min (locNu a u v b c) (locNuNext a u v b c))

private def Btilde_expr (s w ell t d : ℝ) : ℝ :=
  let a := (w + d) / 2; let u := (s + t) / 2; let v := (s - t) / 2; let b := (w - d) / 2; let c := ell - s - w
  locB a u v b c - (53 / 100 - 22 / 100 * w) * locE a u v b c - (8 / 10) * locI a u v b c

private def X1a_expr (s w ell t d : ℝ) : ℝ :=
  let a := (w + d) / 2; let u := (s + t) / 2; let v := (s - t) / 2; let b := (w - d) / 2; let c := ell - s - w
  Btilde_expr s w ell t d - locL1 a u v b c - locD a u v b - locPhi2 a u v b

private def X1b_expr (s w ell t d : ℝ) : ℝ :=
  let a := (w + d) / 2; let u := (s + t) / 2; let v := (s - t) / 2; let b := (w - d) / 2; let c := ell - s - w
  X1a_expr s w ell t d + (665 / 1000) * r5 * locT u v c - locPhi1 a u v b

private def X2_expr (s w ell t d : ℝ) : ℝ :=
  let a := (w + d) / 2; let u := (s + t) / 2; let v := (s - t) / 2; let b := (w - d) / 2; let c := ell - s - w
  locB a u v b c - locL2 a u v b c - 2 * locI a u v b c - (u + z5)

private def Lm_expr (m : ℝ) (s w t d : ℝ) : ℝ :=
  (d ^ 2 / (16 * n5)) * ((1 + m) * (324 / 1000 - s - w) + m * (t + s + 528 / 1000 + 2 * (w + 528 / 1000 - d)))

private def D0_expr (a u v b c : ℝ) : ℝ :=
  let x0 := (u + b) / 2; let y0 := (a + c) / 2; let t0 := (u - b) / 2; let d0 := (a - c) / 2
  let A_adj := (27 - 63 * (v + x0) + 7 * y0) / 80 + (81 / 100) * (v ^ 2 + 2 * x0 ^ 2 + 2 * y0 ^ 2)
  let B0 := (63 * t0 + 7 * d0) / 80
  let H0 := t0 ^ 2 + d0 ^ 2
  A_adj + (162 / 100) * H0 - (3 / 2) * B0 ^ 2

private def Dstar_expr (a u v b c : ℝ) : ℝ :=
  let x0 := (u + b) / 2; let y0 := (a + c) / 2; let t0 := (u - b) / 2; let d0 := (a - c) / 2
  let vs := v - 3 / 10; let x0s := x0 - 1 / 10; let y0s := y0 + 22 / 100; let t0s := t0 - 25 / 1000
  let B0s := (63 * t0s + 7 * d0) / 80
  (81 / 100) * (vs ^ 2 + 2 * x0s ^ 2 + 2 * y0s ^ 2) + (162 / 100) * (t0s ^ 2 + d0 ^ 2) - (3 / 2) * B0s ^ 2

def Clin_expr (a b : ℝ) : ℝ := 8 / 10 - (2 * a + b) / 3
private def Ylin_expr (a u v c : ℝ) : ℝ := 23 / 10 + (1 / 2) * v - (95 / 100) * u - (45 / 100) * ((a - c) / 2)

private def Fpol_expr (a u v b c : ℝ) : ℝ :=
  (1 + v) * D0_expr a u v b c - (v + z5) * Dstar_expr a u v b c - (r5 / 4) * locWcal a u v b c

private def QP_expr (s w ell t d : ℝ) : ℝ :=
  let a := (w + d) / 2; let u := (s + t) / 2; let v := (s - t) / 2; let b := (w - d) / 2; let c := ell - s - w
  let y0 := (a + c) / 2
  locL a u v b c + locR a u v b c + locW a u v b c / 2 - (1 + u) * Ylin_expr a u v c
    + (7 / 10) * locE a u v b c - (4 / 10) * locI a u v b c - (14 / 10) * (v + z5) * (y0 + z5)

private def QC_expr (s w ell t d : ℝ) : ℝ :=
  let a := (w + d) / 2; let u := (s + t) / 2; let v := (s - t) / 2; let b := (w - d) / 2; let c := ell - s - w
  Fpol_expr a u v b c + (r5 / 4) * Clin_expr a b + (3 / 10) * locE a u v b c - (1 / 10) * locI a u v b c

private def QYT_expr (s w ell t d : ℝ) : ℝ :=
  let a := (w + d) / 2; let u := (s + t) / 2; let v := (s - t) / 2; let b := (w - d) / 2; let c := ell - s - w
  Fpol_expr a u v b c + (r5 / 4) * Ylin_expr a u v c * locT u v c + (38 / 100) * locE a u v b c - (125 / 1000) * locI a u v b c

/-! ### Exact Algebraic Bridges to the 9 Certified Quadratics -/

private lemma bridge_1a (s w ell t d : ℝ) :
    (63 / 100 - w) * (evalQuad6Int q1am_A ![s, w, ell, t, d, 1] / (q1am_dA : ℝ)) +
    (w + 528 / 1000) * (evalQuad6Int q1ap_A ![s, w, ell, t, d, 1] / (q1ap_dA : ℝ)) =
    (1158 / 1000) * (X1a_expr s w ell t d - Lm_expr 2 s w t d) := by
  rw [evalQuad6Int_q1am_eq, evalQuad6Int_q1ap_eq]
  simp only [q1am_dA, q1ap_dA, X1a_expr, Btilde_expr, Lm_expr, locB, locL1, locD, locPhi2,
    locZ, locQ, locM, locN, locCstar, locH, locL, locU, locV, locR, locW, locJ, locE, locI,
    earW_normal, kappa_eq_gGold, S5, phiGold, r5]
  rw [div_eq_mul_inv (d ^ 2), show (16 * n5)⁻¹ = (16 : ℝ)⁻¹ * n5⁻¹ by ring, inv_n5_eq]
  linear_combination ((-1737 / 500 : ℝ)
    + (-579 / 625 : ℝ) * d
    + (-13317 / 12500 : ℝ) * d ^ 2
    + (1737 / 3125 : ℝ) * d ^ 2 * gGold
    + (579 / 1250 : ℝ) * t
    + (7527 / 12500 : ℝ) * t * d
    + (-15633 / 12500 : ℝ) * t * d * gGold
    + (1158 / 3125 : ℝ) * t ^ 2
    + (29529 / 25000 : ℝ) * t ^ 2 * gGold
    + (-1737 / 625 : ℝ) * ell
    + (1737 / 625 : ℝ) * ell * gGold
    + (-68901 / 12500 : ℝ) * ell ^ 2
    + (19107 / 6250 : ℝ) * ell ^ 2 * gGold
    + (-579 / 625 : ℝ) * w
    + (-6369 / 2500 : ℝ) * w * d
    + (-1737 / 3125 : ℝ) * w * d ^ 2
    + (1737 / 1250 : ℝ) * w * t
    + (15633 / 12500 : ℝ) * w * t * d
    + (-29529 / 25000 : ℝ) * w * t ^ 2
    + (51531 / 6250 : ℝ) * w * ell
    + (-29529 / 6250 : ℝ) * w * ell * gGold
    + (-19107 / 6250 : ℝ) * w * ell ^ 2
    + (-24897 / 2500 : ℝ) * w ^ 2
    + (5211 / 1250 : ℝ) * w ^ 2 * gGold
    + (29529 / 6250 : ℝ) * w ^ 2 * ell
    + (-5211 / 1250 : ℝ) * w ^ 3
    + (579 / 625 : ℝ) * s
    + (-579 / 2500 : ℝ) * s * d
    + (46899 / 6250 : ℝ) * s * ell
    + (-6948 / 3125 : ℝ) * s * ell * gGold
    + (-5211 / 500 : ℝ) * s * w
    + (1737 / 500 : ℝ) * s * w * gGold
    + (6948 / 3125 : ℝ) * s * w * ell
    + (-1737 / 500 : ℝ) * s * w ^ 2
    + (-1737 / 625 : ℝ) * s ^ 2
    + (5211 / 5000 : ℝ) * s ^ 2 * gGold
    + (-5211 / 5000 : ℝ) * s ^ 2 * w) * gGold_rel

private lemma bridge_1b (s w ell t d : ℝ) :
    (63 / 100 - w) * (evalQuad6Int q1bm_A ![s, w, ell, t, d, 1] / (q1bm_dA : ℝ)) +
    (w + 528 / 1000) * (evalQuad6Int q1bp_A ![s, w, ell, t, d, 1] / (q1bp_dA : ℝ)) =
    (1158 / 1000) * (X1b_expr s w ell t d - Lm_expr 2 s w t d) := by
  rw [evalQuad6Int_q1bm_eq, evalQuad6Int_q1bp_eq]
  simp only [q1bm_dA, q1bp_dA, X1b_expr, X1a_expr, Btilde_expr, Lm_expr, locB, locL1, locD, locPhi2,
    locPhi1, locT, locZ, locQ, locM, locN, locCstar, locH, locL, locU, locV, locR, locW, locJ, locE, locI,
    earW_normal, kappa_eq_gGold, S5, phiGold, r5]
  rw [div_eq_mul_inv (d ^ 2), show (16 * n5)⁻¹ = (16 : ℝ)⁻¹ * n5⁻¹ by ring, inv_n5_eq]
  linear_combination ((-1737 / 500 : ℝ)
    + (-579 / 625 : ℝ) * d
    + (-13317 / 12500 : ℝ) * d ^ 2
    + (1737 / 3125 : ℝ) * d ^ 2 * gGold
    + (579 / 1250 : ℝ) * t
    + (7527 / 12500 : ℝ) * t * d
    + (-15633 / 12500 : ℝ) * t * d * gGold
    + (1158 / 3125 : ℝ) * t ^ 2
    + (29529 / 25000 : ℝ) * t ^ 2 * gGold
    + (-1737 / 625 : ℝ) * ell
    + (1737 / 625 : ℝ) * ell * gGold
    + (-68901 / 12500 : ℝ) * ell ^ 2
    + (19107 / 6250 : ℝ) * ell ^ 2 * gGold
    + (-579 / 625 : ℝ) * w
    + (-6369 / 2500 : ℝ) * w * d
    + (-1737 / 3125 : ℝ) * w * d ^ 2
    + (1737 / 1250 : ℝ) * w * t
    + (15633 / 12500 : ℝ) * w * t * d
    + (-29529 / 25000 : ℝ) * w * t ^ 2
    + (51531 / 6250 : ℝ) * w * ell
    + (-29529 / 6250 : ℝ) * w * ell * gGold
    + (-19107 / 6250 : ℝ) * w * ell ^ 2
    + (-24897 / 2500 : ℝ) * w ^ 2
    + (5211 / 1250 : ℝ) * w ^ 2 * gGold
    + (29529 / 6250 : ℝ) * w ^ 2 * ell
    + (-5211 / 1250 : ℝ) * w ^ 3
    + (579 / 625 : ℝ) * s
    + (-579 / 2500 : ℝ) * s * d
    + (46899 / 6250 : ℝ) * s * ell
    + (-6948 / 3125 : ℝ) * s * ell * gGold
    + (-5211 / 500 : ℝ) * s * w
    + (1737 / 500 : ℝ) * s * w * gGold
    + (6948 / 3125 : ℝ) * s * w * ell
    + (-1737 / 500 : ℝ) * s * w ^ 2
    + (-1737 / 625 : ℝ) * s ^ 2
    + (5211 / 5000 : ℝ) * s ^ 2 * gGold
    + (-5211 / 5000 : ℝ) * s ^ 2 * w) * gGold_rel

private lemma bridge_2 (s w ell t d : ℝ) :
    (63 / 100 - w) * (evalQuad6Int q2m_A ![s, w, ell, t, d, 1] / (q2m_dA : ℝ)) +
    (w + 528 / 1000) * (evalQuad6Int q2p_A ![s, w, ell, t, d, 1] / (q2p_dA : ℝ)) =
    (1158 / 1000) * (X2_expr s w ell t d - Lm_expr 1 s w t d) := by
  rw [evalQuad6Int_q2m_eq, evalQuad6Int_q2p_eq]
  simp only [q2m_dA, q2p_dA, X2_expr, Lm_expr, locB, locL2,
    locZ, locQ, locM, locN, locCstar, locH, locL, locU, locV, locR, locW, locJ, locI,
    earW_normal, kappa_eq_gGold, S5, phiGold, r5, z5]
  rw [div_eq_mul_inv (d ^ 2), show (16 * n5)⁻¹ = (16 : ℝ)⁻¹ * n5⁻¹ by ring, inv_n5_eq]
  linear_combination ((-1737 / 500 : ℝ)
    + (-579 / 625 : ℝ) * d
    + (-7527 / 12500 : ℝ) * d ^ 2
    + (1737 / 3125 : ℝ) * d ^ 2 * gGold
    + (579 / 1250 : ℝ) * t
    + (1158 / 3125 : ℝ) * t * d
    + (-15633 / 12500 : ℝ) * t * d * gGold
    + (1158 / 3125 : ℝ) * t ^ 2
    + (29529 / 25000 : ℝ) * t ^ 2 * gGold
    + (-1737 / 625 : ℝ) * ell
    + (1737 / 625 : ℝ) * ell * gGold
    + (-68901 / 12500 : ℝ) * ell ^ 2
    + (19107 / 6250 : ℝ) * ell ^ 2 * gGold
    + (579 / 625 : ℝ) * w
    + (-6369 / 2500 : ℝ) * w * d
    + (-1737 / 3125 : ℝ) * w * d ^ 2
    + (1737 / 1250 : ℝ) * w * t
    + (15633 / 12500 : ℝ) * w * t * d
    + (-29529 / 25000 : ℝ) * w * t ^ 2
    + (51531 / 6250 : ℝ) * w * ell
    + (-29529 / 6250 : ℝ) * w * ell * gGold
    + (-19107 / 6250 : ℝ) * w * ell ^ 2
    + (-9843 / 1250 : ℝ) * w ^ 2
    + (5211 / 1250 : ℝ) * w ^ 2 * gGold
    + (29529 / 6250 : ℝ) * w ^ 2 * ell
    + (-5211 / 1250 : ℝ) * w ^ 3
    + (1737 / 1250 : ℝ) * s
    + (-579 / 2500 : ℝ) * s * d
    + (46899 / 6250 : ℝ) * s * ell
    + (-6948 / 3125 : ℝ) * s * ell * gGold
    + (-22581 / 2500 : ℝ) * s * w
    + (1737 / 500 : ℝ) * s * w * gGold
    + (6948 / 3125 : ℝ) * s * w * ell
    + (-1737 / 500 : ℝ) * s * w ^ 2
    + (-1737 / 625 : ℝ) * s ^ 2
    + (5211 / 5000 : ℝ) * s ^ 2 * gGold
    + (-5211 / 5000 : ℝ) * s ^ 2 * w) * gGold_rel

private lemma bridge_P (s w ell t d : ℝ) :
    evalQuad6Int qP_A ![s, w, ell, t, d, 1] / (qP_dA : ℝ) = QP_expr s w ell t d := by
  rw [evalQuad6Int_qP_eq]
  simp only [qP_dA, QP_expr, Ylin_expr, locL, locR, locW, locE, locI, locN, earW_normal, z5]
  ring

private lemma bridge_C (s w ell t d : ℝ) :
    evalQuad6Int qC_A ![s, w, ell, t, d, 1] / (qC_dA : ℝ) = QC_expr s w ell t d := by
  rw [evalQuad6Int_qC_eq]
  simp only [qC_dA, QC_expr, Fpol_expr, D0_expr, Dstar_expr, Clin_expr, locWcal,
    locL, locU, locR, locW, locE, locI, locN, earW_normal, r5, z5]
  ring

private lemma bridge_YT (s w ell t d : ℝ) :
    evalQuad6Int qYT_A ![s, w, ell, t, d, 1] / (qYT_dA : ℝ) = QYT_expr s w ell t d := by
  rw [evalQuad6Int_qYT_eq]
  simp only [qYT_dA, QYT_expr, Fpol_expr, D0_expr, Dstar_expr, Ylin_expr, locWcal, locT,
    locL, locU, locR, locW, locE, locI, locN, earW_normal, r5, z5]
  ring

/-! ### Positivity of the 6 Core Expressions -/

private lemma n5_pos2 : 0 < n5 := by
  unfold n5
  linarith [gGold_gt_rat2]

private lemma Lm_nonneg (m : ℝ) (hm : 0 ≤ m) {s w t d : ℝ}
    (hsw : s + w ≤ 324 / 1000) (ht : -s - 528 / 1000 ≤ t) (hd : d ≤ w + 528 / 1000) :
    0 ≤ Lm_expr m s w t d := by
  unfold Lm_expr
  have hn : 0 < 16 * n5 := by linarith [n5_pos2]
  have h1 : 0 ≤ d ^ 2 / (16 * n5) := div_nonneg (sq_nonneg d) (le_of_lt hn)
  have h2 : 0 ≤ (1 + m) * (324 / 1000 - s - w) := by nlinarith
  have h3 : 0 ≤ m * (t + s + 528 / 1000 + 2 * (w + 528 / 1000 - d)) := by nlinarith
  nlinarith

private lemma X1a_pos {s w ell t d : ℝ}
    (hwlo : -528 / 1000 ≤ w) (hwhi : w ≤ 63 / 100)
    (hsw : s + w ≤ 324 / 1000) (ht : -s - 528 / 1000 ≤ t) (hd : d ≤ w + 528 / 1000) :
    0 < X1a_expr s w ell t d := by
  have hm := q1am_int_pos s w ell t d
  have hp := q1ap_int_pos s w ell t d
  have hdm : (0 : ℝ) < (q1am_dA : ℝ) := by unfold q1am_dA; norm_num
  have hdp : (0 : ℝ) < (q1ap_dA : ℝ) := by unfold q1ap_dA; norm_num
  have hqm : 0 < evalQuad6Int q1am_A ![s, w, ell, t, d, 1] / (q1am_dA : ℝ) := div_pos hm hdm
  have hqp : 0 < evalQuad6Int q1ap_A ![s, w, ell, t, d, 1] / (q1ap_dA : ℝ) := div_pos hp hdp
  have hbr := bridge_1a s w ell t d
  have hL := Lm_nonneg 2 (by norm_num) hsw ht hd
  have hcomb : 0 < (63 / 100 - w) * (evalQuad6Int q1am_A ![s, w, ell, t, d, 1] / (q1am_dA : ℝ)) +
      (w + 528 / 1000) * (evalQuad6Int q1ap_A ![s, w, ell, t, d, 1] / (q1ap_dA : ℝ)) := by
    by_cases hlt : w < 63 / 100
    · have h1 : 0 < (63 / 100 - w) * (evalQuad6Int q1am_A ![s, w, ell, t, d, 1] / (q1am_dA : ℝ)) :=
        mul_pos (by linarith) hqm
      have h2 : 0 ≤ (w + 528 / 1000) * (evalQuad6Int q1ap_A ![s, w, ell, t, d, 1] / (q1ap_dA : ℝ)) :=
        mul_nonneg (by linarith) (le_of_lt hqp)
      linarith
    · have hw_eq : w = 63 / 100 := by linarith
      rw [hw_eq]
      have h2 : 0 < (63 / 100 + 528 / 1000) * (evalQuad6Int q1ap_A ![s, 63 / 100, ell, t, d, 1] / (q1ap_dA : ℝ)) := by
        rw [← hw_eq]; exact mul_pos (by linarith) hqp
      simp only [sub_self, zero_mul, zero_add]
      exact h2
  linarith

private lemma X1b_pos {s w ell t d : ℝ}
    (hwlo : -528 / 1000 ≤ w) (hwhi : w ≤ 63 / 100)
    (hsw : s + w ≤ 324 / 1000) (ht : -s - 528 / 1000 ≤ t) (hd : d ≤ w + 528 / 1000) :
    0 < X1b_expr s w ell t d := by
  have hm := q1bm_int_pos s w ell t d
  have hp := q1bp_int_pos s w ell t d
  have hdm : (0 : ℝ) < (q1bm_dA : ℝ) := by unfold q1bm_dA; norm_num
  have hdp : (0 : ℝ) < (q1bp_dA : ℝ) := by unfold q1bp_dA; norm_num
  have hqm : 0 < evalQuad6Int q1bm_A ![s, w, ell, t, d, 1] / (q1bm_dA : ℝ) := div_pos hm hdm
  have hqp : 0 < evalQuad6Int q1bp_A ![s, w, ell, t, d, 1] / (q1bp_dA : ℝ) := div_pos hp hdp
  have hbr := bridge_1b s w ell t d
  have hL := Lm_nonneg 2 (by norm_num) hsw ht hd
  have hcomb : 0 < (63 / 100 - w) * (evalQuad6Int q1bm_A ![s, w, ell, t, d, 1] / (q1bm_dA : ℝ)) +
      (w + 528 / 1000) * (evalQuad6Int q1bp_A ![s, w, ell, t, d, 1] / (q1bp_dA : ℝ)) := by
    by_cases hlt : w < 63 / 100
    · have h1 : 0 < (63 / 100 - w) * (evalQuad6Int q1bm_A ![s, w, ell, t, d, 1] / (q1bm_dA : ℝ)) :=
        mul_pos (by linarith) hqm
      have h2 : 0 ≤ (w + 528 / 1000) * (evalQuad6Int q1bp_A ![s, w, ell, t, d, 1] / (q1bp_dA : ℝ)) :=
        mul_nonneg (by linarith) (le_of_lt hqp)
      linarith
    · have hw_eq : w = 63 / 100 := by linarith
      rw [hw_eq]
      have h2 : 0 < (63 / 100 + 528 / 1000) * (evalQuad6Int q1bp_A ![s, 63 / 100, ell, t, d, 1] / (q1bp_dA : ℝ)) := by
        rw [← hw_eq]; exact mul_pos (by linarith) hqp
      simp only [sub_self, zero_mul, zero_add]
      exact h2
  linarith

private lemma X2_pos {s w ell t d : ℝ}
    (hwlo : -528 / 1000 ≤ w) (hwhi : w ≤ 63 / 100)
    (hsw : s + w ≤ 324 / 1000) (ht : -s - 528 / 1000 ≤ t) (hd : d ≤ w + 528 / 1000) :
    0 < X2_expr s w ell t d := by
  have hm := q2m_int_pos s w ell t d
  have hp := q2p_int_pos s w ell t d
  have hdm : (0 : ℝ) < (q2m_dA : ℝ) := by unfold q2m_dA; norm_num
  have hdp : (0 : ℝ) < (q2p_dA : ℝ) := by unfold q2p_dA; norm_num
  have hqm : 0 < evalQuad6Int q2m_A ![s, w, ell, t, d, 1] / (q2m_dA : ℝ) := div_pos hm hdm
  have hqp : 0 < evalQuad6Int q2p_A ![s, w, ell, t, d, 1] / (q2p_dA : ℝ) := div_pos hp hdp
  have hbr := bridge_2 s w ell t d
  have hL := Lm_nonneg 1 (by norm_num) hsw ht hd
  have hcomb : 0 < (63 / 100 - w) * (evalQuad6Int q2m_A ![s, w, ell, t, d, 1] / (q2m_dA : ℝ)) +
      (w + 528 / 1000) * (evalQuad6Int q2p_A ![s, w, ell, t, d, 1] / (q2p_dA : ℝ)) := by
    by_cases hlt : w < 63 / 100
    · have h1 : 0 < (63 / 100 - w) * (evalQuad6Int q2m_A ![s, w, ell, t, d, 1] / (q2m_dA : ℝ)) :=
        mul_pos (by linarith) hqm
      have h2 : 0 ≤ (w + 528 / 1000) * (evalQuad6Int q2p_A ![s, w, ell, t, d, 1] / (q2p_dA : ℝ)) :=
        mul_nonneg (by linarith) (le_of_lt hqp)
      linarith
    · have hw_eq : w = 63 / 100 := by linarith
      rw [hw_eq]
      have h2 : 0 < (63 / 100 + 528 / 1000) * (evalQuad6Int q2p_A ![s, 63 / 100, ell, t, d, 1] / (q2p_dA : ℝ)) := by
        rw [← hw_eq]; exact mul_pos (by linarith) hqp
      simp only [sub_self, zero_mul, zero_add]
      exact h2
  linarith

private lemma QP_pos (s w ell t d : ℝ) : 0 < QP_expr s w ell t d := by
  rw [← bridge_P]
  have hd : (0 : ℝ) < (qP_dA : ℝ) := by unfold qP_dA; norm_num
  exact div_pos (qP_int_pos s w ell t d) hd

private lemma QC_pos (s w ell t d : ℝ) : 0 < QC_expr s w ell t d := by
  rw [← bridge_C]
  have hd : (0 : ℝ) < (qC_dA : ℝ) := by unfold qC_dA; norm_num
  exact div_pos (qC_int_pos s w ell t d) hd

private lemma QYT_pos (s w ell t d : ℝ) : 0 < QYT_expr s w ell t d := by
  rw [← bridge_YT]
  have hd : (0 : ℝ) < (qYT_dA : ℝ) := by unfold qYT_dA; norm_num
  exact div_pos (qYT_int_pos s w ell t d) hd

/-! ### Square-Completion Bound B > 0.02 * t^2 (p. 25) -/

private lemma Btilde_diff_identity (s w ell t d : ℝ) :
    let Z := phiGold - w
    let Ap : ℝ := (395 / 1000) / r5 - 81 / 100 + (kappa / 2 - 1) / n5
    let beta0 : ℝ := (615 / 1000) / r5 - ((kappa / 2 - 1) * (gGold - 1 / 2) + gGold) / n5
    let Zbeta : ℝ := Z * beta0 - gGold * (53 / 100 - 22 / 100 * w)
    Btilde_expr s w ell t d - Btilde_expr s w ell 0 0 =
      (Z * Ap - gGold * Zbeta / 2) * (t ^ 2 + d ^ 2) / 2 +
      (gGold * Zbeta / 4) * (d - phiGold * t) ^ 2 +
      Z * (2 - gGold) / (4 * n5) * t ^ 2 := by
  dsimp only
  simp only [Btilde_expr, locB, locZ, locQ, locM, locN, locCstar, locH, locL, locU, locV, locR, locW,
    locJ, locE, locI, earW_normal, kappa_eq_gGold, phiGold, r5]
  simp only [div_eq_mul_inv, show (4 * n5)⁻¹ = (4 : ℝ)⁻¹ * n5⁻¹ by ring, inv_n5_eq]
  linear_combination ((314949 / 248300 : ℝ) * t * d
    + (175143 / 99320 : ℝ) * t * d * gGold
    + (2 / 5 : ℝ) * t * d * gGold ^ 2
    + (3 / 25 : ℝ) * t * d * gGold ^ 3
    + (12 / 25 : ℝ) * t * d * gGold ^ 4
    + (-513589 / 496600 : ℝ) * t ^ 2
    + (-1783709 / 993200 : ℝ) * t ^ 2 * gGold
    + (-716803 / 993200 : ℝ) * t ^ 2 * gGold ^ 2
    + (-1 / 50 : ℝ) * t ^ 2 * gGold ^ 3
    + (-3 / 10 : ℝ) * t ^ 2 * gGold ^ 4
    + (-6 / 25 : ℝ) * t ^ 2 * gGold ^ 5
    + (-314949 / 248300 : ℝ) * w * t * d
    + (-13 / 20 : ℝ) * w * t * d * gGold
    + (9 / 25 : ℝ) * w * t * d * gGold ^ 2
    + (-12 / 25 : ℝ) * w * t * d * gGold ^ 3
    + (513589 / 496600 : ℝ) * w * t ^ 2
    + (52094 / 62075 : ℝ) * w * t ^ 2 * gGold
    + (-19 / 200 : ℝ) * w * t ^ 2 * gGold ^ 2
    + (3 / 50 : ℝ) * w * t ^ 2 * gGold ^ 3
    + (6 / 25 : ℝ) * w * t ^ 2 * gGold ^ 4) * gGold_rel

private lemma Btilde_gt_quad_t {s w ell t d : ℝ}
    (hslo : -528 / 1000 ≤ s) (hwlo : -528 / 1000 ≤ w) (hwhi : w ≤ 63 / 100)
    (hsw : s + w ≤ 324 / 1000) :
    (2 / 100 : ℝ) * t ^ 2 < Btilde_expr s w ell t d := by
  have hX0 : 0 < X1a_expr s w ell 0 0 := X1a_pos hwlo hwhi hsw (by linarith) (by linarith)
  have hB0 : 0 < Btilde_expr s w ell 0 0 := by
    have hL10 : locL1 (w / 2) (s / 2) (s / 2) (w / 2) (ell - s - w) = 0 := by
      unfold locL1 locH locL locR
      rw [show earW (1 + w / 2) (1 + w / 2) (1 + s / 2) = earW (1 + w / 2) (1 + s / 2) (1 + w / 2) by
        unfold earW; ring]
      ring
    have hD0 : locD (w / 2) (s / 2) (s / 2) (w / 2) = 0 := by
      simp only [locD]; ring
    have hPhi0 : 0 ≤ locPhi2 (w / 2) (s / 2) (s / 2) (w / 2) := by
      unfold locPhi2; positivity
    unfold X1a_expr at hX0
    dsimp only at hX0
    simp only [add_zero, sub_zero] at hX0
    linarith
  have hdiff := Btilde_diff_identity s w ell t d
  dsimp only at hdiff
  set Z := phiGold - w
  set Ap : ℝ := (395 / 1000) / r5 - 81 / 100 + (kappa / 2 - 1) / n5
  set beta0 : ℝ := (615 / 1000) / r5 - ((kappa / 2 - 1) * (gGold - 1 / 2) + gGold) / n5
  set Zbeta : ℝ := Z * beta0 - gGold * (53 / 100 - 22 / 100 * w)
  have hZpos : 98 / 100 < Z := by
    simp only [Z, phiGold]; linarith [gGold_gt_rat2]
  have hAp_eq : Ap = (-253063 / 248300 : ℝ)
    + (14 / 5 : ℝ) * gGold := by
    simp only [Ap, div_eq_mul_inv, kappa_eq_gGold, inv_n5_eq, r5]
    linear_combination ((-24 / 25 : ℝ)) * gGold_rel
  have hb0_eq : beta0 = (9357 / 24830 : ℝ)
    + (16 / 5 : ℝ) * gGold := by
    simp only [beta0, div_eq_mul_inv, kappa_eq_gGold, inv_n5_eq, r5]
    linear_combination ((-42 / 25 : ℝ)
    + (24 / 25 : ℝ) * gGold) * gGold_rel
  have htc_eq : (2 - gGold) / (4 * n5) = (1 : ℝ)
    + (-3 / 2 : ℝ) * gGold := by
    rw [div_eq_mul_inv, show (4 * n5)⁻¹ = (4 : ℝ)⁻¹ * n5⁻¹ by ring, inv_n5_eq]
    linear_combination ((2 / 5 : ℝ)) * gGold_rel
  have hAp_gt : 71 / 100 < Ap := by rw [hAp_eq]; linarith [gGold_gt_rat2, gGold_lt_rat2]
  have hb0_lo : 231 / 100 < beta0 := by rw [hb0_eq]; linarith [gGold_gt_rat2, gGold_lt_rat2]
  have hb0_hi : beta0 < 240 / 100 := by rw [hb0_eq]; linarith [gGold_gt_rat2, gGold_lt_rat2]
  have he_lo : (1 / 4 : ℝ) * Z < 53 / 100 - 22 / 100 * w := by
    simp only [Z, phiGold]; linarith [gGold_lt_rat2]
  have he_hi : 53 / 100 - 22 / 100 * w < (1 / 2 : ℝ) * Z := by
    simp only [Z, phiGold]; linarith [gGold_gt_rat2]
  have hZ_gt0 : 0 < Z := by linarith
  have hg_pos : 0 < gGold := by linarith [gGold_gt_rat2]
  have hZb_pos : 0 < Zbeta := by
    have h1 : (231 / 100 : ℝ) * Z < Z * beta0 := by
      rw [mul_comm (231 / 100 : ℝ) Z]; exact mul_lt_mul_of_pos_left hb0_lo hZ_gt0
    have h2a : gGold * (53 / 100 - 22 / 100 * w) < gGold * ((1 / 2 : ℝ) * Z) :=
      mul_lt_mul_of_pos_left he_hi hg_pos
    have h2b : (gGold * (1 / 2 : ℝ)) * Z < (31 / 100 : ℝ) * Z :=
      mul_lt_mul_of_pos_right (by linarith [gGold_lt_rat2]) hZ_gt0
    have h2c : gGold * ((1 / 2 : ℝ) * Z) = (gGold * (1 / 2 : ℝ)) * Z := by ring
    simp only [Zbeta]; linarith
  have hZb_hi : Zbeta < (9 / 4 : ℝ) * Z := by
    have h1 : Z * beta0 < (240 / 100 : ℝ) * Z := by
      rw [mul_comm (240 / 100 : ℝ) Z]; exact mul_lt_mul_of_pos_left hb0_hi hZ_gt0
    have h2a : gGold * ((1 / 4 : ℝ) * Z) < gGold * (53 / 100 - 22 / 100 * w) :=
      mul_lt_mul_of_pos_left he_lo hg_pos
    have h2b : (154 / 1000 : ℝ) * Z < (gGold * (1 / 4 : ℝ)) * Z :=
      mul_lt_mul_of_pos_right (by linarith [gGold_gt_rat2]) hZ_gt0
    have h2c : gGold * ((1 / 4 : ℝ) * Z) = (gGold * (1 / 4 : ℝ)) * Z := by ring
    simp only [Zbeta]; linarith
  have hcoeff1 : 0 ≤ Z * Ap - gGold * Zbeta / 2 := by
    have h1 : (71 / 100 : ℝ) * Z < Z * Ap := by
      rw [mul_comm (71 / 100 : ℝ) Z]; exact mul_lt_mul_of_pos_left hAp_gt hZ_gt0
    have h2a : gGold * Zbeta < gGold * ((9 / 4 : ℝ) * Z) := mul_lt_mul_of_pos_left hZb_hi hg_pos
    have h2b : (gGold * (9 / 8 : ℝ)) * Z < (70 / 100 : ℝ) * Z :=
      mul_lt_mul_of_pos_right (by linarith [gGold_lt_rat2]) hZ_gt0
    have h2c : gGold * ((9 / 4 : ℝ) * Z) / 2 = (gGold * (9 / 8 : ℝ)) * Z := by ring
    linarith
  have htc_gt : 7 / 100 < Z * ((2 - gGold) / (4 * n5)) := by
    rw [htc_eq]
    have h1 : (72 / 1000 : ℝ) < (1 : ℝ) + (-3 / 2 : ℝ) * gGold := by linarith [gGold_lt_rat2]
    have h2 : (98 / 100 : ℝ) * (72 / 1000 : ℝ) < Z * (72 / 1000 : ℝ) :=
      mul_lt_mul_of_pos_right hZpos (by norm_num)
    have h3 : Z * (72 / 1000 : ℝ) < Z * ((1 : ℝ) + (-3 / 2 : ℝ) * gGold) :=
      mul_lt_mul_of_pos_left h1 hZ_gt0
    linarith
  have ht1 : 0 ≤ (Z * Ap - gGold * Zbeta / 2) * (t ^ 2 + d ^ 2) / 2 :=
    div_nonneg (mul_nonneg hcoeff1 (add_nonneg (sq_nonneg t) (sq_nonneg d))) (by norm_num)
  have ht2 : 0 ≤ (gGold * Zbeta / 4) * (d - phiGold * t) ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (le_of_lt hg_pos) (le_of_lt hZb_pos)) (by norm_num)) (sq_nonneg _)
  have hZmul : Z * (2 - gGold) / (4 * n5) * t ^ 2 = (Z * ((2 - gGold) / (4 * n5))) * t ^ 2 := by ring
  have ht3 : (2 / 100 : ℝ) * t ^ 2 ≤ (Z * ((2 - gGold) / (4 * n5))) * t ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
  linarith

/-! ### Main Theorem 1: Lemma 5.4 One-Edge Inequalities (5.13) -/

theorem lemma_5_4_one_edge {a u v b c : ℝ}
    (hE : locE a u v b c = 0)
    (hell_lo : -163 / 1000 < a + u + v + b + c) (hell_hi : a + u + v + b + c < 6 / 100)
    (ha : -z5 ≤ a) (_hu : -z5 ≤ u) (hv : -z5 ≤ v) (_hb : -z5 ≤ b) (hc : -z5 ≤ c)
    (hab : a + b ≤ 63 / 100) :
    (2 / 100 : ℝ) * (u - v) ^ 2 < locB a u v b c ∧
    locL1 a u v b c + locD a u v b + locPhi2 a u v b +
      max (locPhi1 a u v b - (665 / 1000) * r5 * locT u v c) 0 < locB a u v b c ∧
    locL2 a u v b c < locB a u v b c := by
  set s := u + v
  set w := a + b
  set ell := a + u + v + b + c
  set t := u - v
  set d := a - b
  have ha_eq : (w + d) / 2 = a := by simp only [w, d]; ring
  have hu_eq : (s + t) / 2 = u := by simp only [s, t]; ring
  have hv_eq : (s - t) / 2 = v := by simp only [s, t]; ring
  have hb_eq : (w - d) / 2 = b := by simp only [w, d]; ring
  have hc_eq : ell - s - w = c := by simp only [ell, s, w]; ring
  have hz : z5 = 264 / 1000 := rfl
  have hslo : -528 / 1000 ≤ s := by simp only [s]; linarith
  have hwlo : -528 / 1000 ≤ w := by simp only [w]; linarith
  have hwhi : w ≤ 63 / 100 := hab
  have hsw : s + w ≤ 324 / 1000 := by simp only [s, w]; linarith
  have ht : -s - 528 / 1000 ≤ t := by simp only [s, t]; linarith
  have hd : d ≤ w + 528 / 1000 := by simp only [w, d]; linarith
  have hI : 0 < locI a u v b c := by
    unfold locI; nlinarith
  have hBtilde_eq : Btilde_expr s w ell t d = locB a u v b c - (8 / 10) * locI a u v b c := by
    unfold Btilde_expr; dsimp only
    rw [ha_eq, hu_eq, hv_eq, hb_eq, hc_eq, hE]
    ring
  have h1a : 0 < X1a_expr s w ell t d := X1a_pos hwlo hwhi hsw ht hd
  have h1b : 0 < X1b_expr s w ell t d := X1b_pos hwlo hwhi hsw ht hd
  have h2 : 0 < X2_expr s w ell t d := X2_pos hwlo hwhi hsw ht hd
  have hBt : (2 / 100 : ℝ) * t ^ 2 < Btilde_expr s w ell t d := Btilde_gt_quad_t hslo hwlo hwhi hsw
  refine ⟨?_, ?_, ?_⟩
  · rw [hBtilde_eq] at hBt; linarith
  · unfold X1b_expr at h1b
    unfold X1a_expr at h1a h1b
    dsimp only at h1a h1b
    rw [ha_eq, hu_eq, hv_eq, hb_eq, hc_eq, hBtilde_eq] at h1a h1b
    have hmax : max (locPhi1 a u v b - (665 / 1000) * r5 * locT u v c) 0 <
        locB a u v b c - (locL1 a u v b c + locD a u v b + locPhi2 a u v b) := by
      exact max_lt (by linarith) (by linarith)
    linarith
  · unfold X2_expr at h2; dsimp only at h2
    rw [ha_eq, hu_eq, hv_eq, hb_eq, hc_eq] at h2
    linarith

/-! ### Main Theorem 2: Lemma 5.4 Adjacent-Edges Inequality (5.14) -/

private lemma D0_gt_one_sixth {a u v b c : ℝ} (hell : a + u + v + b + c < 6 / 100) :
    (1 / 6 : ℝ) < D0_expr a u v b c := by
  unfold D0_expr
  dsimp only
  set x0 := (u + b) / 2
  set y0 := (a + c) / 2
  set t0 := (u - b) / 2
  set d0 := (a - c) / 2
  have hcs : (3 / 2 : ℝ) * ((63 * t0 + 7 * d0) / 80) ^ 2 ≤ (162 / 100) * (t0 ^ 2 + d0 ^ 2) := by
    have : 0 ≤ (7 * t0 - 63 * d0) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg t0, sq_nonneg d0]
  have hell_eq : a + u + v + b + c = v + 2 * x0 + 2 * y0 := by
    simp only [x0, y0]; ring
  have hsos :
      (27 - 63 * (v + x0) + 7 * y0) / 80 + (81 / 100) * (v ^ 2 + 2 * x0 ^ 2 + 2 * y0 ^ 2) +
        (v + 2 * x0 + 2 * y0) / 4 =
      (27 / 80 - ((5375 / 10000) ^ 2 + (2875 / 10000) ^ 2 / 2 + (5875 / 10000) ^ 2 / 2) / (324 / 100)) +
        (81 / 100) * (v - (5375 / 10000) / (162 / 100)) ^ 2 +
        (162 / 100) * (x0 - (2875 / 10000) / (324 / 100)) ^ 2 +
        (162 / 100) * (y0 + (5875 / 10000) / (324 / 100)) ^ 2 := by ring
  nlinarith [sq_nonneg (v - (5375 / 10000) / (162 / 100)),
    sq_nonneg (x0 - (2875 / 10000) / (324 / 100)),
    sq_nonneg (y0 + (5875 / 10000) / (324 / 100))]

private lemma Dstar_nonneg (a u v b c : ℝ) : 0 ≤ Dstar_expr a u v b c := by
  unfold Dstar_expr
  dsimp only
  set x0 := (u + b) / 2
  set y0 := (a + c) / 2
  set t0 := (u - b) / 2
  set d0 := (a - c) / 2
  set vs := v - 3 / 10
  set x0s := x0 - 1 / 10
  set y0s := y0 + 22 / 100
  set t0s := t0 - 25 / 1000
  have hcs : (3 / 2 : ℝ) * ((63 * t0s + 7 * d0) / 80) ^ 2 ≤ (162 / 100) * (t0s ^ 2 + d0 ^ 2) := by
    have : 0 ≤ (7 * t0s - 63 * d0) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg t0s, sq_nonneg d0]
  nlinarith [sq_nonneg vs, sq_nonneg x0s, sq_nonneg y0s]

private lemma quad_J_D0_identity (a u v b c x : ℝ) :
    let t0 := (u - b) / 2
    let d0 := (a - c) / 2
    let B0 := (63 * t0 + 7 * d0) / 80
    let q0 := 2 * x - 1
    x * locJ a u v b c + (1 - x) * locJnext a u v b c - 4 * x * (1 - x) * D0_expr a u v b c =
      (D0_expr a u v b c - 1 / 6) * q0 ^ 2 + (3 / 2) * (B0 - q0 / 3) ^ 2 := by
  dsimp only
  simp only [locJ, locJnext, locM, D0_expr]
  ring

private lemma four_D0_gt_r5_sub_one_side {a u v b c : ℝ}
    (hE : locE a u v b c = 0)
    (hell_lo : -163 / 1000 < a + u + v + b + c) (hell_hi : a + u + v + b + c < 6 / 100)
    (ha : -z5 ≤ a) (hv : -z5 ≤ v) (hc : -z5 ≤ c)
    (hu_pos : 0 < 1 + u) (hv_pos : 0 < 1 + v) (hT : 0 < locT u v c)
    (hmu_gt : Clin_expr a b < min (locL a u v b c) (locH a u v b c)) :
    r5 * (locG a u v b c - locMuPlus a u v b c) < 4 * D0_expr a u v b c ∧
    r5 * (locG a u v b c - locNu a u v b c) < 4 * D0_expr a u v b c := by
  set s := u + v
  set w := a + b
  set ell := a + u + v + b + c
  set t := u - v
  set d := a - b
  have ha_eq : (w + d) / 2 = a := by simp only [w, d]; ring
  have hu_eq : (s + t) / 2 = u := by simp only [s, t]; ring
  have hv_eq : (s - t) / 2 = v := by simp only [s, t]; ring
  have hb_eq : (w - d) / 2 = b := by simp only [w, d]; ring
  have hc_eq : ell - s - w = c := by simp only [ell, s, w]; ring
  have hI : 0 < locI a u v b c := by unfold locI; nlinarith
  have hP := QP_pos s w ell t d
  have hC := QC_pos s w ell t d
  have hYT := QYT_pos s w ell t d
  unfold QP_expr at hP; dsimp only at hP; rw [ha_eq, hu_eq, hv_eq, hb_eq, hc_eq, hE] at hP
  unfold QC_expr at hC; dsimp only at hC; rw [ha_eq, hu_eq, hv_eq, hb_eq, hc_eq, hE] at hC
  unfold QYT_expr at hYT; dsimp only at hYT; rw [ha_eq, hu_eq, hv_eq, hb_eq, hc_eq, hE] at hYT
  have hDstar : 0 ≤ (v + z5) * Dstar_expr a u v b c :=
    mul_nonneg (by linarith) (Dstar_nonneg a u v b c)
  have hy0_nn : 0 ≤ (a + c) / 2 + z5 := by linarith
  have hvy0 : 0 ≤ (v + z5) * ((a + c) / 2 + z5) := mul_nonneg (by linarith) hy0_nn
  have hr5 : (0 : ℝ) < r5 := by unfold r5; norm_num
  have hF_le : Fpol_expr a u v b c ≤ (1 + v) * D0_expr a u v b c - (r5 / 4) * locWcal a u v b c := by
    unfold Fpol_expr; linarith
  refine ⟨?_, ?_⟩
  · -- 4 * D0 > r5 * (G - muPlus)
    have h1 : 0 < (1 + v) * D0_expr a u v b c - (r5 / 4) * locWcal a u v b c + (r5 / 4) * Clin_expr a b := by
      linarith
    have h2 : (r5 / 4) * (locWcal a u v b c - min (locL a u v b c) (locH a u v b c)) <
        (1 + v) * D0_expr a u v b c := by nlinarith
    have hGeq : locG a u v b c - locMuPlus a u v b c =
        (locWcal a u v b c - min (locL a u v b c) (locH a u v b c)) / (1 + v) := by
      unfold locG locMuPlus; ring
    rw [hGeq]
    rw [show r5 * ((locWcal a u v b c - min (locL a u v b c) (locH a u v b c)) / (1 + v)) =
        (r5 * (locWcal a u v b c - min (locL a u v b c) (locH a u v b c))) / (1 + v) by ring]
    rw [div_lt_iff₀ hv_pos]
    linarith
  · -- 4 * D0 > r5 * (G - nu)
    have hP1 : (1 + u) * Ylin_expr a u v c < locL a u v b c + locR a u v b c + locW a u v b c / 2 := by
      linarith
    have hYT_lt : Ylin_expr a u v c * locT u v c <
        (locL a u v b c + locR a u v b c + locW a u v b c / 2) * locT u v c / (1 + u) := by
      rw [lt_div_iff₀ hu_pos]
      nlinarith
    have h1 : 0 < (1 + v) * D0_expr a u v b c - (r5 / 4) * locWcal a u v b c +
        (r5 / 4) * (Ylin_expr a u v c * locT u v c) := by linarith
    have h2 : (r5 / 4) * (locWcal a u v b c - (locL a u v b c + locR a u v b c + locW a u v b c / 2) * locT u v c / (1 + u)) <
        (1 + v) * D0_expr a u v b c := by nlinarith
    have hGeq : locG a u v b c - locNu a u v b c =
        (locWcal a u v b c - (locL a u v b c + locR a u v b c + locW a u v b c / 2) * locT u v c / (1 + u)) / (1 + v) := by
      unfold locG locNu locLam
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
    rw [hGeq]
    rw [show r5 * ((locWcal a u v b c - (locL a u v b c + locR a u v b c + locW a u v b c / 2) * locT u v c / (1 + u)) / (1 + v)) =
        (r5 * (locWcal a u v b c - (locL a u v b c + locR a u v b c + locW a u v b c / 2) * locT u v c / (1 + u))) / (1 + v) by ring]
    rw [div_lt_iff₀ hv_pos]
    linarith

private lemma earW_comm (d_i x y : ℝ) : earW d_i x y = earW d_i y x := by
  unfold earW; ring

private lemma refl_invariants (a u v b c : ℝ) :
    locE c b v u a = locE a u v b c ∧
    D0_expr c b v u a = D0_expr a u v b c ∧
    locG c b v u a = locG a u v b c ∧
    locMuPlus c b v u a = locMuMinusNext a u v b c ∧
    locNu c b v u a = locNuNext a u v b c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold locE locN; ring
  · unfold D0_expr; ring
  · unfold locG locWcal locL locU locR locW
    rw [earW_comm (1 + c), earW_comm (1 + a), earW_comm (1 + b), earW_comm (1 + u)]
    ring
  · unfold locMuPlus locMuMinusNext locH locL locR locU locW
    rw [earW_comm (1 + c) (1 + u) (1 + v), earW_comm (1 + u) (1 + b) (1 + c)]
    rw [add_comm (earW (1 + c) (1 + v) (1 + u))]
  · unfold locNu locNuNext locLam locT locL locR locW locU
    rw [earW_comm (1 + c) (1 + u) (1 + v), earW_comm (1 + u) (1 + b) (1 + c),
      earW_comm (1 + a) (1 + v) (1 + b)]
    ring

theorem lemma_5_4_adjacent {a u v b c : ℝ}
    (hE : locE a u v b c = 0)
    (hell_lo : -163 / 1000 < a + u + v + b + c) (hell_hi : a + u + v + b + c < 6 / 100)
    (ha : -z5 ≤ a) (_hu : -z5 ≤ u) (hv : -z5 ≤ v) (_hb : -z5 ≤ b) (hc : -z5 ≤ c)
    (hu_pos : 0 < 1 + u) (hv_pos : 0 < 1 + v) (hb_pos : 0 < 1 + b)
    (hT1 : 0 < locT u v c) (hT2 : 0 < locT v b a)
    (hmu1 : Clin_expr a b < min (locL a u v b c) (locH a u v b c))
    (hmu2 : Clin_expr c u < min (locW a u v b c) ((locU a u v b c + locW a u v b c) / 2)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      r5 * locGhat a u v b c * x * (1 - x) <
        x * locJ a u v b c + (1 - x) * locJnext a u v b c := by
  have h1 := four_D0_gt_r5_sub_one_side hE hell_lo hell_hi ha hv hc hu_pos hv_pos hT1 hmu1
  have hinv := refl_invariants a u v b c
  have hEr : locE c b v u a = 0 := by rw [hinv.1, hE]
  have hsumr : c + b + v + u + a = a + u + v + b + c := by ring
  have hT2r : 0 < locT b v a := by unfold locT at hT2 ⊢; linarith
  have hmu2r : Clin_expr c u < min (locL c b v u a) (locH c b v u a) := by
    have hL : locL c b v u a = locW a u v b c := by unfold locL locW; exact earW_comm _ _ _
    have hR : locR c b v u a = locU a u v b c := by unfold locR locU; exact earW_comm _ _ _
    unfold locH; rw [hL, hR]
    simpa [add_comm] using hmu2
  have h2 := four_D0_gt_r5_sub_one_side hEr (by linarith) (by linarith) hc hv ha hb_pos hv_pos hT2r hmu2r
  rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2] at h2
  have h4D0 : r5 * locGhat a u v b c < 4 * D0_expr a u v b c := by
    unfold locGhat
    have hr5 : (0 : ℝ) < r5 := by unfold r5; norm_num
    have hmin_cases :
        min (min (locMuPlus a u v b c) (locMuMinusNext a u v b c)) (min (locNu a u v b c) (locNuNext a u v b c)) = locMuPlus a u v b c ∨
        min (min (locMuPlus a u v b c) (locMuMinusNext a u v b c)) (min (locNu a u v b c) (locNuNext a u v b c)) = locMuMinusNext a u v b c ∨
        min (min (locMuPlus a u v b c) (locMuMinusNext a u v b c)) (min (locNu a u v b c) (locNuNext a u v b c)) = locNu a u v b c ∨
        min (min (locMuPlus a u v b c) (locMuMinusNext a u v b c)) (min (locNu a u v b c) (locNuNext a u v b c)) = locNuNext a u v b c := by
      rcases min_choice (min (locMuPlus a u v b c) (locMuMinusNext a u v b c)) (min (locNu a u v b c) (locNuNext a u v b c)) with hm | hm
      · rw [hm]
        rcases min_choice (locMuPlus a u v b c) (locMuMinusNext a u v b c) with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rw [hm]
        rcases min_choice (locNu a u v b c) (locNuNext a u v b c) with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
    rcases hmin_cases with hm | hm | hm | hm <;> rw [hm]
    · exact h1.1
    · exact h2.1
    · exact h1.2
    · exact h2.2
  have hD0_gt := D0_gt_one_sixth hell_hi
  intro x ⟨hx0, hx1⟩
  have hid := quad_J_D0_identity a u v b c x
  dsimp only at hid
  have hq0_sq : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
  have hB0_sq : 0 ≤ ((63 * ((u - b) / 2) + 7 * ((a - c) / 2)) / 80 - (2 * x - 1) / 3) ^ 2 := sq_nonneg _
  have hq_nn : 0 ≤ (D0_expr a u v b c - 1 / 6) * (2 * x - 1) ^ 2 :=
    mul_nonneg (by linarith) hq0_sq
  have hB_nn : 0 ≤ (3 / 2 : ℝ) * ((63 * ((u - b) / 2) + 7 * ((a - c) / 2)) / 80 - (2 * x - 1) / 3) ^ 2 :=
    mul_nonneg (by norm_num) hB0_sq
  by_cases hmid : 0 < x * (1 - x)
  · have hlt : r5 * locGhat a u v b c * x * (1 - x) < 4 * x * (1 - x) * D0_expr a u v b c := by
      have hmul := mul_lt_mul_of_pos_right h4D0 hmid
      linarith
    linarith
  · have hzero : x * (1 - x) = 0 := le_antisymm (not_lt.mp hmid) (mul_nonneg hx0 (sub_nonneg.mpr hx1))
    have hq1 : (2 * x - 1) ^ 2 = 1 := by linear_combination -4 * hzero
    have h4zero : 4 * x * (1 - x) * D0_expr a u v b c = 0 := by
      rw [show 4 * x * (1 - x) * D0_expr a u v b c = 4 * (x * (1 - x)) * D0_expr a u v b c by ring, hzero]; ring
    have hlhs : r5 * locGhat a u v b c * x * (1 - x) = 0 := by
      rw [show r5 * locGhat a u v b c * x * (1 - x) = r5 * locGhat a u v b c * (x * (1 - x)) by ring, hzero, mul_zero]
    rw [hlhs]
    rw [h4zero, hq1] at hid
    linarith

end

end KuperbergArea
