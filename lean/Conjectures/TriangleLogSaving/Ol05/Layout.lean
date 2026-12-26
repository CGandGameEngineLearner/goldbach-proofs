import Mathlib
import Conjectures.TriangleLogSaving.Ol05.Base

/- ShapeFive -/

namespace F
open Finset

def triTape : ℕ := 11037165183380034584457109285741863243668311874526022722635768408500690340141658918047919216878485813798117347540203373940626651536067399022055893393324430186819410255621201986968008835200266772709525559582414086690101346574042294596087848992403851481811446378524694189682556844770807719619545154417187265195324824720894509765425547587177679520529161540462101158043112307638325742393234752122424423320441600035420523589991630579160608435938524593060216518460888923660638653110750821775629087740463377317455801530004292722176745837129221890241666327297302449520498157020633842067740673126356223893154512168113950018255563558105956261560310946332492495661711220832960031847084271492436951400438708896594011683319982621112212658298498001570095336516123274731422945843459270534136724820502253659780313339536742173052828544307383771112701195046906849129654072756296436176353721797609458536498935991691724085396925192146040347654790454622553380372278303259027011125514906648003578803372943088889211954165084955299035094282338844434031828121767504723408175130533169699965081966112985089511930575823280471244838407513847907591034666362648449006199889622608424218806509505555219201422166750192075175228928684267944078810490341056526730390659586888116675390057207952716258687390648735513106749272244767624021090246448774988004344526369194614961886323736523000077030866267821863242018499204742452766736575055919843895035103922157941409259873979758736601530630326687420870076746504750392970525282823604004385235045346505535693464605356261021854176709295098926838631983462984330769975322422863923965452553724821956146453940551075618030276245312764244094694959580167401888811699649469783362006668023477902431713237733520413214842781158189218938018364634382901700918664411069950699240021381448598041778644926017713830474508567482816841029709966173799753436317250415398535290103747721161756686948300058742746472766324818899934308481125639687198990172955215645369550125185430475864492339753580886796179922257598224683393698757280549930453262801605868740452885802871536962091078533758692867203024034826436544978118652804898595615900624866379350579240341797595322067705891037054893137088142863222345934117371993548905504935455188142401499900709444010049687211010818651036036898913268887295243032911694465127218859424977725310992076361586641997829647417553430487807118053541593769113864532937335950597057664382392683854288969092171406002041082830703534128112108871958291881023321834967992396769491174449151096806682008192621573878117350760865252078614178066528438081011140684488843545509386869776105467171434839960712335663800586493366984540485628665596919855474098025192510897355451989425659826582160064040574178306463348140755032562195956014696853582756423021508885765015514777734513064336450254028923233176369220150368326016091806116784925572827996053680426726681208201073574421031262185717233237466075077026107785088209677428951784485207123824016454787818503689531450917834063672868027373106375667412178636184969894698898777272033369170348299913699815777718974400665818467934426747662567403035888791532063910806422622938277302811435877697659893263902754563997591670416585467712804556164245425731719188541621484111781684652058502115124932985440123224113563560344541549647381678394293903977329077005014460828777998147120460487260899800425626147086858285256425925991265015374166854369966378757303556377707077506719023159056016989926745334868915606141277607890084911351538213761578131060695048244956132004606995024804518916751390190745947578246644575806559774788439213667557917168089213434911482116929855938040860231808610218539202428044761628544626316532620973094919806529538027729943866880172323355248444161637386169299849816111780950818210772155212428782453220962941670864505662277212090504531485992698510632050256692472835009303227866311384566002441295854823951360093048686066729784084606972690499204645519997533275822915730430722364451274609073906485060916175863085483676441541631919421093232950218350949881370232421019962962851201968596566680455046913452448693475945283728199118858077418973285832494815052823880944573135736133975263050407330443525633846424034714342596764461229577300738325133374636379693988776165482398509741380212824612611240079936414716918808181994600834290457953136106010043091260665716521241397025898458260912898754507099487960884270501044591307856863675955765249504850572457781571080186251748314643904840111915539747076914357025016844159606841750053957729332583617338471286102187650967679884595786330487027526835638078638836760284972351516754261517200912379517107635202165735274226442163749321451857470108122663974128067523290608587486266448758032534510925390295050719569689863477883773383211665665035625126382361824759474456299397881571495123104975140518752133099127744682653440690703985944454499298916976840306033454574485378493849332204217034108806655936757323296813026982912624157563892882032439654833315049530939918844860357381281627398511189868395003425285936189400404380679479415705720218687620185952016547742447020793916760798744756393684705285025290470861907881748791656336581167861506178743015310009464206568321427197152690341198996307130667552440332744558422017637470373567807581105997489132266678274875040995067924589833443474992815683973154226282805857565487252819519797793293572083410867116199338376337348284718541765975778714973675816453690897897236635359759784663065109334123807838844104426214924977245538887091293255249853246261086489986256689038711771120606083542778738175637100320781877035061530344325394300706448671893707471874484937045568686655216907954258837111193071227852782127229965418155778562222229179808932621276039476771975864686696377454029279603771207796409898498723620637483504657265640024387714154548918192969616982839199162424207571174354712210934656589478807883356759325508501308549467966717109985617414670710978529783818636612783989750703847636016248707957367532504462012113433337702165901300119960230044137112600349946808352366762438042461811361112229644210718814487732791530568896919555964886293988619509156479972643299407279366180230932333492088560371975780404350105986279996633611881632316872197571627730673328909398269539399464789847406873183822202206193144939980273128112537056859864416737270782904684159068404356864275213074274538762613157757194519025856143450955094681198485972480044090527679611456460960274988032337235969232574590858095246050812422444338264633369819718305348609874401579331755910847405292242090503319546194298757962792509371049751503355583881320843816198721959454705686194213975706308738195937612586823835455827518043814396924832372744411326950302306778560768009845592621525078947994400434510338816008542367922860958355926134047502767779995061523690521049409980502659015640644597947848737420272658678103180473550190218322986654691946759992160953822907433518402927134392805411705473293212750408572416768492054995009406083411380754306520185524523131830311223565142749875467405766228488262277009253689799575011239787134214741113485625107170860460105135481007217269776268248366931540754428214083921405438949954046402585733924539498087100973743326703208056812664613407491450741004305325253022238648958117135480299746754037128503301069280306426691583174366684060133908202257749897078402796678434139196043487223236382649212162519030097932685417195822336917797766904757962229457124020474135829383446392543342432886852215930155771985445624703223963625308855865007827777048538584283983603881213458383503205264861757536705520575320842464710835149446322369478999588271597824209908136983879487637987071625685847689997401696903761773393142571033881146083404015173139059359054863076005540948333752246848278199120438840464200053789773755153806366943127386164355116755764129151917237856070689832711055460864228567189234409349401228721308202210502696725886715427360223997372285618957002669765742666266489351782653556862975538632719355936456203793900460382216160227068645007052337042354582685333264144973704301414286485802044775529423279284990726198741867002138943084282109364277193205531529955133411784725038507878268314015520720785696752807791867521289401782677763583628529013200778615925219800936905434839588713189937943620173875009674249854216315492769363675071179416995387331381381746895772447845020730837626216969723440076580436988331695029724996816182687267152573514160849124676996885695051736384320005286638988231414107611209914327387024017583656320370042502201207023601920

def tri (t : ℕ) : ℕ × ℕ × ℕ :=
  let x := triTape >>> (24*t)
  (x % 256, (x >>> 8) % 256, (x >>> 16) % 256)

def abMix (V : Finset ℕ) (i : ℕ) : Prop :=
  ((∃ x ∈ D, x ∈ V ∧ x ∈ r i) ∧ (∃ x ∈ D, x ∉ V ∧ x ∈ r i)) ∧
  ((∃ x ∈ D, x ∈ V ∧ x ∉ r i) ∧ (∃ x ∈ D, x ∉ V ∧ x ∉ r i))

def abPart (i : ℕ) (p : Bool) : ℕ := if p then code i else code i ^^^ full

def abFace (i j k s : ℕ) : ℕ :=
  full &&& abPart i (s.testBit 0) &&& abPart j (s.testBit 1) &&& abPart k (s.testBit 2)

def abClosed (a b c d : ℕ) : Prop :=
  (a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0) ∧
  (a ≠ 0 → b ≠ 0 → d ≠ 0 → c ≠ 0) ∧
  (a ≠ 0 → c ≠ 0 → d ≠ 0 → b ≠ 0) ∧
  (b ≠ 0 → c ≠ 0 → d ≠ 0 → a ≠ 0)

instance abClosedDec (a b c d : ℕ) : Decidable (abClosed a b c d) := by
  unfold abClosed
  infer_instance

def abComplete (a b c d : ℕ) : Prop := a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0

instance abCompleteDec (a b c d : ℕ) : Decidable (abComplete a b c d) := by
  unfold abComplete
  infer_instance

def shapeOK (i j k : ℕ) : Prop :=
  i ∈ I ∧ i ∉ L ∧ j ∈ I ∧ j ∉ L ∧ k ∈ I ∧ k ∉ L ∧
  code i ≠ code j ∧ code i ≠ code k ∧ code j ≠ code k ∧
  let f := abFace i j k
  (abComplete (f 0) (f 3) (f 5) (f 6) ∨ abComplete (f 1) (f 2) (f 4) (f 7)) ∧
  abClosed (f 0) (f 3) (f 5) (f 6) ∧ abClosed (f 1) (f 2) (f 4) (f 7)

instance shapeOKDec (i j k : ℕ) : Decidable (shapeOK i j k) := by
  simp only [shapeOK]
  infer_instance

end F

/- GeoFive -/

namespace F
open Finset

def cube (a b c : Finset ℕ) (x : ℕ) : ℕ :=
  (if x ∈ a then 1 else 0) + (if x ∈ b then 2 else 0) + (if x ∈ c then 4 else 0)

def cubePattern (P : ℕ → Prop) : Prop :=
  (P 0 ∨ P 2 ∨ P 4 ∨ P 6) ∧ (P 1 ∨ P 3 ∨ P 5 ∨ P 7) ∧
  (P 0 ∨ P 1 ∨ P 4 ∨ P 5) ∧ (P 2 ∨ P 3 ∨ P 6 ∨ P 7) ∧
  (P 0 ∨ P 1 ∨ P 2 ∨ P 3) ∧ (P 4 ∨ P 5 ∨ P 6 ∨ P 7)

def cubeClosed (R : ℕ → Prop) (i j k l : ℕ) : Prop :=
  (R i → R j → R k → R l) ∧ (R i → R j → R l → R k) ∧
  (R i → R k → R l → R j) ∧ (R j → R k → R l → R i)

def cubeShape (R : ℕ → Prop) : Prop :=
  ((R 0 ∧ R 3 ∧ R 5 ∧ R 6) ∨ (R 1 ∧ R 2 ∧ R 4 ∧ R 7)) ∧
  cubeClosed R 0 3 5 6 ∧ cubeClosed R 1 2 4 7

namespace CG

def entry (i x : ℕ) : ℕ := (x / 2^i) % 2

def quad (u v w z : ℕ) : Prop :=
  ∀ i ∈ Finset.range 3, entry i u + entry i v + entry i w + entry i z = 2

instance quadDec (u v w z : ℕ) : Decidable (quad u v w z) := by
  unfold quad
  infer_instance

def exposed (P : ℕ → Prop) : Prop :=
  (P 0 ∧ P 7) ∨ (P 1 ∧ P 6) ∨ (P 2 ∧ P 5) ∨ (P 3 ∧ P 4) ∨
  (P 0 ∧ P 3 ∧ P 5) ∨ (P 0 ∧ P 3 ∧ P 6) ∨ (P 0 ∧ P 5 ∧ P 6) ∨ (P 3 ∧ P 5 ∧ P 6) ∨
  (P 1 ∧ P 2 ∧ P 4) ∨ (P 1 ∧ P 2 ∧ P 7) ∨ (P 1 ∧ P 4 ∧ P 7) ∨ (P 2 ∧ P 4 ∧ P 7)

set_option maxHeartbeats 1500000 in
theorem exposed_of_pattern {P : ℕ → Prop} (h : cubePattern P) : exposed P := by
  unfold cubePattern at h
  unfold exposed
  grind

theorem majority {P R : ℕ → Prop} (h : cubePattern P) (le : ∀ k, P k → R k)
    (hs : cubeShape R) :
    ∃ i j k l, quad i j k l ∧ P i ∧ P j ∧ P k ∧ R l := by
  obtain ⟨_,⟨e₀,e₁,e₂,e₃⟩,⟨o₀,o₁,o₂,o₃⟩⟩ := hs
  rcases exposed_of_pattern h with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ |
    ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ |
    ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩
  · exact ⟨0,7,0,7,by decide,u,v,u,le _ v⟩
  · exact ⟨1,6,1,6,by decide,u,v,u,le _ v⟩
  · exact ⟨2,5,2,5,by decide,u,v,u,le _ v⟩
  · exact ⟨3,4,3,4,by decide,u,v,u,le _ v⟩
  · exact ⟨0,3,5,6,by decide,u,v,w,e₀ (le _ u) (le _ v) (le _ w)⟩
  · exact ⟨0,3,6,5,by decide,u,v,w,e₁ (le _ u) (le _ v) (le _ w)⟩
  · exact ⟨0,5,6,3,by decide,u,v,w,e₂ (le _ u) (le _ v) (le _ w)⟩
  · exact ⟨3,5,6,0,by decide,u,v,w,e₃ (le _ u) (le _ v) (le _ w)⟩
  · exact ⟨1,2,4,7,by decide,u,v,w,o₀ (le _ u) (le _ v) (le _ w)⟩
  · exact ⟨1,2,7,4,by decide,u,v,w,o₁ (le _ u) (le _ v) (le _ w)⟩
  · exact ⟨1,4,7,2,by decide,u,v,w,o₂ (le _ u) (le _ v) (le _ w)⟩
  · exact ⟨2,4,7,1,by decide,u,v,w,o₃ (le _ u) (le _ v) (le _ w)⟩

theorem complete {R : ℕ → Prop} (hs : (R 0 ∧ R 3 ∧ R 5 ∧ R 6) ∨ (R 1 ∧ R 2 ∧ R 4 ∧ R 7)) (u : ℕ) (hu : u < 8) (hr : R u) :
    ∃ v w z, quad u v w z ∧ R v ∧ R w ∧ R z := by
  rcases hs with ⟨h₀,h₃,h₅,h₆⟩ | ⟨h₁,h₂,h₄,h₇⟩
  · interval_cases u
    · exact ⟨3,5,6,by decide,h₃,h₅,h₆⟩
    · exact ⟨6,1,6,by decide,h₆,hr,h₆⟩
    · exact ⟨5,2,5,by decide,h₅,hr,h₅⟩
    · exact ⟨0,5,6,by decide,h₀,h₅,h₆⟩
    · exact ⟨3,4,3,by decide,h₃,hr,h₃⟩
    · exact ⟨0,3,6,by decide,h₀,h₃,h₆⟩
    · exact ⟨0,3,5,by decide,h₀,h₃,h₅⟩
    · exact ⟨0,7,0,by decide,h₀,hr,h₀⟩
  · interval_cases u
    · exact ⟨7,0,7,by decide,h₇,hr,h₇⟩
    · exact ⟨2,4,7,by decide,h₂,h₄,h₇⟩
    · exact ⟨1,4,7,by decide,h₁,h₄,h₇⟩
    · exact ⟨4,3,4,by decide,h₄,hr,h₄⟩
    · exact ⟨1,2,7,by decide,h₁,h₂,h₇⟩
    · exact ⟨2,5,2,by decide,h₂,hr,h₂⟩
    · exact ⟨1,6,1,by decide,h₁,hr,h₁⟩
    · exact ⟨1,2,4,by decide,h₁,h₂,h₄⟩

def flag (U : Finset ℕ) (x : ℕ) : ℕ := if x ∈ U then 1 else 0

theorem facts (a b c : Finset ℕ) (x : ℕ) :
    cube a b c x < 8 ∧ entry 0 (cube a b c x) = flag a x ∧
    entry 1 (cube a b c x) = flag b x ∧ entry 2 (cube a b c x) = flag c x := by
  by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> by_cases hc : x ∈ c <;>
    simp [cube, entry, flag, ha, hb, hc]

def sign (U : Finset ℕ) (x : ℕ) : ℝ := if x ∈ U then -1 else 1

theorem sign_flag (U : Finset ℕ) (x : ℕ) : sign U x = 1 - 2*(flag U x : ℝ) := by
  by_cases h : x ∈ U <;> norm_num [sign,flag,h]

theorem lin_eq (U : Finset ℕ) (m : ℕ → ℝ) :
    lin U m = ∑ x ∈ D, sign U x * m x := by
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ U <;> simp [sign,h]

def mass (x y z w t : ℕ) : ℝ :=
  (if t = x then 1 else 0) + (if t = y then 1 else 0) +
  (if t = z then 1 else 0) + (if t = w then 1 else 0)

theorem mass_nn (x y z w t : ℕ) : 0 ≤ mass x y z w t := by
  unfold mass
  positivity

theorem mass_pos (x y z w : ℕ) : 0 < mass x y z w x := by
  simp only [mass, ite_true]
  positivity

theorem eval_mass (U : Finset ℕ) {x y z w : ℕ} (hx : x ∈ D) (hy : y ∈ D)
    (hz : z ∈ D) (hw : w ∈ D) :
    lin U (mass x y z w) = sign U x + sign U y + sign U z + sign U w := by
  rw [lin_eq]
  simp only [mass, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq',
    ite_eq_left hx, ite_eq_left hy, ite_eq_left hz, ite_eq_left hw]

theorem mass_zero (U : Finset ℕ) {x y z w : ℕ} (hx : x ∈ D) (hy : y ∈ D)
    (hz : z ∈ D) (hw : w ∈ D)
    (hc : flag U x + flag U y + flag U z + flag U w = 2) :
    lin U (mass x y z w) = 0 := by
  have h : (flag U x : ℝ) + flag U y + flag U z + flag U w = 2 := by exact_mod_cast hc
  rw [eval_mass U hx hy hz hw]
  simp only [sign_flag]
  linarith only [h]

def flat (a b c : Finset ℕ) (m : ℕ → ℝ) : Prop :=
  (∀ i ∈ D, 0 ≤ m i) ∧ lin a m = 0 ∧ lin b m = 0 ∧ lin c m = 0

theorem mass_flat (a b c : Finset ℕ) {x y z w : ℕ} (hx : x ∈ D) (hy : y ∈ D)
    (hz : z ∈ D) (hw : w ∈ D)
    (h : quad (cube a b c x) (cube a b c y) (cube a b c z) (cube a b c w)) :
    flat a b c (mass x y z w) := by
  refine ⟨fun i _ => mass_nn _ _ _ _ i, mass_zero a hx hy hz hw ?_,
    mass_zero b hx hy hz hw ?_, mass_zero c hx hy hz hw ?_⟩
  · simpa only [(facts a b c x).2.1, (facts a b c y).2.1,
      (facts a b c z).2.1, (facts a b c w).2.1] using h 0 (by decide)
  · simpa only [(facts a b c x).2.2.1, (facts a b c y).2.2.1,
      (facts a b c z).2.2.1, (facts a b c w).2.2.1] using h 1 (by decide)
  · simpa only [(facts a b c x).2.2.2, (facts a b c y).2.2.2,
      (facts a b c z).2.2.2, (facts a b c w).2.2.2] using h 2 (by decide)

theorem lin_sum (U : Finset ℕ) (m : ℕ → ℕ → ℝ) :
    lin U (fun i => ∑ x ∈ D, m x i) = ∑ x ∈ D, lin U (m x) := by
  simp only [lin_eq, mul_sum]
  exact sum_comm

set_option maxRecDepth 2048 in
theorem pos_base (a b c : Finset ℕ) {R : ℕ → Prop}
    (hr : ∀ k, R k → ∃ x ∈ D, cube a b c x = k)
    (hs : cubeShape R) :
    ∃ m, (∀ x ∈ D, 0 < m x) ∧ flat a b c m := by
  have point : ∀ x ∈ D, ∃ m, 0 < m x ∧ flat a b c m := by
    intro x hx
    let S := fun k => ∃ y ∈ D, cube a b c y = k
    have ht : (S 0 ∧ S 3 ∧ S 5 ∧ S 6) ∨ (S 1 ∧ S 2 ∧ S 4 ∧ S 7) := by
      rcases hs.1 with ⟨f,g,h,i⟩ | ⟨f,g,h,i⟩
      · exact Or.inl ⟨hr _ f,hr _ g,hr _ h,hr _ i⟩
      · exact Or.inr ⟨hr _ f,hr _ g,hr _ h,hr _ i⟩
    obtain ⟨v,w,z,hq,⟨i,hi,ei⟩,⟨j,hj,ej⟩,⟨k,hk,ek⟩⟩ :=
      complete ht (cube a b c x) (facts a b c x).1 ⟨x,hx,rfl⟩
    exact ⟨mass x i j k, mass_pos x i j k, mass_flat a b c hx hi hj hk
      (by rw [ei,ej,ek]; exact hq)⟩
  choose! m hm using point
  refine ⟨fun i => ∑ x ∈ D, m x i, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    refine lt_of_lt_of_le (hm i hi).1 ?_
    exact single_le_sum (f := fun x => m x i) (fun x hx => (hm x hx).2.1 i hi) hi
  · intro i hi
    exact sum_nonneg fun x hx => (hm x hx).2.1 i hi
  · rw [lin_sum]
    exact sum_eq_zero fun x hx => (hm x hx).2.2.1
  · rw [lin_sum]
    exact sum_eq_zero fun x hx => (hm x hx).2.2.2.1
  · rw [lin_sum]
    exact sum_eq_zero fun x hx => (hm x hx).2.2.2.2

theorem direction (a b c V : Finset ℕ) {P R : ℕ → Prop} (s : ℝ)
    (hp : ∀ k, P k → ∃ x ∈ D, sign V x = s ∧ cube a b c x = k)
    (hr : ∀ k, R k → ∃ x ∈ D, cube a b c x = k)
    (hs : cubeShape R) (le : ∀ k, P k → R k) (hP : cubePattern P) :
    ∃ m, flat a b c m ∧ (lin V m = 3*s + 1 ∨ lin V m = 3*s - 1) := by
  obtain ⟨i,j,k,l,hq,hi,hj,hk,hl⟩ := majority hP le hs
  obtain ⟨x,hx,sx,ex⟩ := hp i hi
  obtain ⟨y,hy,sy,ey⟩ := hp j hj
  obtain ⟨z,hz,sz,ez⟩ := hp k hk
  obtain ⟨w,hw,ew⟩ := hr l hl
  refine ⟨mass x y z w, mass_flat a b c hx hy hz hw (by rw [ex,ey,ez,ew]; exact hq), ?_⟩
  rw [eval_mass V hx hy hz hw, sx,sy,sz]
  by_cases h : w ∈ V
  · right
    rw [show sign V w = -1 by simp [sign,h]]
    ring
  · left
    rw [show sign V w = 1 by simp [sign,h]]
    ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem lin_adjust (U : Finset ℕ) (m n : ℕ → ℝ) (t : ℝ) :
    lin U (fun i => m i + t*n i) = lin U m + t*lin U n := by
  simp only [lin_eq, mul_add, sum_add_distrib, mul_sum]
  rw [add_right_inj]
  exact sum_congr rfl fun i _ => by ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem finish (a b c V : Finset ℕ) (m n : ℕ → ℝ) (hpos : ∀ x ∈ D, 0 < m x)
    (hm : flat a b c m) (hn : flat a b c n) (hne : lin V n ≠ 0)
    (hnn : 0 ≤ -lin V m / lin V n) :
    ∃ w, (∀ x ∈ D, 0 < w x) ∧ lin V w = 0 ∧ lin a w = 0 ∧ lin b w = 0 ∧ lin c w = 0 := by
  let t := -lin V m / lin V n
  refine ⟨fun i => m i + t * n i, fun i hi =>
    lt_of_lt_of_le (hpos i hi) (le_add_of_nonneg_right (mul_nonneg hnn (hn.1 i hi))), ?_, ?_, ?_, ?_⟩
  · rw [lin_adjust, show t * lin V n = -lin V m from div_mul_cancel₀ _ hne, add_neg_cancel]
  · rw [lin_adjust, hm.2.1, hn.2.1, mul_zero, add_zero]
  · rw [lin_adjust, hm.2.2.1, hn.2.2.1, mul_zero, add_zero]
  · rw [lin_adjust, hm.2.2.2, hn.2.2.2, mul_zero, add_zero]

end CG

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem geom_balance (a b c V : Finset ℕ) (P N : ℕ → Prop)
    (hp : ∀ k, P k → ∃ x ∈ D, x ∈ V ∧ cube a b c x = k)
    (hn : ∀ k, N k → ∃ x ∈ D, x ∉ V ∧ cube a b c x = k)
    (hbase : cubeShape (fun k => P k ∨ N k))
    (hP : cubePattern P) (hN : cubePattern N) :
    ∃ m, (∀ x ∈ D, 0 < m x) ∧ lin V m = 0 ∧ lin a m = 0 ∧ lin b m = 0 ∧ lin c m = 0 := by
  have hr : ∀ k, P k ∨ N k → ∃ x ∈ D, cube a b c x = k := by
    intro k h
    rcases h with h | h
    · obtain ⟨x,hx,_,e⟩ := hp k h
      exact ⟨x,hx,e⟩
    · obtain ⟨x,hx,_,e⟩ := hn k h
      exact ⟨x,hx,e⟩
  obtain ⟨m,hpos,hm⟩ := CG.pos_base a b c hr hbase
  by_cases h : lin V m ≤ 0
  · have hu : ∀ k, N k → ∃ x ∈ D, CG.sign V x = 1 ∧ cube a b c x = k := by
      intro k hk
      obtain ⟨x,hx,hnx,e⟩ := hn k hk
      exact ⟨x,hx,by simp [CG.sign,hnx],e⟩
    obtain ⟨n,hn',hval⟩ := CG.direction a b c V 1 hu hr hbase (fun _ => Or.inr) hN
    have hl : 0 < lin V n := by rcases hval with hv | hv <;> rw [hv] <;> norm_num
    exact CG.finish a b c V m n hpos hm hn' hl.ne' (div_nonneg (neg_nonneg.mpr h) hl.le)
  · have hu : ∀ k, P k → ∃ x ∈ D, CG.sign V x = -1 ∧ cube a b c x = k := by
      intro k hk
      obtain ⟨x,hx,hpx,e⟩ := hp k hk
      exact ⟨x,hx,by simp [CG.sign,hpx],e⟩
    obtain ⟨n,hn',hval⟩ := CG.direction a b c V (-1) hu hr hbase (fun _ => Or.inl) hP
    have hl : lin V n < 0 := by rcases hval with hv | hv <;> rw [hv] <;> norm_num
    exact CG.finish a b c V m n hpos hm hn' hl.ne
      (div_nonneg_of_nonpos (neg_nonpos.mpr (le_of_not_ge h)) hl.le)

end F

/- ReadyFive -/

namespace F
open Finset

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem ready (t : ℕ) (ht : t < 1167) : shapeOK (tri t).1 (tri t).2.1 (tri t).2.2 := by
  have h : ∀ u ∈ range 1167, shapeOK (tri u).1 (tri u).2.1 (tri u).2.2 := by decide +kernel
  exact h t (mem_range.mpr ht)

end F

/- BlockedFive -/

namespace F
open Finset

namespace G5
theorem rowNe {a b : ℕ} (h : code a ≠ code b) : r a ≠ r b := by
  intro he
  apply h
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 171
  · have hd : x ∈ D := mem_range.mpr hx
    have hh : x ∈ r a ↔ x ∈ r b := by rw [he]
    simpa [r, hd] using hh
  · unfold code
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hx]

theorem bit_part (i x : ℕ) (u : Bool) (hx : x ∈ D) :
    (abPart i u).testBit x = true ↔ decide (x ∈ r i) = u := by
  have hx' : x < 171 := mem_range.mp hx
  have hf : full.testBit x = true := by
    unfold full
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true hx']
  cases u <;> simp [abPart, Nat.testBit_xor, hf, r, hx]

theorem bits_cube (x y z : Bool) (s : ℕ) (hs : s < 8) :
    ((x = s.testBit 0 ∧ y = s.testBit 1) ∧ z = s.testBit 2) ↔
    ((if x then 1 else 0) + (if y then 2 else 0) + (if z then 4 else 0) = s) := by
  interval_cases s <;> cases x <;> cases y <;> cases z <;> decide

theorem face_bit (i j k x s : ℕ) (hx : x ∈ D) (hs : s < 8) :
    (abFace i j k s).testBit x = true ↔ cube (r i) (r j) (r k) x = s := by
  have hx' : x < 171 := mem_range.mp hx
  simp only [abFace, full, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hx',
    Bool.true_and, Bool.and_eq_true, bit_part _ _ _ hx]
  simpa only [cube, decide_eq_true_eq] using
    bits_cube (decide (x ∈ r i)) (decide (x ∈ r j)) (decide (x ∈ r k)) s hs

def seen (i j k : ℕ) (T : ℕ → Prop) (s : ℕ) : Prop :=
  ∃ x ∈ D, T x ∧ cube (r i) (r j) (r k) x = s

theorem face (i j k : ℕ) (V : Finset ℕ) (s : ℕ) (hs : s < 8) :
    abFace i j k s ≠ 0 ↔
      seen i j k (fun x => x ∈ V) s ∨ seen i j k (fun x => x ∉ V) s := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero h
    have hd : x ∈ D := by
      simp only [abFace, full, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
        Bool.and_eq_true, decide_eq_true_eq] at hx
      exact mem_range.mpr hx.1.1.1
    have hc := (face_bit i j k x s hd hs).mp hx
    by_cases hV : x ∈ V
    · exact Or.inl ⟨x,hd,hV,hc⟩
    · exact Or.inr ⟨x,hd,hV,hc⟩
  · intro h e
    rcases h with ⟨x,hx,_,hc⟩ | ⟨x,hx,_,hc⟩ <;>
      have ht := (face_bit i j k x s hx hs).mpr hc <;> simp [e] at ht

theorem shape (i j k : ℕ) (V : Finset ℕ) (h : shapeOK i j k) :
    cubeShape (fun s => seen i j k (fun x => x ∈ V) s ∨ seen i j k (fun x => x ∉ V) s) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hs⟩ := h
  change cubeShape (fun s => abFace i j k s ≠ 0) at hs
  let p := face i j k V
  simp only [cubeShape, cubeClosed, p 0 (by decide), p 1 (by decide), p 2 (by decide),
    p 3 (by decide), p 4 (by decide), p 5 (by decide), p 6 (by decide), p 7 (by decide)] at hs
  exact hs

theorem pattern (i j k : ℕ) (T : ℕ → Prop)
    (hi0 : ∃ x ∈ D, T x ∧ x ∉ r i)
    (hi1 : ∃ x ∈ D, T x ∧ x ∈ r i)
    (hj0 : ∃ x ∈ D, T x ∧ x ∉ r j)
    (hj1 : ∃ x ∈ D, T x ∧ x ∈ r j)
    (hk0 : ∃ x ∈ D, T x ∧ x ∉ r k)
    (hk1 : ∃ x ∈ D, T x ∧ x ∈ r k) :
    cubePattern (seen i j k T) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨x,hx,hT,h⟩ := hi0
    by_cases u : x ∈ r j <;> by_cases v : x ∈ r k
    · exact Or.inr (Or.inr (Or.inr ⟨x,hx,hT,by simp [cube,h,u,v]⟩))
    · exact Or.inr (Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩))
    · exact Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩
  · obtain ⟨x,hx,hT,h⟩ := hi1
    by_cases u : x ∈ r j <;> by_cases v : x ∈ r k
    · exact Or.inr (Or.inr (Or.inr ⟨x,hx,hT,by simp [cube,h,u,v]⟩))
    · exact Or.inr (Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩))
    · exact Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩
  · obtain ⟨x,hx,hT,h⟩ := hj0
    by_cases u : x ∈ r i <;> by_cases v : x ∈ r k
    · exact Or.inr (Or.inr (Or.inr ⟨x,hx,hT,by simp [cube,h,u,v]⟩))
    · exact Or.inr (Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩))
    · exact Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩
  · obtain ⟨x,hx,hT,h⟩ := hj1
    by_cases u : x ∈ r i <;> by_cases v : x ∈ r k
    · exact Or.inr (Or.inr (Or.inr ⟨x,hx,hT,by simp [cube,h,u,v]⟩))
    · exact Or.inr (Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩))
    · exact Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩
  · obtain ⟨x,hx,hT,h⟩ := hk0
    by_cases u : x ∈ r i <;> by_cases v : x ∈ r j
    · exact Or.inr (Or.inr (Or.inr ⟨x,hx,hT,by simp [cube,h,u,v]⟩))
    · exact Or.inr (Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩))
    · exact Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩
  · obtain ⟨x,hx,hT,h⟩ := hk1
    by_cases u : x ∈ r i <;> by_cases v : x ∈ r j
    · exact Or.inr (Or.inr (Or.inr ⟨x,hx,hT,by simp [cube,h,u,v]⟩))
    · exact Or.inr (Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩))
    · exact Or.inl ⟨x,hx,hT,by simp [cube,h,u,v]⟩

end G5

theorem blocked (i j k : ℕ) (h : shapeOK i j k) (V : Finset ℕ) (hv : ¬ risk V) :
    ¬ (abMix V i ∧ abMix V j ∧ abMix V k) := by
  rintro ⟨hi,hj,hk⟩
  have hs := G5.shape i j k V h
  obtain ⟨ii,il,ji,jl,ki,kl,ij,ik,jk,_⟩ := h
  let P := G5.seen i j k (fun x => x ∈ V)
  let N := G5.seen i j k (fun x => x ∉ V)
  have hp : cubePattern P := G5.pattern i j k _ hi.2.1 hi.1.1 hj.2.1 hj.1.1 hk.2.1 hk.1.1
  have hn : cubePattern N := G5.pattern i j k _ hi.2.2 hi.1.2 hj.2.2 hj.1.2 hk.2.2 hk.1.2
  obtain ⟨m,hm,eV,ei,ej,ek⟩ := geom_balance (r i) (r j) (r k) V P N
    (fun _ hp => hp) (fun _ hn => hn) hs hp hn
  apply hv
  refine ⟨{r i,r j,r k}, mem_powersetCard.mpr ⟨?_, ?_⟩, m,hm,eV,?_⟩
  · intro U hU
    simp only [mem_insert, mem_singleton] at hU
    rcases hU with rfl | rfl | rfl
    · exact mem_image_of_mem r (mem_sdiff.mpr ⟨ii,il⟩)
    · exact mem_image_of_mem r (mem_sdiff.mpr ⟨ji,jl⟩)
    · exact mem_image_of_mem r (mem_sdiff.mpr ⟨ki,kl⟩)
  · simp [G5.rowNe ij, G5.rowNe ik, G5.rowNe jk]
  · intro U hU
    simp only [mem_insert, mem_singleton] at hU
    rcases hU with rfl | rfl | rfl
    · exact ei
    · exact ej
    · exact ek

end F

/- RoofFive -/

namespace F
open Finset
namespace Shield

def adj (a b : ℕ) : Bool :=
  let x := code a
  let y := code b
  let c := x &&& y
  c != x && c != y && (c != 0 || ((x ||| y) &&& full) == full)
def tri (u : ℕ) : Bool :=
  let ns := (List.range 175).filter u.testBit
  ns.any fun a =>
    let ss := ns.filter (adj a)
    ss.any fun b => ss.any fun c => adj b c

def cut (a v : ℕ) : Bool :=
  let c := a &&& v
  c != a && c != 0 && c != v && (a ||| v) != full
def covered (v u : ℕ) : Bool :=
  (List.range 175).all fun i => u.testBit i || decide (i ∈ L) || !cut (code i) v

section
variable {a b v i j : ℕ} {m : ℕ → ℝ}

theorem rev {S : Finset ℕ} (h : lin S m = 0) : lin (D \ S) m = 0 := by
  rw [← neg_zero, ← h]
  unfold lin
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun x hx => by by_cases e : x ∈ S <;> simp [e,hx]

set_option maxRecDepth 4096 in
theorem rigid {S T : Finset ℕ} (pos : ∀ x ∈ D, 0 < m x)
    (hs : lin S m = 0) (ht : lin T m = 0) (hd : T ⊆ D) (h : S ⊆ T) : S = T := by
  apply Subset.antisymm h
  intro x hx
  by_contra hn
  have lt : lin T m < lin S m := by
    unfold lin
    refine sum_lt_sum ?_ ?_
    · intro y hy
      by_cases e : y ∈ S
      · simp [e,h e]
      by_cases f : y ∈ T
      · rw [ite_eq_left f,ite_eq_right e]
        linarith [pos y hy]
      simp [e,f]
    · refine ⟨x,hd hx,?_⟩
      rw [ite_eq_left hx,ite_eq_right hn]
      linarith [pos x (hd hx)]
  exact (ne_of_lt lt) (ht.trans hs.symm)

theorem inc (h : a &&& b = a) : paint a ⊆ paint b := by
  intro x hx
  obtain ⟨hd,hx⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hd,?_⟩
  have t := congrArg (fun n : ℕ => n.testBit x) h
  simpa [Nat.testBit_and,hx] using t

theorem dis (h : a &&& b = 0) : paint a ⊆ D \ paint b := by
  intro x hx
  obtain ⟨hd,hx⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨hd,fun y => ?_⟩
  have t := congrArg (fun n : ℕ => n.testBit x) h
  simp [Nat.testBit_and,hx,(mem_filter.mp y).2] at t

theorem top (h : a ||| b = full) : D \ paint b ⊆ paint a := by
  intro x hx
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hx
  have t := congrArg (fun n : ℕ => n.testBit x) h
  have g : b.testBit x = false := Bool.eq_false_iff.mpr fun e => hn (mem_filter.mpr ⟨hd,e⟩)
  change (a ||| b).testBit x = full.testBit x at t
  rw [Nat.testBit_or,full,Nat.testBit_two_pow_sub_one,decide_eq_true (show x < 171 from mem_range.mp hd),g,Bool.or_false] at t
  exact mem_filter.mpr ⟨hd,t⟩

theorem adj_ok (pos : ∀ x ∈ D, 0 < m x) (ha : lin (r i) m = 0)
    (hb : lin (r j) m = 0) (ne : r i ≠ r j) : adj i j = true := by
  simp only [adj,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  refine ⟨⟨fun h => ne (rigid pos ha hb (filter_subset _ _) (inc h)),
    fun h => ne (rigid pos hb ha (filter_subset _ _) (inc (by rwa [Nat.and_comm]))).symm⟩,?_⟩
  by_cases h : code i &&& code j = 0
  · right
    have e := rigid pos ha (rev hb) sdiff_subset (dis h)
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_and,Nat.testBit_or,full,Nat.testBit_two_pow_sub_one]
    by_cases hd : x < 171
    · have g : x ∈ r i ↔ x ∈ D \ r j := by rw [e]
      simp [r,show x ∈ D from mem_range.mpr hd] at g
      cases u : (code i).testBit x <;> cases w : (code j).testBit x <;>
        simp [u,w,hd] at g ⊢
    simp [hd]
  exact Or.inl h

theorem diff_pos {S T : Finset ℕ} (pos : ∀ x ∈ D, 0 < m x)
    (hs : lin S m = 0) (ht : lin T m = 0) (sd : S ⊆ D) (td : T ⊆ D) (hne : S ≠ T) :
    ∃ x ∈ D, x ∈ S ∧ x ∉ T := by
  by_contra h
  apply hne
  apply rigid pos hs ht td
  exact fun x hx => Classical.byContradiction fun hxt => h ⟨x,sd hx,hx,hxt⟩

theorem balanced_mix {V : Finset ℕ} (pos : ∀ x ∈ D, 0 < m x)
    (hv : lin V m = 0) (hi : lin (r i) m = 0) (hd : V ⊆ D)
    (ne : V ≠ r i) (co : D \ V ≠ r i) : abMix V i := by
  have hr : r i ⊆ D := filter_subset _ _
  refine ⟨⟨?_,?_⟩,diff_pos pos hv hi hd hr ne,?_⟩
  · obtain ⟨x,hx,hxi,hxv⟩ := diff_pos pos hi (rev hv) hr sdiff_subset co.symm
    exact ⟨x,hx,Classical.byContradiction fun h => hxv (mem_sdiff.mpr ⟨hx,h⟩),hxi⟩
  · obtain ⟨x,hx,hxi,hxv⟩ := diff_pos pos hi hv hr hd ne.symm
    exact ⟨x,hx,hxv,hxi⟩
  · obtain ⟨x,hx,hxv,hxi⟩ := diff_pos pos (rev hv) hi sdiff_subset hr co
    exact ⟨x,hx,(mem_sdiff.mp hxv).2,hxi⟩

theorem mix_cut (h : abMix (paint v) i) : cut (code i) v = true := by
  obtain ⟨⟨⟨x,_,xv,xi⟩,⟨y,_,yv,yi⟩⟩,⟨z,_,zv,zi⟩,⟨w,hw,wv,wi⟩⟩ := h
  simp only [cut,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨fun e => yv (inc e yi),fun e => (mem_sdiff.mp (dis e xi)).2 xv⟩,
    fun e => zi (inc (by rwa [Nat.and_comm]) zv)⟩,fun e => wi (top e (mem_sdiff.mpr ⟨hw,wv⟩))⟩

end
end Shield

theorem roof_clear (V : Finset ℕ) (u : ℕ) (hV : V ⊆ D) (hne : V ∉ B)
    (hco : D \ V ∉ B) (ht : Shield.tri u = false)
    (hu : ∀ i ∈ I \ L, abMix V i → u.testBit i = true) : ¬ risk V := by
  rintro ⟨S,hS,m,pos,hv,hz⟩
  obtain ⟨hs,sz⟩ := mem_powersetCard.mp hS
  obtain ⟨X,Y,W,hxy,hxw,hyw,rfl⟩ := card_eq_three.mp sz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (hs (show X ∈ ({X,Y,W} : Finset (Finset ℕ)) by simp))
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (hs (show Y ∈ ({r a,Y,W} : Finset (Finset ℕ)) by simp))
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (hs (show W ∈ ({r a,r b,W} : Finset (Finset ℕ)) by simp))
  have za : lin (r a) m = 0 := hz _ (by simp)
  have zb : lin (r b) m = 0 := hz _ (by simp)
  have zc : lin (r c) m = 0 := hz _ (by simp)
  have hn {i : ℕ} (hi : i ∈ I \ L) (zi : lin (r i) m = 0) :
      i ∈ (List.range 175).filter u.testBit := by
    have y : r i ∈ B := mem_image_of_mem r hi
    have ne : V ≠ r i := fun e => hne (e.symm ▸ y)
    have co : D \ V ≠ r i := fun e => hco (e.symm ▸ y)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hi).1),
      hu i hi (Shield.balanced_mix pos hv zi hV ne co)⟩
  suffices he : Shield.tri u = true by simp [he] at ht
  exact List.any_eq_true.mpr ⟨a,hn ha za,List.any_eq_true.mpr ⟨b,
    List.mem_filter.mpr ⟨hn hb zb,Shield.adj_ok pos za zb hxy⟩,List.any_eq_true.mpr ⟨c,
    List.mem_filter.mpr ⟨hn hc zc,Shield.adj_ok pos za zc hxw⟩,Shield.adj_ok pos zb zc hyw⟩⟩⟩

end F
