import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Fold
import Mathlib.Tactic.Tauto
import Mathlib.Combinatorics.Colex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-
KU01, proposed by @Amaori on the Goldbach TriangleLogSaving desk.
The frozen JR11 table and JD05 changes are from the problem statement.
Credit to @alkaid910 (JR06), @cyrofan (JR11), @fyyyaug (JG07, JD05,
JD07, KC04), @carl-joseph-lee (KB03), and @xc01 (KC06) for the preceding
work identified by the desk. See https://github.com/CGandGameEngineLearner/goldbach-proofs.

Our proof decodes each parity pattern using a left inverse on 169 columns.
We pack a consistency test into the high bits. Two free bits leave four
possibilities per pattern. Both sets and their symmetric difference must
have weight 80. The finite checks below verify the decoder, the complete
two-row search, and explicit witnesses directly in the kernel.
-/

namespace KuX

def D := Finset.range 171
def tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649
def row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
def b := fun i : ℕ =>
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  row i
def I := Finset.range 175

private def exc : Finset ℕ := {28, 29, 30, 31, 33, 35, 52, 75, 78}

private def raw (x : ℕ) : Finset ℕ :=
  (((Finset.range 6).image fun j => (tape / 2^(8*(6*x+j))) % 256).erase 0).image
    (fun t => t - 1)

def col (x : ℕ) : Finset ℕ :=
  ((raw x).filter (fun i => i < 175 ∧ i ∉ exc)) ∪
    exc.filter (fun i => x ∈ b i)

private theorem raw_spec (i x : ℕ) (hx : x ∈ D) : i ∈ raw x ↔ x ∈ row i := by
  simp only [raw, Finset.mem_image, Finset.mem_erase, row, Finset.mem_filter, hx, true_and]
  constructor
  · rintro ⟨v, ⟨hn, j, hj, he⟩, hv⟩
    exact ⟨j, hj, by omega⟩
  · rintro ⟨j, hj, he⟩
    exact ⟨i + 1, ⟨by omega, j, hj, he⟩, by omega⟩

theorem col_subset (x : ℕ) (_hx : x ∈ D) : col x ⊆ I := by
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.1
  · exact (show exc ⊆ I by decide +kernel) (Finset.mem_filter.mp hi).1

theorem mem_col (x : ℕ) (hx : x ∈ D) (i : ℕ) (hi : i ∈ I) :
    x ∈ b i ↔ i ∈ col x := by
  by_cases h : i ∈ exc
  · simp [col, h]
  · have hr : b i = row i := by
      simp only [exc, Finset.mem_insert, Finset.mem_singleton, not_or] at h
      unfold b
      split_ifs <;> first | rfl | tauto
    simp [col, h, Finset.mem_range.mp hi, raw_spec i x hx, hr]

end KuX


namespace KuX
open Finset

/- The six high check bits and the low particular solution are computed
   together. The last two points were left free in column elimination. -/
def leftMask : ℕ := 1425973521584896703229759946624626423776701257433839
def rightMask : ℕ := 1947006162945369443858205634890126033527866820221024
def decoder : List ℕ := [
  2993155353253689176481146537402947624255349848014848,
  5986310706507378352962293074805895248510699696029696,
  11972621413014756705924586149611790497021399392059392,
  23945242826029513411849172299223580994042798784118784,
  47890485652059026823698344598447161988085597568237568,
  39146321793560365608120550346877699590498528085495942,
  191561942608236107294793378393788647952342390272950272,
  251856469954984969193392235245135785376018207585878936,
  18267593409633652705024694756478777194870942621767403,
  269612014649527049850716278249466636401094825374135187,
  254690284627211842648226406369414471954684967706265878,
  192028634159667134825150864560782408650679301089461135,
  266724244122867969955968284887806437621233596468320542,
  74874284662750980789895202542355511858191114854023857,
  200804478968517916428157744128847167334478567980405090,
  200593486483570493197827511421464344952321157819547906,
  679701107561041650116483840065800745467915686400096,
  27434852112888732197111100387051438887370402669285390,
  93041489846151251672933688908291297527917786672203802,
  260567670223412034064403050228916139937070124027167738,
  27069214423234042567679256838691754055165231388758094,
  92866018088351728221457062228880316940764690573426714,
  60065617849188354544237977566637716214214690657026167,
  239912356457034045455038432089986206298289103145798000,
  3510802401452223808423936137779362416886859618076769,
  30092501486782411374501083548148502390721601466357836,
  237084795683086837037136734587582745432201117687894282,
  275913240530444194575669384906358566647145596196575608,
  39529330818936500481568257846322952180892849523131111,
  216229441291397816630919152231707222400064432131610892,
  281903387550566432785470249308791482391800596788154652,
  21092396060862433774225006948145632469657954309655173,
  57301928633987011141166299014245483297175848179468290,
  272700414549516741764309693906255157124451310271285746,
  9461309584954572627906943726523951251971797541985165,
  261147063273829005320440208541195829294090612743149845,
  284781105731943779394341239495879517786632277093322645,
  260506859451743113998434249911641528727102900259533723,
  63562320543157621892304221044565011010088077769628409,
  18435941644519870329489390994239923902288988536262756,
  209852732380552169322795258764848705760013754092508139,
  227578564182364161192984833527800805449187881749666759,
  221615718515303934451976979128019765542458697597916067,
  93149640766958245660914389586525330545393248944330874,
  266641576763618456363699124796842176815893614155536670,
  239474640627669422291067371786139564527781321144075167,
  36303796986856042120423812393803563614320411312652935,
  252148690063868109928540594566758058941664105341125624,
  191595751664237269080480320248455047193876317489070400,
  209972581927612693008272166085669841858561040074148196,
  230614924912944658892640932375079555035418297817193350,
  27260659293111157102648527519870657179504498251667566,
  263537976697260423986316602543010647105160720355248415,
  78438987427264298516207319176512313015801002616770652,
  8986054748074038082296232024643701780358179796572226,
  45518480311278425759742958908850404585281970683598858,
  281586805562662472151117826873683991873316463279670261,
  194875365337184715186344853967760000551864036825324429,
  263967942626064111446170598230604093795806303971252600,
  21270694871527865131244235512735431020116549090148362,
  84075809392042348722612731667084757405912751363869415,
  87430046656313902174976655922709472351451506245177977,
  236469793279439119645145730765499440155365904069167845,
  215626586294621855853433203985012611381077220303049696,
  9213499522875259820486186804160184015494854217647853,
  83905117780909567009858490751862685327091762550089848,
  207201521949577754529852125174146001603300062183080841,
  218885907828198836162946673460036849134790981713267585,
  93422120300458292303972182082185937800569848416764026,
  285042068338646704327976562152493262555212192271569845,
  45625261408661790357409226345593427832635795547619338,
  210218289747637606113033011834918180407359993416340395,
  27141741085906958439963047866254697669345719388035086,
  47899540564802900882959312675418007627543098662846480,
  48306287854210415987368935167746607513964086812021503,
  278403642427251629118960876678758242287319217894661110,
  191760901608539983499519137579874627305354385206804768,
  45129709926085320099599541655646696083740292547692554,
  12139415343176010634942615659718797025089116655583239,
  9009429717381898579837707127818442118489097448478818,
  281654027712130714357641537916625599095391257964319732,
  27567780163459708944739925684267958822722440437176398,
  27200970725623873281481006939937409335397744236581505,
  93460579171837493768018648203639155243971213018077941,
  54589385554903178871264919859860449950640190743382685,
  242978312877324838851549159530007958926138855600249106,
  69517786959337114592571941456440187817898395720816754,
  71856920254663771543296726844522880518760486382098544,
  57019116228307134149321006589432330158966427379109986,
  224494050708455550488044811879900043185747304936112610,
  62866497653435151815934016978712304135992498605542393,
  245791705895845240507533162750123227484828514076138396,
  228143334374887164678006395190984487522151929894215016,
  276109931303727209948196855448689474979805762409278455,
  93094788861333607002879752524349735513496038965018746,
  266714199542499472602985615637408573444318955700439953,
  257633600769795554770454122421266145207403211290921236,
  75232453955610895343903292471066741986074332990820414,
  275987320266633941542750729987025986592708461842485528,
  75246969445524106150455881288714543090320610449162897,
  92925395912502243069920834722136512333670595374617237,
  45456450788581109528639037035882672342324604285491941,
  45135555394629035719360395620302205486023359380672618,
  3612207085849271181950056235696932966770013114485390,
  27055334086771873275005415210974433310898223371799201,
  78250350675450145212876318597577675514895983419654172,
  72280300512738004582515712606732309623904281318410271,
  209978329383003375500471707005795044383268383430548459,
  198266139037005057744433235557897406489238105885316076,
  254636704228238176483366074342584371531455392222890969,
  239481114934063716060581724101964509724367271601200127,
  284824746683231861536064072621508521875397064103117082,
  90276241233256959427237406051907137991610889162003189,
  233617661728411299172166906924744072504060936951251943,
  215963265291801841446569618927402391046560827595374952,
  231063512150751016342364738641981148623714889505984774,
  57074121031648278285897635182878811092687572408750733,
  81288919945066482928641788097745378555111919858553469,
  237092392974151806617240324003076516366018711233319557,
  273051623376961982124732637784613025804954856723055602,
  218520275659273655863218335174593425480069260999739361,
  63487106023953425058352659351584966401000565036114038,
  26991800541702163374246357273137892185733322041053294,
  78114161520133352535081999207630380886085867735499411,
  30466567134159159636666060256236746814931351736227948,
  218853490868473431597227456832548780899559040283333537,
  257936968738483580931409781883578147670301501472132091,
  266486109897354263207041011767351632155851964289992990,
  63327704121170547086625919593720464717048027331775129,
  93121054060168081713802534936318514897844087510866677,
  63318295555984450812549264583268063604315143102354073,
  224885094828890201462382894383717000666617235764693357,
  192004234317933836894519949745328470665918693920822191,
  276098314883203370500816378476754364954028296773124472,
  71962332493084588039212420857704523286577317693102207,
  93254131012801811028776758521544531167841365388952309,
  69047927431042751054765942118241528249655449780295797,
  9263191937478091098667280684699376833433106408015906,
  221976625673254381190720941931823006989957904973957484,
  75337684806708365592064863484132596587501150702688913,
  224821351184411450243976291338620268306029439326620547,
  21659636978045158987403163848886694034596382987259910,
  203813087189530005059527482698635302918771569192147855,
  225054639465333699470618922704590718931577739258173698,
  228093832164715814037605089661836407567172573747239192,
  51398824640726058027444399112059359001914236744516209,
  92853770938688371768320201281560051689986465105265557,
  33563662380409932759605938865715535878706724527424130,
  15344498788380915964370178599315008658208129565089513,
  57460608637346940346010963778116855645677039629908637,
  74959829886427178693507924679628783196727751120556785,
  219035615773344892890187155428331586621711589845391726,
  248616957753818385898689293824690993666896364152885522,
  276072637163988866971248097369926761354686101413693784,
  45528988752986978270758094910585649684066914814722693,
  219239312692628303922390785476442423088524850130602254,
  222094915519457308209046571152942978110245690348493164,
  48282172891122605031303714029285473635833922641793791,
  236570352022731207215266481237915542955984109210770309,
  69030651576143243344343749571955930193752597330724885,
  9057747905809319377424691607166365703655096641929250,
  78512066349094002655104111084752056686237900323506931,
  41984845963761916030640141145157580055559693930939012,
  77835928106849132282244866693179815357075003651658387,
  86951596519859795911780686839752426739912691785422873,
  84468507730152397447498198765306843838692814409505495,
  275564775344156629039141822420101820931921199983231352,
  36648722166864963111347057419509139416688706462440167,
  53955082749729834387379102701173564981579130373687965,
  251916301710028335091181779378774568468733878961986459,
  24334093644487173189493182638485364573267400276068360,
  60555406800905603865896617100049379775319789146217111,
  275957364156353249012982433757844590871503193079815047,
  54523789186829043821558215091408380988663385007671827,
  18042527554308633213284337662634484608975319382905803]
def dec (i : ℕ) : ℕ := decoder.getD i 0
def opts (w : ℕ → ℕ) (z : ℕ) : List ℕ :=
  if z < 2^171 then
    [z, z ^^^ leftMask, z ^^^ rightMask, z ^^^ leftMask ^^^ rightMask].filter
      (fun a => w a == 80)
  else []

def pool (w : ℕ → ℕ) (i j : ℕ) : List ℕ :=
  opts w 0 ++ opts w (dec i) ++ opts w (dec j) ++ opts w (dec i ^^^ dec j)

def check (w : ℕ → ℕ) (i j : ℕ) : Bool :=
  (i == 101 && j == 154) || (i == 106 && j == 134) ||
  let xs := pool w i j
  xs.all fun a => xs.all fun b => !(w (a ^^^ b) == 80)

theorem inside {w : ℕ → ℕ} {x z : ℕ} (hx : x < 2^171) (hw : w x = 80)
    (a b : Prop) [Decidable a] [Decidable b]
    (hz : z = x ^^^ (if a then leftMask else 0) ^^^ (if b then rightMask else 0)) :
    x ∈ opts w z := by
  have hu : leftMask < 2^171 := by decide +kernel
  have hv : rightMask < 2^171 := by decide +kernel
  have lt : z < 2^171 := by
    rw [hz]
    refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx ?_) ?_ <;> split <;> first | assumption | exact Nat.two_pow_pos _
  unfold opts
  rw [ite_eq_left lt, List.mem_filter]
  refine ⟨?_, by simp [hw]⟩
  have cn (m n : ℕ) : m ^^^ n ^^^ n = m := by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  by_cases ha : a <;> by_cases hb : b
  · simp only [hz,ite_eq_left ha,ite_eq_left hb,List.mem_cons,List.not_mem_nil,or_false]
    right;right;right
    rw [Nat.xor_right_comm (x ^^^ leftMask) rightMask leftMask, cn,cn]
  · simp [hz,ha,hb,cn]
  · simp [hz,ha,hb,cn]
  · simp [hz,ha,hb]

theorem checked_pair {w : ℕ → ℕ} {i j a b : ℕ}
    (verified : check w i j = true)
    (ha : a ∈ pool w i j) (hb : b ∈ pool w i j) (hab : w (a ^^^ b) = 80) :
    i = 101 ∧ j = 154 ∨ i = 106 ∧ j = 134 := by
  unfold check at verified
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at verified
  rcases verified with ok|im
  · exact ok
  have h := List.all_eq_true.mp (List.all_eq_true.mp im a ha) b hb
  simp [hab] at h

theorem sum_bound {A : Finset ℕ} {m : ℕ} (ha : A ⊆ range m) :
    (∑ i ∈ A, 2^i : ℕ) < 2^m := by
  refine lt_of_le_of_lt (sum_le_sum_of_subset ha) ?_
  suffices h : ∀ n : ℕ, (∑ i ∈ range n, 2^i : ℕ) + 1 = 2^n by
    rw [← h m]; exact Nat.lt_succ_self _
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ];omega

theorem small_cover {L : Finset ℕ} (h : L ⊆ range 175) (hc : L.card ≤ 2) :
    ∃ i ∈ range 175, ∃ j ∈ range 175, i ≤ j ∧ L ⊆ {i,j} ∧ (i < j → L = {i,j}) := by
  by_cases h2 : L.card = 2
  · obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp h2
    have ha := h (show a ∈ ({a,b} : Finset ℕ) by simp)
    have hb := h (show b ∈ ({a,b} : Finset ℕ) by simp)
    rcases le_total a b with hle|hle
    · exact ⟨a,ha,b,hb,hle,Subset.rfl,fun _ => rfl⟩
    · exact ⟨b,hb,a,ha,hle,by rw [pair_comm],fun _ => pair_comm _ _⟩
  by_cases h1 : L.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h1
    have ha := h (mem_singleton_self a)
    exact ⟨a,ha,a,ha,le_rfl,by simp,by simp⟩
  have e := card_eq_zero.mp (show L.card = 0 by omega)
  exact ⟨0,by simp,0,by simp,le_rfl,by simp [e],by simp⟩

end KuX

namespace KuX

def mix (f : ℕ → ℕ) (s : Finset ℕ) : ℕ := s.fold (· ^^^ ·) 0 f

theorem mix_empty (f : ℕ → ℕ) : mix f ∅ = 0 := rfl

theorem mix_insert (f : ℕ → ℕ) {i : ℕ} {s : Finset ℕ} (h : i ∉ s) :
    mix f (insert i s) = f i ^^^ mix f s :=
  Finset.fold_insert h

theorem mix_singleton (f : ℕ → ℕ) (i : ℕ) : mix f {i} = f i := by
  simp [mix]

theorem mix_pair (f : ℕ → ℕ) {i j : ℕ} (h : i ≠ j) : mix f {i,j} = f i ^^^ f j := by
  rw [mix_insert f (by simpa using h : i ∉ ({j} : Finset ℕ)), mix_singleton]

theorem testBit_sum (A : Finset ℕ) (i : ℕ) :
    (∑ x ∈ A, 2^x : ℕ).testBit i = decide (i ∈ A) := by
  have e := Finset.toFinset_bitIndices_sum_two_pow A
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← Nat.mem_bitIndices, ← List.mem_toFinset, e]

theorem sum_xor (A B : Finset ℕ) :
    (∑ x ∈ A, 2^x : ℕ) ^^^ (∑ x ∈ B, 2^x : ℕ) =
    (∑ x ∈ (A \ B) ∪ (B \ A), 2^x : ℕ) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_sum, testBit_sum, testBit_sum]
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha,hb]

theorem mix_pow (A : Finset ℕ) :
    mix (fun i => 2^i) A = (∑ x ∈ A, 2^x : ℕ) := by
  induction A using Finset.induction_on with
  | empty => simp [mix_empty]
  | @insert i A h ih =>
    rw [mix_insert _ h, ih]
    have e : ({i} \ A) ∪ (A \ {i}) = insert i A := by
      ext j
      by_cases hj : j = i
      · subst j; simp [h]
      · simp [hj]
    simpa only [Finset.sum_singleton,e] using sum_xor {i} A

theorem mix_congr (A : Finset ℕ) {f g : ℕ → ℕ} (h : ∀ i ∈ A, f i = g i) :
    mix f A = mix g A := Finset.fold_congr h

theorem mix_xor (f g : ℕ → ℕ) (A : Finset ℕ) :
    mix (fun i => f i ^^^ g i) A = mix f A ^^^ mix g A := by
  have h := Finset.fold_op_distrib (op := (fun x y : ℕ => x ^^^ y)) (s := A) (f := f) (g := g)
    (b₁ := 0) (b₂ := 0)
  simpa only [Nat.zero_xor, mix] using h

theorem mix_filter (f : ℕ → ℕ) (A : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    mix f (A.filter p) = mix (fun i => if p i then f i else 0) A := by
  induction A using Finset.induction_on with
  | empty => simp [mix_empty]
  | @insert i A hi ih =>
    have hf : i ∉ A.filter p := by simp [hi]
    rw [Finset.filter_insert, mix_insert _ hi]
    by_cases h : p i <;> simp [h, mix_insert _ hf, ih]

theorem mix_const (c : ℕ) (A : Finset ℕ) :
    mix (fun _ => c) A = if ¬Even A.card then c else 0 := by
  induction A using Finset.induction_on with
  | empty => simp [mix_empty]
  | @insert i A hi ih =>
    rw [mix_insert _ hi, ih, Finset.card_insert_of_notMem hi]
    by_cases h : Even A.card <;> simp [Nat.even_add_one, ← Nat.not_even_iff_odd, h]

theorem mix_point (A : Finset ℕ) (a u : ℕ) :
    mix (fun x => if x = a then u else 0) A = if a ∈ A then u else 0 := by
  rw [← mix_filter (fun _ => u)]
  by_cases h : a ∈ A
  · have e : A.filter (fun x => x = a) = {a} := by
      ext x; simp; rintro rfl; exact h
    simp [e, mix_singleton, h]
  · have e : A.filter (fun x => x = a) = ∅ := by
      ext x; simp; rintro hx rfl; exact h hx
    simp [e, mix_empty, h]

theorem mix_comm (f : ℕ → ℕ → ℕ) (S A : Finset ℕ) :
    mix (fun i => mix (f i) A) S = mix (fun x => mix (fun i => f i x) S) A := by
  induction A using Finset.induction_on with
  | empty => simp [mix_empty, mix_const]
  | @insert x A hx ih =>
    simp only [mix_insert _ hx]
    rw [mix_xor, ih]

theorem mix_swap (f : ℕ → ℕ) (row col : ℕ → Finset ℕ) (A : Finset ℕ)
    (sub : ∀ x ∈ A, col x ⊆ Finset.range 175)
    (dual : ∀ x ∈ A, ∀ i ∈ Finset.range 175, x ∈ row i ↔ i ∈ col x) :
    mix f ((Finset.range 175).filter fun i => ¬Even ((row i) ∩ A).card) =
      mix (fun x => mix f (col x)) A := by
  let g := fun i x : ℕ => if x ∈ row i then f i else 0
  rw [mix_filter]
  trans mix (fun i => mix (g i) A) (Finset.range 175)
  · apply mix_congr
    intro i _
    have e : A.filter (fun x => x ∈ row i) = row i ∩ A := by
      ext x; simp [and_comm]
    unfold g
    rw [← mix_filter (fun _ => f i), e, mix_const]
  rw [mix_comm]
  apply mix_congr
  intro x hx
  have e : (Finset.range 175).filter (fun i => x ∈ row i) = col x := by
    ext i
    rw [Finset.mem_filter]
    exact ⟨fun h => (dual x hx i h.1).mp h.2,
      fun h => ⟨sub x hx h, (dual x hx i (sub x hx h)).mpr h⟩⟩
  unfold g
  rw [← mix_filter f, e]

theorem mix_linear (f : ℕ → ℕ) (row col : ℕ → Finset ℕ) (A : Finset ℕ) (a b u v : ℕ)
    (sub : ∀ x ∈ A, col x ⊆ Finset.range 175)
    (dual : ∀ x ∈ A, ∀ i ∈ Finset.range 175, x ∈ row i ↔ i ∈ col x)
    (hw : ∀ x ∈ A, mix f (col x) =
      2^x ^^^ (if x = a then u else 0) ^^^ (if x = b then v else 0)) :
    mix f ((Finset.range 175).filter fun i => ¬Even ((row i) ∩ A).card) =
      (∑ x ∈ A, 2^x) ^^^ (if a ∈ A then u else 0) ^^^ (if b ∈ A then v else 0) := by
  rw [mix_swap f row col A sub dual, mix_congr A hw]
  rw [mix_xor, mix_xor, mix_pow, mix_point, mix_point]

end KuX



namespace KuX

/-- The ith hexadecimal digit from the right is the bit count of i, for i < 512. -/
private def weightTable : ℕ :=
  0x98878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

private def lookup9 (v : ℕ) : ℕ :=
  (weightTable >>> (4 * v)) % 16

private def countBlocks (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => countBlocks n j + lookup9 ((n >>> (9*j)) % 512)

/-- Count the set bits at positions 0 through 170. -/
def wt (n : ℕ) : ℕ := countBlocks n 19

private def countSlow (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => countSlow n j + (n.testBit j).toNat

private theorem lookup9_correct (i : Fin 512) : lookup9 i = countSlow i 9 := by
  exact (show ∀ j : Fin 512, lookup9 j = countSlow j 9 by decide +kernel) i

private theorem slow_sum (n k : ℕ) :
    countSlow n k = ∑ i ∈ Finset.range k, (n.testBit i).toNat := by
  induction k with
  | zero => simp [countSlow]
  | succ k ih => rw [countSlow, ih, Finset.sum_range_succ]

private theorem blocks_sum (n k : ℕ) :
    countBlocks n k = ∑ i ∈ Finset.range (9*k), (n.testBit i).toNat := by
  induction k with
  | zero => simp [countBlocks]
  | succ k ih =>
    rw [countBlocks, ih, Nat.mul_succ, Finset.sum_range_add]
    have h := lookup9_correct ⟨(n >>> (9*k)) % 512, Nat.mod_lt _ (by decide)⟩
    rw [slow_sum] at h
    refine congrArg (_ + ·) (h.trans ?_)
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < 9 := Finset.mem_range.mp hi
    change (((n >>> (9*k)) % 2^9).testBit i).toNat = _
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi', Bool.true_and, Nat.testBit_shiftRight]

theorem encode_testBit (A : Finset ℕ) :
    ∀ i : ℕ, (∑ x ∈ A, (2:ℕ)^x).testBit i = decide (i ∈ A) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a A ha ih =>
    have hn : a ∉ A := fun h => (lt_irrefl a) (ha a h)
    have hlt : (∑ x ∈ A, (2:ℕ)^x) < 2^a := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      have ni : i ∉ A := fun h => (not_lt.mpr hi) (ha i h)
      simp [ih, ni]
    intro i
    rw [Finset.sum_insert hn, Nat.add_comm, ← Nat.or_two_pow_eq_add_of_lt hlt,
      Nat.testBit_or, ih, Nat.testBit_two_pow]
    simp [Bool.or_comm, eq_comm]

theorem wt_encode (A : Finset ℕ) (h : A ⊆ Finset.range 171) :
    wt (∑ x ∈ A, 2^x) = A.card := by
  rw [wt, blocks_sum, Finset.card_eq_sum_ite h]
  change (∑ i ∈ Finset.range 171, ((∑ x ∈ A, (2:ℕ)^x).testBit i).toNat) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [encode_testBit]
  by_cases hi : i ∈ A <;> simp [hi]

end KuX


namespace KuX

def err (A : Finset ℕ) := I.filter fun i => ¬Even (b i ∩ A).card

private theorem check_err (A L : Finset ℕ) (hA : A ⊆ D)
    (hc : mix (fun x => mix (fun i => 2^i) (col x)) A = (∑ i ∈ L, 2^i : ℕ)) :
    err A = L := by
  have he : (∑ i ∈ err A, 2^i : ℕ) = (∑ i ∈ L, 2^i : ℕ) :=
    (mix_pow (err A)).symm.trans
      ((mix_swap (fun i => 2^i) b col A
        (fun x hx => col_subset x (hA hx)) (fun x hx => mem_col x (hA hx))).trans hc)
  exact Finset.geomSum_injective (n := 2) (by decide) he

private def sample0 : Finset ℕ :=
  ([0, 1, 2, 3, 7, 9, 12, 16, 18, 19, 29, 33, 35, 36, 37, 38, 39, 40, 41, 43, 45, 48, 50, 51, 53, 60, 61, 63, 64, 65, 68, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 88, 89, 91, 94, 97, 100, 105, 108, 109, 112, 114, 115, 116, 119, 120, 121, 125, 128, 130, 134, 135, 140, 142, 143, 144, 145, 148, 150, 151, 157, 160, 163, 165, 167, 169] : List ℕ).toFinset

private def sample1 : Finset ℕ :=
  ([5, 6, 11, 12, 14, 16, 18, 19, 20, 22, 24, 26, 27, 29, 33, 34, 35, 36, 37, 38, 39, 41, 43, 45, 46, 47, 50, 52, 53, 54, 55, 56, 61, 62, 65, 66, 67, 68, 70, 72, 74, 75, 78, 79, 82, 83, 87, 89, 93, 94, 97, 99, 100, 102, 106, 107, 114, 117, 118, 121, 122, 125, 131, 132, 135, 141, 142, 143, 144, 145, 146, 148, 153, 156, 157, 162, 164, 165, 168, 170] : List ℕ).toFinset

private def sample2 : Finset ℕ :=
  ([0, 1, 2, 3, 7, 9, 11, 12, 14, 18, 22, 25, 29, 31, 33, 34, 35, 36, 37, 38, 40, 43, 48, 50, 51, 52, 54, 55, 60, 64, 65, 66, 67, 68, 69, 71, 73, 76, 77, 80, 81, 84, 85, 88, 89, 91, 97, 99, 100, 105, 107, 108, 109, 112, 115, 116, 117, 118, 119, 120, 121, 122, 125, 128, 130, 131, 134, 135, 137, 141, 142, 144, 146, 150, 151, 153, 156, 160, 168, 169] : List ℕ).toFinset

private theorem check0 : err sample0 = {106,134} := by
  apply check_err <;> decide +kernel

private theorem check1 : err sample1 = ∅ := by
  apply check_err <;> decide +kernel

private theorem check2 : err sample2 = {101,154} := by
  apply check_err <;> decide +kernel

theorem witnesses (L : Finset ℕ) (h : L = {101,154} ∨ L = {106,134}) :
    ∃ A B : Finset ℕ, (A ⊆ D ∧ B ⊆ D ∧ A.card = 80 ∧ B.card = 80 ∧
      (A ∩ B).card = 40) ∧ err A ∪ err B = L := by
  rcases h with rfl | rfl
  · refine ⟨sample2, sample1, ?_, ?_⟩
    · decide +kernel
    · rw [check2, check1, Finset.union_empty]
  · refine ⟨sample0, sample1, ?_, ?_⟩
    · decide +kernel
    · rw [check0, check1, Finset.union_empty]

end KuX


namespace KuX
open Finset

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem columns : ∀ x ∈ D, mix dec (col x) =
    2^x ^^^ (if x = 169 then leftMask else 0) ^^^ (if x = 170 then rightMask else 0) := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem checked_all :
    (List.range 175).all (fun j => (List.range (j+1)).all fun i => check wt i j) = true := by
  decide +kernel

end KuX

namespace KuX
open Finset

lemma pair_options (s : Finset ℕ) (i j : ℕ) (h : s ⊆ {i,j}) :
    mix dec s = 0 ∨ mix dec s = dec i ∨ mix dec s = dec j ∨
    mix dec s = dec i ^^^ dec j := by
  have mem (x : ℕ) (hx : x ∈ s) : x = i ∨ x = j := by simpa using h hx
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s ∧ i ≠ j
    · have e : s = {i,j} := Subset.antisymm h (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj.1⟩)
      exact .inr (.inr (.inr (e.symm ▸ mix_pair dec hj.2)))
    have e : s = {i} := by
      ext x
      rw [mem_singleton]
      constructor
      · intro hx
        rcases mem x hx with e|e
        · exact e
        subst x
        by_contra ne
        exact hj ⟨hx,Ne.symm ne⟩
      · rintro rfl;exact hi
    rw [e,mix_singleton];simp
  by_cases hj : j ∈ s
  · have e : s = {j} := by
      ext x
      rw [mem_singleton]
      exact ⟨fun hx => (mem x hx).resolve_left (fun e => hi (e ▸ hx)),fun e => e.symm ▸ hj⟩
    rw [e,mix_singleton];simp
  have e : s = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (mem x hx).elim (fun e => hi (e ▸ hx)) (fun e => hj (e ▸ hx))
  rw [e,mix_empty];simp

theorem encode_candidate (A : Finset ℕ) (sub : A ⊆ D) (size : A.card = 80)
    (i j : ℕ) (h : err A ⊆ {i,j}) : (∑ x ∈ A, 2^x : ℕ) ∈ pool wt i j := by
  have e := mix_linear dec b col A 169 170 leftMask rightMask
    (fun x hx => col_subset x (sub hx)) (fun x hx => mem_col x (sub hx))
    (fun x hx => columns x (sub hx))
  have hi := inside (w := wt) (sum_bound (m:=171) sub) ((wt_encode A sub).trans size)
    (169 ∈ A) (170 ∈ A) e
  change (∑ x ∈ A, 2^x : ℕ) ∈ opts wt (mix dec (err A)) at hi
  simp only [pool,List.mem_append]
  rcases pair_options _ _ _ h with eq|eq|eq|eq <;> rw [eq] at hi <;> tauto

lemma card_difference {A B : Finset ℕ} (ha : A.card = 80) (hb : B.card = 80)
    (h : (A ∩ B).card = 40) : ((A \ B) ∪ (B \ A)).card = 80 := by
  have d : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 (mem_sdiff.mp v).1
  rw [card_union_of_disjoint d]
  have p := card_sdiff_add_card_inter A B
  have q := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at q
  omega

theorem only_two (A B L : Finset ℕ) (hl : L.card ≤ 2)
    (ha : A ⊆ D) (hb : B ⊆ D) (sa : A.card = 80) (sb : B.card = 80)
    (ab : (A ∩ B).card = 40) (he : err A ∪ err B = L) :
    L = {101,154} ∨ L = {106,134} := by
  have sub : L ⊆ range 175 := by
    rw [← he];exact union_subset (filter_subset _ _) (filter_subset _ _)
  obtain ⟨i,hi,j,hj,le,hsub,hfull⟩ := small_cover sub hl
  rw [← he] at hsub
  have pa := encode_candidate A ha sa i j (Subset.trans subset_union_left hsub)
  have pb := encode_candidate B hb sb i j (Subset.trans subset_union_right hsub)
  have ww : wt ((∑ x ∈ A, 2^x : ℕ) ^^^ (∑ x ∈ B, 2^x : ℕ)) = 80 := by
    rw [sum_xor, wt_encode _ (union_subset (Subset.trans sdiff_subset ha)
      (Subset.trans sdiff_subset hb))]
    exact card_difference sa sb ab
  have c := List.all_eq_true.mp (List.all_eq_true.mp checked_all j
    (List.mem_range.mpr (mem_range.mp hj))) i (List.mem_range.mpr (Nat.lt_succ_of_le le))
  rcases checked_pair c pa pb ww with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (hfull (by decide))
  · exact .inr (hfull (by decide))

def bothBad (A B : Finset ℕ) := I.filter fun i => ¬ (Even (b i ∩ A).card ∧ Even (b i ∩ B).card)
theorem splitBad (A B : Finset ℕ) : bothBad A B = err A ∪ err B := by
  ext i
  simp only [bothBad,err,mem_filter,mem_union]
  tauto

end KuX
open KuX

theorem Conjectures.TriangleLogSaving.Ku01 : (open scoped Classical in
let D := Finset.range 171
let tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let b := fun i : ℕ =>
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  row i
let I := Finset.range 175
let labels := fun A B : Finset ℕ => A ⊆ D ∧ B ⊆ D ∧ A.card = 80 ∧ B.card = 80 ∧ (A ∩ B).card = 40
let enc := fun A B U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let bad := fun A B : Finset ℕ => I.filter fun i => ¬ enc A B (b i)
∀ L : Finset ℕ, L.card ≤ 2 →
 ((∃ A B, labels A B ∧ bad A B = L) ↔ L = {101,154} ∨ L = {106,134})) := by
  intro _ _ _ _ _ _ _ _ L hl
  change (∃ A B, (A ⊆ D ∧ B ⊆ D ∧ A.card = 80 ∧ B.card = 80 ∧ (A ∩ B).card = 40) ∧
    bothBad A B = L) ↔ _
  simp only [splitBad]
  constructor
  · rintro ⟨A,B,⟨ha,hb,sa,sb,ab⟩,he⟩
    exact only_two A B L hl ha hb sa sb ab he
  · exact witnesses L
