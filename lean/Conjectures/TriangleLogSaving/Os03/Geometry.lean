import Mathlib
import Conjectures.TriangleLogSaving.Os03.Core

/- RShape -/

namespace F
open Finset

def triTape : ℕ := 4463972560386934412782227724861743534037895311501928523325194858045071322495914723496529793777589790932151952100061149831379738398571555130811284682661061583602042973054952449340351250473130481760873868672720269068912175596469496807055005263636911356202922617231445896155936787545145000660278877087921514563998377238665265090977320462910880356148977409466815762760374312918265930419862328375079413813157116962621384286599083499089315475967843318861151138618188416320578405455511862950063204241635985713775471590574816669692802233143002823340718320971590098971487682728135605821276980606771801059466012278453447764575108370359920423401246055025223481117755750781486768720645580262452198917643616574462853244730511298695072071100634883003081293285026252954349175456091758899885908719661447736656575379449474745342751316321057502210966657943846289513814586293475881711591782430859015081224938815258978090912024536162388012462076671444619728632310407861620000911531562995945964906515924639253167579207890008705227897393681585561556977404001178066770731799393510192509551193225547094924624565889467683943356355460559071847325393975158150407811099627488072015448060537575711119673148183382539468143465631335837778396641612387636128750717856695660054484927869289807841358768338698472680832056356970957509198090596893411285212452142716316000158079114062794874117800235869689656342463967380364582356933470581558337910741294282998388916323751357331628090973582454663681592230525459516189485779940737949668238144445095068422046419872999791098765611726549321159835209578149509403904638456662860542208300231002077775096873855488176481674218381917326488957671329538030452220445189256296711407364647815111593791664366230271904772344950089194803267755381270058858272162989805092037254347789037167108379037879040750444022119294161618644987990926471880734368086563357479572317938532478021625510454611792431217426582363687964540563074586362338214784647756585672950956624504675191877597679549826953902070090717992670255920800548944718157097601811602471233737140125389818854015524026781793380108907597990339855514631652516990686378152977019544246745956102862784893777519470644181151606831621925545444656576577651718057908553538717606399289453611394049395489792372220153261332460321528407167779760885505305428010561923920750057779386075158885943639768261174478076509420364699159494160107592179258489628167304787517268757792449985355452801618566406220618884889619034132721380164054474962546735279973102348246753806280535000044468620247699169720838334230188360204322810169883021113604483080807786400180180426176446382013563379867703677871302479391295972089640733381565431463105936203655998209407032446060916827617650316342568209382437200860958134701414739154282133729126005813701554599513179388918285453697512807088319440276011517291706913546926547164831322877575483138208450185659730100295880717847455286130821367759370879771176220291841594888180940085812879472455674410169547538725302366391553731248604385057295566356492726737583527623110873831803648477684939842719095613123333224583588995141198620701839692412983731040309769301537335663408674596681583781387682221844735222097061296675403446868857895382937813619177484297879794779375015330759440735460457989818165586336860946369415633580124859404479221498027561496739395678783705095302407637871198321171629884175821634172112028551971944345808316828840153522100762111802384544863591574924201007401739753732635293138117499636672017284296010908030605204751448214765900511765195245967017630019500042769645402472405659381614258172843285466014613532471722912990309448860815714624911665679880795872180079616004725219328123708208730585395427038543161618108254553558184317830123196145430802738105699150257308896512350831161566783717017238367033257286051356429711589874008800152984865332828773096308685078247114510024775365357045447465430218477016562695640905609425655513546149937070098597917960016112432439680315522697333970353273038445472797917979203782865105093477233516688909459422509707213729743620392346762137166555292650479873590519924471112939900472785331263186996892347299281663900955698898449517129164404292188112109962702307454937328148079161242533158452711887774932424848719864068595500703742594531917362637985770269171689995239954590432037359321374634676141407977389073936177744943450721934202091565308604812837718286380152733965661763664547229436649631448376049695545010947304272544967726160138476153384009160985008919138447837908668988040994918967909882236552578992870953910619180576439176458940619096259830313916297025685643055318273487205890089132042983045684645741993403344229471289415435547630148944752808019737591926335585218788539009884241449041527178827980490033990708610011682518610031026408056043088405732996510028859726601946276263426527561113413246495430794685056162980266300892114310767571310347408317783484059339749464940747910877594235601692884020956810732148364224464678580993181318902516672778892167423139828513933426419817285387205236540759037252852201136552368475390151552551968818127039350259665573067557316484273223876871096431455351584198138142471325749863404150354052189924462116344750772803949191539228707318293397865226321517981123073193028456634465184599400072286774581734194534168888912382259023499335326165790386678639923379660423111981974657298284533484554421451469016870523923429160914160940857140406837234735094387161251464860199537647429465338820324496145485841479681305688599359205767762984133825700496227775648734691854020310837372821955776062797701241031014271421928786377308545606711527196273544635446975452576202126929673565390994799958266310849632683641588794990576961195949243144621842945250153658435649538420364594092957934283303080167374421230696145407589434562083466795401014397794196906334664531995657305526941186176560039937950993773243533082230520782230833822442592935326293478715658908140505060793790086774937170473509749177644813153425308855321319229550303436818191504339138454142246244836940038061907237608862412500096577528461683131663677852276910095060638162985496443386041837711615596958601733470585065741251986675467017555446911409538435704426397468562959242193215298401436815920950841458215483806291828438778875462306583716081228052189563450982737089453130501862281231776816962286490813383766576192967532451191370453391414765716380870526095710230607351074084914128474171526108790221697364364650893037657695641038637315694457661040379104826245126033799045031978380462964378713601415220304827640537547050126562255943719272670849680339543706532480436764140671935386964014580128583781953520570526033249829319741391462319014514241126051179846327330474563207490188305327640778142982131629937769791371594908942772550935226468609018058143462056175781926150490541707472160801751915968036008337826957581544696544577349888053224751662812765810102265896793443055618597712872167226962563435626392111570660476947588079671810077941255750462557509340836467591797629951469360857697009322812985351250717389272707519337138701295118479983789531333428300982227772866052910742247593100267632397725886106234048624778360356149947444840322080563411106401540572592860859545829304585226868595190088214581862380237288752491206385725946083949061221544673202081110673988104475412371717135772279065864029560737054149742410809635865157020534699893579013383903487264681228131549787266651253575137109323707281511698218432697376245338956361717482068581958916068597120811353668582369116570850139701776052772446139785577317868722180337380812307575268788146300423871187318254295505331097729273270440830195715368021540240737116941388571725398935267113268029620273463808986322505780925893034835630741281475441974852974741549780736318833643847321677753948056578019150048715278562521561797065018547039260951916069845029789234284544898673623226627086757562983531804738054976864078469434060844415595571612932068183310049600204002278925488490662298626432808411995407293886099054002060461292353103452487350920622914664228575578541550665639701889540320399219718116064848232135269389122165291811039144835631114677044971192382144224400095006586581993309397068946044920368558649265661096855272651376910669751090954578960665612104569381325423627320898956685497561784472191795968148953641038757678496965484210389508560858650407290979448022891402042388457617589646239868364390644021242124081072849983404345359332611851775870687292741411714799499529472114183577579947681896667767967026017098038941164518248859175466307095581861666006966598105414098066422231079248286139694462364498676705750273594519695175648478235569628864955460776421016635222958019503170315540729258567650700326143273237544610300240540049841825790408361692578723827903451593730622385378601329188763547683647524111900298790662709794590587924497890404245866159712578128011783861555956075995600885815029708267138885719877020470531789670006386786932114496706450327551052332855203851012899703945707596793434337069851454968937463371265306148829760552282888741151311131211274363420567237875466313539068301997848116743877841321151187164084524208639053523883887961088049814262909021017627739849662338662895377624687146126483242548519027118055761510150781551283435046942886957207248035369624536717097560134163104339525915022966803365399798573303109950564187626103927434709940324687672148010088168411085704059209171176730531997599462128334766422406837417362763407655701019796804191857625160770213778494591083337977566570171994687952801813427163104551911747150862272274803301050822290574907853431876245777126558367441673266917441428734444052593894447253760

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

/- RGeo -/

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

/- RReady -/

namespace F
open Finset

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem ready (t : ℕ) (ht : t < 1321) : shapeOK (tri t).1 (tri t).2.1 (tri t).2.2 := by
  have h : ∀ u ∈ range 1321, shapeOK (tri u).1 (tri u).2.1 (tri u).2.2 := by decide +kernel
  exact h t (mem_range.mpr ht)

end F

/- RBlocked -/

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

/- RRoof -/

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
